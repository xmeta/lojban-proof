"""Run the trusted checker with a bounded combined log and a tree deadline."""
from contextlib import contextmanager
import errno
import os
from pathlib import Path
import select
import signal
import subprocess
import sys
import tempfile
import threading
import time

MAX_OUTPUT = 65536


class OutputLimit(Exception):
    pass


def _windows_job(process):
    import ctypes as c
    from ctypes import wintypes as w

    kernel = c.WinDLL("kernel32", use_last_error=True)

    def api(name, result, *arguments):
        fn = getattr(kernel, name)
        fn.restype = result
        fn.argtypes = arguments
        return fn

    create = api("CreateJobObjectW", w.HANDLE, w.LPVOID, w.LPCWSTR)
    assign = api("AssignProcessToJobObject", w.BOOL, w.HANDLE, w.HANDLE)
    close = api("CloseHandle", w.BOOL, w.HANDLE)
    terminate = api("TerminateJobObject", w.BOOL, w.HANDLE, w.UINT)
    query = api("QueryInformationJobObject", w.BOOL, w.HANDLE, c.c_int,
                w.LPVOID, w.DWORD, c.POINTER(w.DWORD))
    set_info = api("SetInformationJobObject", w.BOOL, w.HANDLE, c.c_int,
                   w.LPVOID, w.DWORD)

    class IoCounters(c.Structure):
        _fields_ = [(name, c.c_ulonglong) for name in (
            "ReadOperationCount", "WriteOperationCount", "OtherOperationCount",
            "ReadTransferCount", "WriteTransferCount", "OtherTransferCount")]

    class BasicLimitInformation(c.Structure):
        _fields_ = [
            ("PerProcessUserTimeLimit", c.c_longlong),
            ("PerJobUserTimeLimit", c.c_longlong),
            ("LimitFlags", w.DWORD),
            ("MinimumWorkingSetSize", c.c_size_t),
            ("MaximumWorkingSetSize", c.c_size_t),
            ("ActiveProcessLimit", w.DWORD),
            ("Affinity", c.c_size_t),
            ("PriorityClass", w.DWORD),
            ("SchedulingClass", w.DWORD),
        ]

    class ExtendedLimitInformation(c.Structure):
        _fields_ = [
            ("BasicLimitInformation", BasicLimitInformation),
            ("IoInfo", IoCounters),
            ("ProcessMemoryLimit", c.c_size_t),
            ("JobMemoryLimit", c.c_size_t),
            ("PeakProcessMemoryUsed", c.c_size_t),
            ("PeakJobMemoryUsed", c.c_size_t),
        ]

    class Accounting(c.Structure):
        _fields_ = [(name, c.c_longlong) for name in (
            "TotalUserTime", "TotalKernelTime", "ThisPeriodTotalUserTime",
            "ThisPeriodTotalKernelTime")] + [(name, w.DWORD) for name in (
            "TotalPageFaultCount", "TotalProcesses", "ActiveProcesses",
            "TotalTerminatedProcesses")]
    job = create(None, None)
    if not job:
        raise c.WinError(c.get_last_error())
    limits = ExtendedLimitInformation()
    # Closing the last job handle is a second, kernel-enforced tree-kill path
    # if TerminateJobObject or its bounded accounting wait fails.
    limits.BasicLimitInformation.LimitFlags = 0x00002000  # KILL_ON_JOB_CLOSE
    if not set_info(job, 9, c.byref(limits), c.sizeof(limits)):
        error = c.get_last_error()
        close(job)
        raise c.WinError(error)
    if not assign(job, int(process._handle)):
        error = c.get_last_error()
        close(job)
        raise c.WinError(error)

    def cleanup():
        try:
            if not terminate(job, 1):
                raise c.WinError(c.get_last_error())
            # Termination is asynchronous; inherited file handles may still
            # be open until all members actually exit.
            deadline = time.monotonic() + 5
            accounting = Accounting()
            while True:
                if not query(job, 1, c.byref(accounting), c.sizeof(accounting), None):
                    raise c.WinError(c.get_last_error())
                if not accounting.ActiveProcesses:
                    break
                if time.monotonic() >= deadline:
                    raise OSError("Windows checker job did not terminate")
                time.sleep(0.01)
        finally:
            close(job)

    return cleanup


# A Windows launcher must not spawn the checker until its job is assigned.
_LAUNCH = """
import subprocess, sys
if sys.stdin.buffer.read(1) != b'1':
    sys.exit(125)
with open('source', 'rb') as source:
    try:
        sys.exit(subprocess.call(sys.argv[1:], stdin=source))
    except OSError:
        sys.exit(127)
"""


def _wait_posix_exit(proc, deadline, command, timeout):
    """Observe exit without reaping the process-group leader."""
    if hasattr(os, "waitid"):
        while True:
            result = os.waitid(os.P_PID, proc.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
            if result is not None and result.si_pid:
                return
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise subprocess.TimeoutExpired(command, timeout)
            time.sleep(min(0.01, remaining))
    elif hasattr(select, "kqueue"):
        # BSD/macOS: the child remains unreaped even if it has already exited.
        with select.kqueue() as queue:
            event = select.kevent(proc.pid, filter=select.KQ_FILTER_PROC,
                                  flags=select.KQ_EV_ADD | select.KQ_EV_ONESHOT,
                                  fflags=select.KQ_NOTE_EXIT)
            try:
                events = queue.control([event], 1, max(0, deadline - time.monotonic()))
            except ProcessLookupError:
                return
            if not events:
                raise subprocess.TimeoutExpired(command, timeout)
            for event in events:
                if event.flags & select.KQ_EV_ERROR and event.data != errno.ESRCH:
                    raise OSError(event.data, os.strerror(event.data))
    else:
        raise OSError("POSIX exit observation without reaping is unavailable")


def _wait_bounded(proc, timeout=5):
    """Reap a checker process without allowing cleanup to wait forever."""
    try:
        return proc.wait(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            proc.kill()
        except OSError:
            pass
        try:
            return proc.wait(timeout=1)
        except subprocess.TimeoutExpired as error:
            raise OSError("checker launcher did not exit after forced termination") from error


@contextmanager
def _temporary_directory():
    directory = tempfile.TemporaryDirectory()
    try:
        yield directory.name
    finally:
        # Windows can report zero active job processes before all inherited
        # source handles have finished closing. Bound the sharing retry.
        deadline = time.monotonic() + 5
        while True:
            try:
                directory.cleanup()
                break
            except PermissionError as error:
                if (os.name != "nt" or getattr(error, "winerror", None) != 32
                        or time.monotonic() >= deadline):
                    raise
                time.sleep(0.01)


def run_bounded(command, source, timeout=120):
    with _temporary_directory() as directory:
        path = Path(directory, "source")
        path.write_bytes(source)
        with path.open("rb") as stream:
            windows = os.name == "nt"
            argv = [sys.executable, "-I", "-S", "-c", _LAUNCH, *command] if windows else command
            deadline = time.monotonic() + timeout
            proc = subprocess.Popen(
                argv, cwd=directory, stdin=subprocess.PIPE if windows else stream,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                start_new_session=not windows)
            cleanup = None
            reader = None
            output = []

            def read():
                output.append(proc.stdout.read(MAX_OUTPUT + 1))

            try:
                if windows:
                    cleanup = _windows_job(proc)
                    proc.stdin.write(b"1")
                    proc.stdin.close()
                reader = threading.Thread(target=read, daemon=True)
                reader.start()
                reader.join(max(0, deadline - time.monotonic()))
                if reader.is_alive():
                    raise subprocess.TimeoutExpired(command, timeout)
                if not output:
                    raise OSError("checker output unavailable")
                if len(output[0]) > MAX_OUTPUT:
                    raise OutputLimit
                if windows:
                    proc.wait(timeout=max(0, deadline - time.monotonic()))
                else:
                    _wait_posix_exit(proc, deadline, command, timeout)
            finally:
                cleanup_error = None
                try:
                    if windows:
                        if cleanup:
                            cleanup()
                        else:
                            proc.kill()
                    else:
                        # While unreaped, the leader PID cannot be reused.
                        try:
                            os.killpg(proc.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                except BaseException as error:
                    cleanup_error = error
                    if windows:
                        # A failed Job Object cleanup must not turn into an
                        # unbounded wait for a launcher blocked on its child.
                        try:
                            proc.kill()
                        except OSError:
                            pass
                finally:
                    _wait_bounded(proc)
                    if proc.stdin:
                        proc.stdin.close()
                    if reader and reader.ident is not None:
                        reader.join(timeout=5)
                        if reader.is_alive():
                            raise OSError("checker output pipe remained open after process cleanup")
                    proc.stdout.close()
                if cleanup_error:
                    raise cleanup_error
            return proc.returncode, output[0]

"""Run the trusted checker with a bounded combined log and a tree deadline."""
import os
from pathlib import Path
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
    job = create(None, None)
    if not job:
        raise c.WinError(c.get_last_error())
    if not assign(job, int(process._handle)):
        error = c.get_last_error()
        close(job)
        raise c.WinError(error)

    def cleanup():
        try:
            if not terminate(job, 1):
                raise c.WinError(c.get_last_error())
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


def run_bounded(command, source, timeout=120):
    with tempfile.TemporaryDirectory() as directory:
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
                code = proc.wait(timeout=max(0, deadline - time.monotonic()))
                return code, output[0]
            finally:
                try:
                    if windows:
                        if cleanup:
                            cleanup()
                        else:
                            proc.kill()
                    elif proc.returncode is None:
                        # While unreaped, the leader PID cannot be reused.
                        try:
                            os.killpg(proc.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                finally:
                    proc.wait()
                    if proc.stdin:
                        proc.stdin.close()
                    if reader and reader.ident is not None:
                        reader.join()
                    proc.stdout.close()

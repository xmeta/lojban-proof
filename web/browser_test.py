"""End-to-end test against a local server or the public Pages URL.

With a second argument (an existing directory), real proof certificate
downloads are saved there for the native checker (web/check_certificates.sh).
"""
from playwright.sync_api import sync_playwright
from pathlib import Path
import sys

# Instrument the real Worker constructor only in fault-injection pages. Normal
# requests still execute the shipped worker and real Wasm modules. Faults use
# actual dedicated Workers (hang or throw), never fake successful proof data.
FAULT_HARNESS = """() => {
  const Native = window.Worker;
  window.testWorkers = [];
  window.testFault = 'hang';
  window.Worker = class extends Native {
    constructor(url, options) {
      const fault = window.testFault;
      if (fault === 'construct') throw Error('injected construction failure');
      const script = fault === 'hang' ? 'self.onmessage=()=>{}; self.postMessage({ready:true});'
        : 'self.onmessage=()=>{throw Error("injected worker failure")}; self.postMessage({ready:true});';
      super(fault ? URL.createObjectURL(new Blob([script], {type:'text/javascript'})) : url,
            fault ? {} : options);
      window.testWorkers.push(this);
    }
    postMessage(payload) {
      this.lastPayload = payload;
      return super.postMessage(payload);
    }
  };
}"""


def no_success(page):
    assert not page.locator("#result.good").count()
    assert page.locator("#details").is_hidden()
    assert page.locator("#view").inner_text() == ""


def faults(browser, url):
    page = browser.new_page()
    page.add_init_script("(" + FAULT_HARNESS + ")()")
    page.clock.install()
    page.goto(url, wait_until="domcontentloaded", timeout=60000)
    page.locator("#runtime.ready").wait_for()
    page.clock.fast_forward(20001)
    page.locator("#result.bad").wait_for()
    assert "実行を中断" in page.locator("#result").inner_text()
    no_success(page)
    page.evaluate("window.testFault = null")
    page.locator("#run").click()
    page.locator("#result.good").wait_for()

    # Inject a queued response from the terminated worker while a new real
    # request is pending. Also inject a previous request on the current worker.
    # The UI must not transiently show success from either one.
    assert page.evaluate("""() => {
      const old = window.testWorkers[0];
      const current = window.testWorkers.at(-1);
      const previous = current.lastPayload.id;
      const src = document.querySelector('#src');
      src.value = 'ganai broda gi broda'; src.dispatchEvent(new Event('input'));
      document.querySelector('#run').click();
      for (const [worker, id] of [[old, old.lastPayload.id], [current, previous]]) {
        worker.onmessage({data:{id, status:0, ms:0, nodes:[], lean:'stale'}});
        if (document.querySelector('#result.good') || !document.querySelector('#details').hidden) return false;
      }
      return true;
    }""")
    page.locator("#result.bad").wait_for()
    no_success(page)

    # Rapid edits and mode switches, including actual successful requests
    # cancelled in the same event-loop turn. Final invalid manual input wins.
    page.evaluate("""() => {
      for (let i=0;i<12;i++) {
        document.querySelector('#auto').click();
        document.querySelector('#manual').click();
      }
      const src=document.querySelector('#src');
      src.value='wrong : P -> Q := intro h0; exact h0';
      src.dispatchEvent(new Event('input'));
      document.querySelector('#run').click();
    }""")
    page.locator("#result.bad").wait_for()
    no_success(page)

    # Both modes enforce the byte cap before posting to a worker.
    for mode, oversized in (("auto", "あ" * 1366), ("manual", "x" * 65537)):
        page.locator("#" + mode).click()
        page.locator("#result.good").wait_for()
        page.locator("#src").fill(oversized)
        no_success(page)
        count = page.evaluate("window.testWorkers.length")
        page.locator("#run").click()
        page.locator("#result.bad").wait_for()
        assert "上限" in page.locator("#result").inner_text()
        assert page.evaluate("window.testWorkers.length") == count
        no_success(page)

    # No ready worker survives oversized input. Exercise construction and
    # runtime failures, each followed by a real successful rerun.
    for fault in ("construct", "throw"):
        page.evaluate("fault => window.testFault = fault", fault)
        page.locator("#auto").click()
        page.locator("#result.bad").wait_for()
        assert "実行を中断" in page.locator("#result").inner_text()
        no_success(page)
        page.evaluate("window.testFault = null")
        page.locator("#run").click()
        page.locator("#result.good").wait_for()
        # Force the next fault to construct a new worker rather than reuse.
        page.locator("#src").fill("x" * 4097)
        page.locator("#run").click()
        page.locator("#result.bad").wait_for()
    page.locator("#examples button").first.click()
    page.locator("#result.good").wait_for()
    page.close()
    print("timeout, stale response, rapid edits, byte caps and worker recovery passed")


def certificates(browser, url, out):
    """Save real downloads for identity and composition, then probe stale saves."""
    page = browser.new_page(accept_downloads=True)
    downloads = []
    page.on("download", lambda d: downloads.append(d))
    page.goto(url, wait_until="domcontentloaded", timeout=60000)
    result = page.locator("#result")
    # Expected sources are written here, independently of the page's samples.
    imp = lambda a, b: "lo du'u " + a + " kei cu nibli lo du'u " + b + " kei"
    expected = {"identity": imp("broda", "broda"),
                "composition": imp(imp("brode", "brodi"), imp(imp("broda", "brode"), imp("broda", "brodi")))}
    for name, index in (("identity", 0), ("composition", 2)):
        page.locator("#examples button").nth(index).click()
        page.locator("#result.good").wait_for()
        assert "Lean は実行していません" in result.inner_text()
        before = len(downloads)
        with page.expect_download() as info:
            page.locator("#save").click()
        download = info.value
        assert download.suggested_filename == "flp0-proof.lpf"
        assert download.url.startswith("blob:")
        assert len(downloads) == before + 1
        download.save_as(out / (name + ".lpf"))
        assert page.locator("#src").input_value() == expected[name], name
        (out / (name + ".src")).write_bytes(expected[name].encode())
    # A counterexample, undecided result, rejection or limit never offers a save.
    for index, kind in ((3, "bad"), (4, ""), (5, "bad")):
        page.locator("#examples button").nth(index).click()
        page.locator("#result" + ("." + kind if kind else "")).get_by_text(
            ("反例を検証", "判定保留", "対象外")[index - 3], exact=False).wait_for()
        assert not page.locator("#save").count()
    page.locator("#src").fill("x" * 4097)
    page.locator("#run").click()
    page.locator("#result.bad").wait_for()
    assert not page.locator("#save").count()
    # A button kept from an older proof refuses after an edit, a mode change
    # or a rerun whose response has not arrived. Nothing is downloaded.
    count = len(downloads)
    for change in ("edit", "mode", "rerun"):
        page.locator("#examples button").first.click()
        page.locator("#result.good").wait_for()
        page.evaluate("window.oldSave = document.querySelector('#save')")
        if change == "edit":
            page.locator("#src").fill(page.locator("#src").input_value() + " ")
            assert not page.locator("#save").count()
        elif change == "mode":
            page.locator("#manual").click()
            page.locator("#result.good").wait_for()
            assert not page.locator("#save").count()
            page.locator("#auto").click()
        else:
            page.evaluate("document.querySelector('#run').click()")
        page.evaluate("window.oldSave.click()")
        page.wait_for_timeout(300)
        assert len(downloads) == count, change
        assert page.evaluate("window.oldSave.disabled"), change
    page.locator("#result.good").wait_for()
    page.close()
    print("certificate downloads saved to", out)


with sync_playwright() as pw:
    browser = pw.chromium.launch()
    for width in (1280, 390):
        page = browser.new_page(viewport={"width":width,"height":910})
        errors=[]
        page.on("pageerror",lambda e:errors.append(str(e)))
        page.goto(sys.argv[1],wait_until="domcontentloaded",timeout=60000)
        page.locator("#result.good").wait_for()
        page.screenshot(path=f"target/demo-{width}.png",full_page=True)
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
        page.locator(".row").first.click()
        assert page.evaluate("document.querySelector('textarea').selectionStart") == 8
        page.locator("#code").click()
        assert "flpTheorem" in page.locator("pre").inner_text()
        page.locator("#src").fill("broda")
        assert page.locator("#details").is_hidden()
        page.locator("#run").click()
        page.locator("#result.bad").wait_for()
        for idx in (1,2,3):
            page.locator("#examples button").nth(idx).click()
            page.locator("#result.good" if idx<3 else "#result.bad").wait_for()
        result = page.locator("#result")
        assert "反例を検証" in result.inner_text()
        assert "P₀ (broda) = 真" in result.inner_text()
        assert "P₁ (brode) = 偽" in result.inner_text()
        assert "brodi" not in result.inner_text()
        assert page.locator("#code").is_hidden()
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
        page.locator("#src").fill("brodi")
        assert "broda" not in result.inner_text()
        page.get_by_role("button", name="パースの法則").click()
        result.get_by_text("判定保留", exact=False).wait_for()
        assert "broda" not in result.inner_text()
        assert page.locator("#code").is_hidden()
        page.locator("#examples button").last.click()
        page.locator("#result.bad").wait_for()
        assert "対象外" in result.inner_text()
        page.locator("#manual").click()
        page.locator("#result.good").wait_for()
        page.locator("#examples button").nth(2).click()
        page.locator("#result.good").wait_for()
        assert "copy" in page.locator("#result").inner_text()
        page.locator("#examples button").last.click()
        page.locator("#result.bad").wait_for()
        page.locator("#auto").click()
        page.locator("#result.good").wait_for()
        assert not errors, errors
        print(width,"passed",page.url)
        page.close()
    faults(browser, sys.argv[1])
    if len(sys.argv) > 2:
        certificates(browser, sys.argv[1], Path(sys.argv[2]))
    browser.close()

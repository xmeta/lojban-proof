"""End-to-end test against a local server or the public Pages URL."""
from playwright.sync_api import sync_playwright
from pathlib import Path
import sys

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
        for idx in (1,2,3,4):
            page.locator("#examples button").nth(idx).click()
            page.locator("#result.good" if idx<3 else "#result.bad").wait_for()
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
    browser.close()

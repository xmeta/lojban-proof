"""Compare public Pages response bodies to an independently trusted CI build."""
import argparse
import hashlib
from pathlib import Path
from urllib.request import Request, urlopen

from artifact import FILES, MANIFEST, compare, digest, verify

BASE = "https://xmeta.github.io/lojban-proof/"


def verify_http(trusted):
    # .nojekyll controls the deployment, not the served application. Its bytes
    # are verified in the branch archive by compare(), not inferred from HTTP.
    for name in sorted((FILES | {MANIFEST}) - {".nojekyll"}):
        expected = trusted / name
        url = BASE + name
        request = Request(url, headers={"Cache-Control": "no-cache", "Accept-Encoding": "identity"})
        with urlopen(request, timeout=30) as response:
            if response.geturl() != url or response.status != 200:
                raise ValueError(f"unexpected response: {name}")
            size = expected.stat().st_size
            body = response.read(size + 1)
        if len(body) != size or hashlib.sha256(body).hexdigest() != digest(expected):
            raise ValueError(f"served bytes differ: {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trusted", type=Path, help="artifact from independently verified exact-HEAD CI")
    parser.add_argument("pages_archive", type=Path, help="extracted git archive of exact gh-pages commit")
    parser.add_argument("--source", required=True)
    args = parser.parse_args()
    verify(args.trusted, args.source)
    compare(args.trusted, args.pages_archive, args.source)
    verify_http(args.trusted)
    print("PAGES_BYTES_VERIFIED", args.source)

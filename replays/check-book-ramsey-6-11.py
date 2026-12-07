"""Build and check the upper bound against the Leaps in Bounds statement."""

import json
import re
import subprocess
from pathlib import Path
from time import monotonic


ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
MODULE = "LeapsInBounds.Proofs.BookRamsey611.BookRamsey611Attested"
FALSE_BOUND = "book-ramsey-6-11-upper-34"


def main() -> None:
    start = monotonic()
    subprocess.run(["lake", "build", f"+{MODULE}:olean"], cwd=FORMAL, check=True)
    print(f"Lake build elapsed seconds {monotonic() - start:.1f}", flush=True)

    start = monotonic()
    result = subprocess.run(
        [
            "lake", "env", "lean", "--run", "../scripts/check_lean.lean",
            "../replays/book-ramsey-6-11.json",
        ],
        cwd=FORMAL,
        check=True,
        stdout=subprocess.PIPE,
        encoding="utf-8",
    )
    print(result.stdout.strip())
    print(f"Upstream checker elapsed seconds {monotonic() - start:.1f}", flush=True)
    failures = json.loads(result.stdout)
    if set(failures) != {FALSE_BOUND} or not re.search(
        r"has type .*UpperBound.*34", failures[FALSE_BOUND], re.DOTALL
    ):
        raise SystemExit("Expected only the negative control 34 to fail with a statement mismatch.")
    print("The upper bound 35 passed and the negative control 34 failed as expected.")


if __name__ == "__main__":
    main()

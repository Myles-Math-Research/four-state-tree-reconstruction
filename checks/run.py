"""Run all finite numerical and combinatorial checks on the included sources."""
from pathlib import Path
from subprocess import run
from sys import executable, version_info

HERE = Path(__file__).resolve().parent
COMMANDS = [
    ("fivecheck.py",),
    ("shapes.py",),
    ("smallcheck.py", "--all"),
    ("paircheck.py",),
    ("reproduce.py",),
    ("crosscheck.py",),
]

if __name__ == "__main__":
    if version_info < (3, 10) or not __debug__:
        raise SystemExit("Use Python 3.10+ with assertions enabled.")
    for args in COMMANDS:
        print("Running", *args, flush=True)
        run([executable, "-B", *args], cwd=HERE, check=True)
    print("PASS. Six finite checks.")

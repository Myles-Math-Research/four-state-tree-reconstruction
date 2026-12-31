"""Check file digests, package entry points and relative Markdown links."""
from hashlib import sha256
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parent.parent
EXPECTED = {"README.md", "README.zh.md", "LICENSE.md", "SOURCES.md",
            "paper/paper.tex", "paper/paper.pdf", "lean/Results.lean",
            "checks/run.py", "checks/verify_lean.py", "checks/verify_files.py"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def check():
    manifest = ROOT / "SHA256SUMS"
    files = set()
    for line in manifest.read_text(encoding="utf-8").splitlines():
        fields = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)", line)
        require(fields is not None, f"Bad manifest row {line}")
        digest, name = fields.groups()
        path = (ROOT / name).resolve()
        require(path.is_relative_to(ROOT) and path.relative_to(ROOT).as_posix() == name,
                f"Unexpected path {name}")
        require(name not in files and path.is_file(), f"Duplicate or missing file {name}")
        require(sha256(path.read_bytes()).hexdigest() == digest, f"Digest mismatch {name}")
        files.add(name)
    require(EXPECTED <= files, f"Missing entries {EXPECTED - files}")
    links = 0
    for name in sorted(files):
        if not name.endswith(".md"):
            continue
        path = ROOT / name
        body = path.read_text(encoding="utf-8")
        for ref in re.findall(r"\]\(([^)\s]+)\)", body):
            url = urlsplit(ref)
            if url.scheme:
                require(url.scheme == "https", f"Unexpected scheme {name} {ref}")
                continue
            if not url.path:
                continue
            target = (path.parent / unquote(url.path)).resolve()
            require(not url.netloc and target.is_relative_to(ROOT), f"Escaping link {ref}")
            relative = target.relative_to(ROOT).as_posix()
            require(relative in files or relative == "SHA256SUMS", f"Broken link {name} {ref}")
            links += 1
    print(f"PASS. {len(files)} digests and {links} local links.")


if __name__ == "__main__":
    check()

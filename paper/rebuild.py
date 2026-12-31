"""Rebuild using a hash-pinned external style in a temporary directory."""
from argparse import ArgumentParser
from pathlib import Path
from urllib.request import urlopen
import hashlib
import os
import subprocess
import sys
import tempfile
from build import STYLE_SHA, STYLE_URL

ROOT=Path(__file__).resolve().parent


def main():
    a=ArgumentParser(description=__doc__)
    a.add_argument("--style",type=Path,help="An existing, unmodified copy of the pinned jmlr2e.sty")
    a.add_argument("--cached",action="store_true",help="Use only the populated Tectonic cache")
    a.add_argument("--output",type=Path,default=ROOT/"rebuilt.pdf")
    opt=a.parse_args()
    if opt.style:
        data=opt.style.read_bytes()
    else:
        with urlopen(STYLE_URL,timeout=45) as stream:
            data=stream.read(65536)
    if hashlib.sha256(data).hexdigest()!=STYLE_SHA:
        raise SystemExit("Unexpected style file. Check the source and line endings.")
    env=dict(os.environ,SOURCE_DATE_EPOCH="1798675200")
    with tempfile.TemporaryDirectory(prefix="broadcast-") as parent:
        source=Path(parent)/"paper.tex"
        source.write_bytes((ROOT/"paper.tex").read_bytes())
        source.with_name("jmlr2e.sty").write_bytes(data)
        args=[sys.executable,"-B",str(ROOT/"build.py"),str(source),"--output",str(opt.output)]
        if opt.cached:
            args.append("--cached")
        subprocess.run(args,env=env,check=True)
    subprocess.run([sys.executable,"-B",str(ROOT/"check_pdf.py"),str(opt.output)],check=True)


if __name__=="__main__":
    main()

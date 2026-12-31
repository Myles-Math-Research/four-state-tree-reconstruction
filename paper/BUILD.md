# Rebuild the preprint

The manuscript uses the [official JMLR style at f413f63](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) with its preprint option. This is an independent preprint. There is no claim of submission to or endorsement by JMLR.

Use Python 3.11 or later and Tectonic 0.17.0 on PATH. In this directory, with a Python environment of your choice, run

~~~sh
python -m pip install -r requirements.txt
python -B check_pdf.py paper.pdf
python -B rebuild.py
~~~

The last command obtains the external style from its [pinned URL](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty), verifies its SHA-256 and works in a temporary directory. The output is `rebuilt.pdf`. The supplied `paper.pdf` remains in place. The style is not redistributed here. Its SHA-256 with LF line endings is `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. For an offline run using a populated Tectonic cache and your existing unmodified style file, use

~~~sh
python -B rebuild.py --style /path/to/jmlr2e.sty --cached
~~~

Tectonic may fetch missing TeX components on a first build. The wrapper sets the build epoch to 2026-12-31 00:00 UTC. A different TeX bundle can affect pagination or the PDF hash. The supplied preprint has 25 US Letter pages. The checker examines page geometry, fonts, metadata and common layout errors. Inspect every page of a rebuild and check its references. Underfull box warnings on the opening page, near proof endings and near the end of Section 4 occur in the tested build.

The original helper scripts `build.py` and `check_pdf.py` retain the [style helpers' MIT notice](STYLE-LICENSE). The manuscript and the new wrapper have [separate terms](../LICENSE.md).

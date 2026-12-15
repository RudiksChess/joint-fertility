"""Build a portable TeX archive and verify that it compiles in isolation."""
import argparse
import re
import shutil
import subprocess
import tempfile
import zipfile
from pathlib import Path

paper = Path(__file__).resolve().parents[1] / "paper"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check",action="store_true",help="check tracked archive without replacing files")
args = parser.parse_args()
source = (paper/"main.tex").read_bytes()
abstract = source.decode().split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0]
abstract = " ".join(abstract.replace("~"," ").split())
meta = (paper/"metadata.md").read_text()
if abstract not in meta:
    raise SystemExit("Metadata abstract and TeX differ")
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    archive = work/"arxiv-source.zip"
    with zipfile.ZipFile(archive, "w") as z:
        info = zipfile.ZipInfo("main.tex", (2026,12,14,0,0,0))
        info.create_system = 3
        info.external_attr = 0o100644 << 16
        z.writestr(info,source,compress_type=zipfile.ZIP_DEFLATED)
    target = paper/"arxiv-source.zip"
    if args.check:
        with zipfile.ZipFile(target) as z:
            if z.namelist()!=["main.tex"] or z.read("main.tex")!=source:
                raise SystemExit("Source archive is stale")
        archive = target
    with zipfile.ZipFile(archive) as z:
        z.extractall(work)
    for _ in range(3):
        res = subprocess.run(["pdflatex","-no-shell-escape","-halt-on-error",
                              "-interaction=nonstopmode","main.tex"], cwd=work,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if res.returncode:
            raise SystemExit(res.stdout.decode(errors="replace")[-2500:])
    log = (work/"main.log").read_text(errors="replace")
    issues = re.findall(r"^.*(?:Warning:|Overfull|Missing character:).*$",log,re.M)
    if issues:
        raise SystemExit("\n".join(issues))
    pages = re.search(r"Output written on main.pdf \((\d+) pages",log).group(1)
    if pages+" pages" not in meta:
        raise SystemExit("Update the page count in metadata.md")
    if not args.check:
        shutil.copyfile(archive,target)
        shutil.copyfile(work/"main.pdf",paper/"main.pdf")
    print("Standalone archive compiled cleanly,",pages,"pages")

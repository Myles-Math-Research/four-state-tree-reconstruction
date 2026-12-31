"""Build every project module in isolation from earlier project objects."""
import argparse
import os
import pathlib
import re
import subprocess
import tempfile
from time import monotonic

ROOT = pathlib.Path(__file__).resolve().parents[1]
SOURCE = ROOT/"lean"
VERSION = "4.33.1"
REV = "0df444a360eaa60ab8c11dca51a86af692955474"
MODULES = """Problem Charge Local Channel Mean Product Factor Tagged Tail Ceiling
Bootstrap Binary Cut Balance Spine Energy Rates Block Boundary LogBound Examples
RandomDesign Many Complete Endpoint Law CombineLaw Observed Conclusions
Vote BinaryLaw Lift Roots Forest Bridge FixedMoments DesignVariance SignOnly FixedJoin
ParityExtra Six Checks Scale Single Cherry Walsh FiveLift Vert Five FiveWalsh MainResult
Shapes Optimal Critical Results""".split()
AXIOMS = {"propext","Classical.choice","Quot.sound"}
IMPORTS = {"Mathlib.Algebra.Order.Archimedean.Real.Basic","Mathlib.Tactic.Linarith",
           "Mathlib.Tactic.Ring","Mathlib.Tactic.FieldSimp","Mathlib.Tactic.NormNum"}


def require(test, why):
    if not test:
        raise SystemExit(why)


def declarations(code):
    # All project theorem declarations use one of two simple namespace conventions.
    scope = []
    for line in code.splitlines():
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        elif line.startswith("end "):
            require(scope.pop()==line.split()[1],"namespace mismatch")
        elif line.startswith("theorem "):
            yield ".".join(scope+[line.split()[1]])
    require(not scope,"open namespace")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh",action="store_true",help="Also replay all constants from scratch with leanchecker.")
    args=parser.parse_args()
    t0=monotonic()
    require(sorted(p.stem for p in SOURCE.glob("*.lean"))==sorted(MODULES),"module set changed")
    require(REV in (SOURCE/"lakefile.toml").read_text(),"unexpected pin")
    manifest=SOURCE/"lake-manifest.json"
    if manifest.exists():
        import json
        deps=json.loads(manifest.read_text())["packages"]
        require([p["rev"] for p in deps if p["name"]=="mathlib"]==[REV],"Mathlib pin mismatch")
        print("Mathlib manifest pin",REV)
    else:
        print("Using prebuilt dependencies. Verify the Mathlib checkout separately at",REV)
    env=os.environ.copy()
    env["LEAN_NUM_THREADS"]="1"
    env["NO_COLOR"]="1"
    with tempfile.TemporaryDirectory(prefix="four-state-") as tmp:
        out=pathlib.Path(tmp).resolve()
        old=env.get("LEAN_PATH","")
        env["LEAN_PATH"]=str(out)+(os.pathsep+old if old else "")
        def call(*cmd,fail=False):
            p=subprocess.run(cmd,cwd=out,env=env,capture_output=True,text=True,encoding="utf-8")
            log=p.stdout+p.stderr
            if (p.returncode==0)==fail:
                raise SystemExit(f"Unexpected result for {cmd}\n{log}")
            return log

        # Resolve Lean with the toolchain selected by lake env or the current shell.
        v=call("lean","--version")
        require("version "+VERSION+"," in v,v)
        print(v.strip(),flush=True)
        names=[]
        seen={}
        for module in MODULES:
            src=module+".lean"
            code=(SOURCE/src).read_text(encoding="utf-8")
            require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b",code),
                    "unexpected declaration or proof shortcut in "+src)
            (out/src).write_text(code,encoding="utf-8")
            imports=set(re.findall(r"^import (\S+)$",code,re.M))
            if module=="Problem":
                require(imports==IMPORTS,"external imports changed")
            else:
                require(imports and imports<=seen.keys(),"unexpected imports in "+module)
            seen[module]=imports
            deps=[pathlib.Path(s).resolve() for s in call("lean","--deps",src).splitlines() if s]
            require(all(p.is_file() for p in deps),"missing object for "+module)
            for dep in imports-IMPORTS:
                require(out/(dep+".olean") in deps,"nonlocal dependency "+dep)
            print("build",module,"<-",*sorted(imports),flush=True)
            log=call("lean","-j1","-DautoImplicit=false","-DwarningAsError=true","-o",module+".olean",src)
            if log.strip():
                print(log.strip(),flush=True)
            names.extend(declarations(code))

        visited=set()
        def visit(m):
            if m not in visited:
                visited.add(m)
                for dep in seen[m]-IMPORTS:
                    visit(dep)
        visit("Results")
        require(visited==seen.keys(),"incomplete replay graph")
        require(len(names)==len(set(names)) and len(names)>0,"theorem enumeration failed")
        goals="""import Results
open Coins
example : CoordinateClaim := coordinate
example : AbsoluteClaim := absolute
example : LimitClaim := limit_answer
example : CutClaim := paired
example : TaggedClaim := tagged
example (x : Trial) (h : x.plan.cost 2 ≤ 1) (q : ℝ) (l : 0 ≤ q)
    (u : q ≤ 1) (e : q^2 = 1/100000) :
    let y := (x.dilute q l u).law
    x.plan.mass ≤ 5120000000000*y.avg.ev (fun i => |(y.obs i).i|)^2 :=
  (x.unit_profile h q l u e).1
example (t : Plan) (B : ℝ) (e : t.ready) (n : 3 ≤ t.tips) (h : Available t B) :
    t.mass*(t.mass-t.best) ≤ 128000*H^2*(2*B)^2 := balanced_test t e B n h
example (t : ℕ → Plan) (F D B m : ℕ → ℝ) (δ : ℝ) (pos : 0 < δ)
    (h : ∀ i, δ ≤ F i ∧ 0 ≤ B i ∧ F i ^ 2 ≤ m i / 4 ∧
      (t i).best ≤ 4 * D i ^ 2 ∧ Plan.Information (t i) (m i) ∧
      ∀ v : Plan, v.shape = (t i).shape → v.ready → 3 ≤ v.tips → Available v (B i))
    (d : ∀ x : ℝ, 0 < x → ∃ j, ∀ i ≥ j, |D i| < x) :
    ∃ c : ℝ, 0 < c ∧ ∃ j, ∀ i ≥ j, c ≤ B i := reconstruction t F D B m δ pos h d
example (k : ℕ) (hk : k < 3) :
    ∀ n < 256, ∃ j < 8, ∀ i < 128,
      2*Vert.complementary k n i ≤ Vert.majorityPair k j i := Vert.certificate k hk
example : (sixWins sixColorSum sixSplit : ℝ) / (sixTotal sixColorSum sixSplit : ℝ) =
    73/90 := six_reversal.2.1
example (t : Plan) (C B : ℝ) (h : Plan.Capacity 2 t C) (n : 3 ≤ t.tips)
    (a : ∀ v : Plan, v.shape=t.shape → v.ready → 3 ≤ v.tips → Available v B) :
    C*(C-t.best) ≤ 128000*H^2*(2*B)^2 := capacity_lower t h n a
example (t : Plan) (C m F : ℝ) (h : Plan.Capacity 2 t C)
    (i : Plan.Information t m) (s : F^2 ≤ m/4) : F^2 ≤ 15*C := capacity_upper t h i s
"""
        audit=goals+"".join("#print axioms "+n+"\n" for n in names)
        (out/"Report.lean").write_text(audit,encoding="utf-8")
        report=call("lean","-j1","Report.lean")
        print(report,end="")
        checked=set()
        for n,deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",report):
            require({x.strip() for x in deps.split(",")}<=AXIOMS,"axiom check failed for "+n)
            checked.add(n)
        checked.update(re.findall(r"'([^']+)' does not depend on any axioms",report))
        require(checked==set(names),f"unrecognized axiom output {set(names)^checked}")
        print("axiom reports",len(checked),"project modules",len(visited),flush=True)
        # A wrong experiment counts a common edge twice. The real identity is pair_two.
        bad="""import Endpoint
open Coins
theorem wrong_path (L a b x y : ℝ) :
    (pass L (tensor (pass a (askU x)) (pass b (askV y)))).w = L^2*a*b*x*y := by
  rw [pair_two]
  ring
"""
        (out/"Negative.lean").write_text(bad,encoding="utf-8")
        log=call("lean","-j1","Negative.lean",fail=True)
        require("unsolved goals" in log and "L" in log and "unknown" not in log.lower(),log)
        print("negative control rejected as expected\n"+log.strip(),flush=True)
        wrong="""import Six
open Coins
example : (sixWins sixColorSum sixSplit : ℝ) / (sixTotal sixColorSum sixSplit : ℝ) =
    4/5 := six_reversal.2.1
"""
        (out/"WrongScore.lean").write_text(wrong,encoding="utf-8")
        log=call("lean","-j1","WrongScore.lean",fail=True)
        require("type mismatch" in log.lower() and "73" in log and "unknown" not in log.lower(),log)
        print("wrong score rejected as expected\n"+log.strip(),flush=True)
        if args.fresh:
            print("Starting leanchecker from the empty environment",flush=True)
            print(call("leanchecker","--fresh","-v","Results").strip(),flush=True)
    require(not out.exists(),"build directory was not released")
    print(f"PASS. Temporary build released. Elapsed {monotonic()-t0:.1f} s.",flush=True)


if __name__=="__main__":
    main()

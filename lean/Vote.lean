import Conclusions
noncomputable section
namespace Coins

def choice (t : ℝ) := if t=0 then (0:ℝ) else if 0<t then 1 else -1

theorem choice_odd (t : ℝ) : choice (-t) = -choice t := by
  rcases lt_trichotomy t 0 with p|p|p
  · simp [choice,p.ne,not_lt.mpr p.le,neg_pos.mpr p]
  · simp [p,choice]
  · simp [choice,p,p.ne',not_lt.mpr p.le]

theorem choice_rule (t : ℝ) : |choice t| ≤ 1 ∧ t*choice t=|t| := by
  rcases lt_trichotomy t 0 with p|p|p
  · simp [choice,p.ne,not_lt.mpr p.le,abs_of_neg p]
  · simp [p,choice]
  · simp [choice,p,p.ne',abs_of_pos p]

/-- The randomized tie outputs have mean zero. A sign change of the other
coordinate leaves the vote invariant even at fixed question labels. -/
def score (i j : ℝ) (x : Vec) := atSpin x.row i j * choice x.i

theorem score_orbit (i j : ℝ) (x : Vec) :
    score i j x + score i j (flip x 1 (-1)) + score i j (flip x (-1) 1) +
    score i j (flip x (-1) (-1)) = 4*(i*|x.i|) := by
  simp only [score,atSpin,Vec.row,flip,neg_mul,one_mul,neg_neg,choice_odd]
  linarith only [congrArg (fun v => 4*i*v) (choice_rule x.i).2]

theorem Law.vote (X : Law) (i j : ℝ) :
    X.avg.ev (fun t => score i j (X.obs t)) = i * X.avg.ev (fun t => |(X.obs t).i|) := by
  have p := congrArg X.avg.ev (funext fun t => score_orbit i j (X.obs t))
  rw [X.avg.add,X.avg.add,X.avg.add,X.avg.smul,X.avg.smul,
    X.signs 1 (-1) (by norm_num) (by norm_num) (score i j),
    X.signs (-1) 1 (by norm_num) (by norm_num) (score i j),
    X.signs (-1) (-1) (by norm_num) (by norm_num) (score i j)] at p
  linarith only [p]

theorem Law.second (X : Law) :
    X.avg.ev (fun t => |(X.obs t).j|) = X.avg.ev (fun t => |(X.obs t).i|) :=
  X.swap (fun x => |x.i|)

def Law.cor (x : Law) := x.avg.ev (fun t => |(x.obs t).i|)
def sideScore (i j : ℝ) (x : Vec) := atSpin x.row i j * choice x.j

theorem Law.side_vote (X : Law) (i j : ℝ) :
    X.avg.ev (fun t => sideScore i j (X.obs t)) = j * X.cor := by
  have h : ∀ x, score j i (Vec.exchange x) = sideScore i j x := by
    intro x; simp only [score,sideScore,atSpin,Vec.row,Vec.exchange]; ring
  have z := X.swap (score j i)
  simp only [h] at z
  exact z.trans (X.vote j i)

structure Retained (m : ℝ) where
  profile : Trial
  en : profile.plan.cost 2 ≤ 1
  keep : m ≤ 4*profile.plan.mass
  q : ℝ
  lo : 0 ≤ q
  hi : q ≤ 1
  coeff : q^2=1/100000

def Retained.data {m : ℝ} (t : Retained m) := (t.profile.dilute t.q t.lo t.hi).law

theorem Retained.vote {m : ℝ} (t : Retained m) :
    m ≤ H*t.data.cor^2 ∧ ∀ i j, t.data.avg.ev (fun a => score i j (t.data.obs a)) = i*t.data.cor ∧
      t.data.avg.ev (fun a => sideScore i j (t.data.obs a)) = j*t.data.cor := by
  have h := (t.profile.unit_profile t.en t.q t.lo t.hi t.coeff).1
  refine ⟨?_,fun i j => ⟨t.data.vote i j,t.data.side_vote i j⟩⟩
  unfold H Retained.data Law.cor
  linarith only [h,t.keep]

def sideMass : List ℝ → ℝ
  | [] => 0
  | a::l => a+sideMass l

inductive Sources : List ℝ → List ℝ → Prop
  | nil : Sources [] []
  | add {l r} (m : ℝ) (u : Retained m) (s : Sources l r) :
      Sources (m::l) (u.data.cor::r)

def sqMass : List ℝ → ℝ
  | [] => 0
  | x::l => x^2+sqMass l

theorem sources_bound {l r} (s : Sources l r) : sideMass l ≤ H*sqMass r := by
  induction s with
  | nil => simp [sideMass,sqMass]
  | add m u _ ih =>
    rw [sideMass,sqMass,mul_add]
    exact add_le_add (u.vote).1 ih

theorem attenuate_all {s w q : ℝ} (_ls : 0 ≤ s) (lw : 0 ≤ w) (_lq : 0 ≤ q) (_hq : q ≤ 1)
    (u : s ≤ H*w) (tight : q=1 ∨ H*(q^2*w)=s) (small : H*(q^2*w) ≤ s) :
    q^2*w=s/H ∧ 0 ≤ q^2*w := by
  have h : 0 < H := by unfold H; norm_num
  have k : H*(q^2*w)=s := by
    rcases tight with t|t
    · subst q; rw [one_pow,one_mul] at small ⊢
      exact le_antisymm small u
    · exact t
  exact ⟨(eq_div_iff h.ne').mpr (by linarith only [k]),mul_nonneg (sq_nonneg q) lw⟩

end Coins

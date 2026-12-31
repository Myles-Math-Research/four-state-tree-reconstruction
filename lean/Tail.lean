import Tagged
noncomputable section
namespace Coins

/-! Control the second moment discarded by the tangent approximation.
This argument uses no full-observation estimate. -/

def Vec.rot (x : Vec) : Vec := ⟨x.k,x.i,x.j⟩

theorem rot_energy (x : Vec) : x.rot.energy = x.energy := by
  unfold Vec.rot Vec.energy size
  ring

theorem Bayes.rot {x y z : Vec} {d : ℝ} (h : Bayes x y z d) :
    Bayes x.rot y.rot z.rot d := by
  refine ⟨⟨h.bx.2.2,h.bx.1,h.bx.2.1⟩,⟨h.by'.2.2,h.by'.1,h.by'.2.1⟩,
    ⟨h.bz.2.2,h.bz.1,h.bz.2.1⟩,?_,h.lo,h.hi,h.w,?_,?_⟩
  all_goals simp only [Vec.rot]; linarith only [h.den,h.u,h.v]

theorem energy_three {x : Vec} (h : x.ok) : x.energy ≤ 3 := by
  have term : ∀ t : ℝ, |t| ≤ 1 → t^2 ≤ 1 := by
    intro t ht
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  unfold Vec.energy size
  linarith only [term _ h.1,term _ h.2.1,term _ h.2.2]

def tail (x y : Vec) := 64*(x.energy^2*y.energy+x.energy*y.energy^2)

theorem tail_first {x y z : Vec} {d : ℝ} (h : Bayes x y z d) :
    d*z.i^2 ≤ F₁ x y + tail x y := by
  have p := h.den
  have e := e2 _ x.j x.k _ y.j y.k _ h.bz.1 (p ▸ h.u)
  have a := vec_bounds x
  have b := vec_bounds y
  have c : 0 ≤ x.energy := a.2.2.2
  have g : 0 ≤ y.energy := b.2.2.2
  have s := cs3 x.i x.j x.k y.i y.j y.k
  change (z.i-x.i-y.i)^2 ≤ 4*(x.energy*y.energy) at e
  have m : z.i^2 ≤ 16*(x.energy+y.energy) := by
    linarith only [e,a.1,b.1,sq_nonneg (z.i-2*(x.i+y.i)),sq_nonneg (x.i-y.i),
      mul_le_mul_of_nonneg_left (energy_three h.bx) g,
      mul_le_mul_of_nonneg_left (energy_three h.by') c]
  have u := mul_le_mul h.hi m (sq_nonneg _) (by norm_num)
  have v := mul_le_mul u s (sq_nonneg _)
    (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (add_nonneg c g)))
  have id : d*z.i^2 = F₁ x y + d*z.i^2*(x.i*y.i+x.j*y.j+x.k*y.k)^2 := by
    unfold F₁ lin
    rw [← h.u,p]
    ring
  unfold tail
  change _ ≤ _ * (x.energy*y.energy) at v
  linarith only [id,v]

theorem tail_last {x y z : Vec} {d : ℝ} (h : Bayes x y z d) :
    d*z.k^2 ≤ F₃ x y + tail x y := by
  have u := tail_first h.rot
  unfold tail at u
  rw [rot_energy,rot_energy] at u
  exact u

theorem energy_four (x : Vec) :
    x.energy^2 ≤ 3*(x.i^4 + x.j^4 + x.k^4) := by
  unfold Vec.energy size
  linarith only [sq_nonneg (x.i^2-x.j^2),sq_nonneg (x.i^2-x.k^2),sq_nonneg (x.j^2-x.k^2)]

variable {Ω : Type} (A : Avg Ω)

def extra (X : Ω → Vec) := A.ev (fun t => (X t).k^4)
def extraOut (Z : Ω → Vec) (d : Ω → ℝ) := A.ev (fun t => d t * (Z t).k^4)
def swapFourth (X : Ω → Vec) := A.ev (fun t => (X t).j^4) = A.ev (fun t => (X t).i^4)

theorem four_mean {X : Ω → Vec} {a : ℝ} (s : swapFourth A X)
    (i : (moments A X).k ≤ 100000*a^2) (k : extra A X ≤ 100000*a^2) :
    A.ev (fun t => (X t).energy^2) ≤ 900000*a^2 := by
  have f := A.mono (fun t => energy_four (X t))
  unfold swapFourth at s
  rw [A.smul,A.add,A.add,s] at f
  unfold moments at i
  unfold extra at k
  dsimp only at i
  linarith only [i,k,f]

theorem tail_mean {X Y : Ω → Vec} {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (prod : independentXY A X Y)
    (i : A.ev (fun t => (X t).energy) ≤ 3*a) (j : A.ev (fun t => (Y t).energy) ≤ 3*b)
    (f : A.ev (fun t => (X t).energy^2) ≤ 900000*a^2)
    (g : A.ev (fun t => (Y t).energy^2) ≤ 900000*b^2) :
    A.ev (fun t => tail (X t) (Y t)) ≤ 172800000*a*b*(a+b) := by
  unfold tail
  rw [A.smul,A.add,prod (fun x => x.energy^2) Vec.energy,prod Vec.energy (fun x => x.energy^2)]
  have l := mul_le_mul f j (A.pos (fun t => (vec_bounds (Y t)).2.2.2))
    (mul_nonneg (by norm_num) (sq_nonneg _))
  have r := mul_le_mul i g (A.pos (fun _ => sq_nonneg _)) (by linarith)
  linarith only [l,r]

theorem fourth_last {X Y Z : Ω → Vec} {d : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (bayes : ∀ t, Bayes (X t) (Y t) (Z t) (d t)) (sign : signLaw A X Y)
    (e : A.ev (fun t => (X t).energy*(Y t).energy) ≤ 9*a*b) :
    extraOut A Z d ≤ extra A X + extra A Y + 200000*a*b := by
  let W₃ := fun x y : Vec => W x.rot y.rot
  have q : ∀ x y, sym W₃ x y = x.k^4+y.k^4 := by
    intro x y
    have t := (sym_pure x.rot y.rot).2
    simp only [W₃,sym,flip,Vec.rot,one_mul,neg_mul,neg_neg] at t ⊢
    linarith only [t]
  have w : A.ev (fun t => W₃ (X t) (Y t)) = extra A X + extra A Y := by
    rw [sign W₃]
    simp only [q,A.add,extra]
  have f : ∀ t, d t * (Z t).k^4 - W₃ (X t) (Y t) ≤
      4000*((X t).energy*(Y t).energy) := by
    intro t
    have u := (pointwise (bayes t).rot).2.2.2
    rw [(tangent_rewrite (bayes t).rot).2,rot_energy,rot_energy] at u
    exact u
  have p := A.mono f
  rw [A.sub,A.smul,w] at p
  unfold extraOut
  linarith only [p,e,mul_nonneg ha hb]

end Coins

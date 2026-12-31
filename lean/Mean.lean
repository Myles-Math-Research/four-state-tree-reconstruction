import Channel
noncomputable section
namespace Coins

/-- Only the laws of finite summation are needed. -/
structure Avg (Ω : Type) where
  ev : (Ω → ℝ) → ℝ
  add (f g : Ω → ℝ) : ev (fun x => f x + g x) = ev f + ev g
  smul (c : ℝ) (f : Ω → ℝ) : ev (fun x => c * f x) = c * ev f
  const (c : ℝ) : ev (fun _ => c) = c
  mono {f g : Ω → ℝ} : (∀ x, f x ≤ g x) → ev f ≤ ev g

variable {Ω : Type} (A : Avg Ω)

theorem Avg.sub (f g : Ω → ℝ) : A.ev (fun x => f x - g x) = A.ev f - A.ev g := by
  have h := A.add f (fun x => -1*g x)
  rw [A.smul] at h
  simpa only [neg_one_mul, sub_eq_add_neg] using h

theorem Avg.pos {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ A.ev f := by
  rw [← A.const 0]
  exact A.mono hf

theorem Avg.absBound (f g : Ω → ℝ) (h : ∀ x, |f x| ≤ g x) :
    |A.ev f| ≤ A.ev g := by
  rw [abs_le]
  constructor
  · have a := A.mono (f:=fun x => -1*g x) (g:=f)
      (fun x => by simpa only [neg_one_mul] using (abs_le.mp (h x)).1)
    rwa [A.smul,neg_one_mul] at a
  · exact A.mono (fun x => (abs_le.mp (h x)).2)

theorem scalarCS (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ s t : ℝ, 0 ≤ s^2*a-2*s*t*b+t^2*c) : b^2 ≤ a*c := by
  rcases ha.eq_or_lt with he|hp
  · subst a
    by_contra! bad
    have p : 0 < b^2 := by linarith
    have e := h (b*(c+1)) (b^2)
    linarith only [e, mul_nonneg (sq_nonneg (b^2)) hc, pow_pos p 2]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h b a]

theorem weightedCS (u f g : Ω → ℝ) (hu : ∀ x, 0 ≤ u x) :
    A.ev (fun x => u x*(f x*g x))^2 ≤
    A.ev (fun x => u x*f x^2) * A.ev (fun x => u x*g x^2) := by
  apply scalarCS
  · exact A.pos fun x => mul_nonneg (hu x) (sq_nonneg _)
  · exact A.pos fun x => mul_nonneg (hu x) (sq_nonneg _)
  intro s t
  rw [← A.smul,← A.smul,← A.smul,← A.sub,← A.add]
  apply A.pos
  intro x
  linarith only [mul_nonneg (hu x) (sq_nonneg (s*f x-t*g x))]

theorem cauchy (f g : Ω → ℝ) :
    A.ev (fun x => f x*g x)^2 ≤ A.ev (fun x => f x^2) * A.ev (fun x => g x^2) := by
  simpa only [one_mul] using weightedCS A (fun _ => 1) f g (fun _ => zero_le_one)

theorem upper (f : Ω → ℝ) : A.ev f ^ 2 ≤ A.ev (fun x => f x ^ 2) := by
  simpa only [mul_one,one_pow,A.const] using cauchy A f (fun _ => 1)

theorem interpolation (f : Ω → ℝ) :
    A.ev (fun x => f x ^ 2) ^ 3 ≤ A.ev (fun x => |f x|) ^ 2 * A.ev (fun x => f x ^ 4) := by
  have a := weightedCS A (fun x => |f x|) (fun _ => 1) (fun x => |f x|) (fun _ => abs_nonneg _)
  have b := cauchy A (fun x => |f x|) (fun x => f x^2)
  simp only [one_mul,one_pow,mul_one,← sq,sq_abs] at a
  simp only [sq_abs,← pow_mul,show 2*2=4 from rfl] at b
  have p := A.pos (f:=fun x => f x^2) (fun _ => sq_nonneg _)
  rcases p.eq_or_lt with he|hp
  · rw [← he]
    simp only [zero_pow (by decide : 3≠0)]
    exact mul_nonneg (sq_nonneg _) (A.pos fun i => by rw [show (4:ℕ)=2*2 from rfl, pow_mul]; exact sq_nonneg _)
  apply le_of_mul_le_mul_left _ hp
  have c := pow_le_pow_left₀ (sq_nonneg _) a 2
  rw [mul_pow] at c
  linarith only [c,mul_le_mul_of_nonneg_left b (sq_nonneg (A.ev (fun x => |f x|)))]

/-- Sign randomization and all decoder randomization can be fixed before
the states are drawn, provided every seed meets the same cost constraint. -/
theorem fix_seed (f : Ω → ℝ) {v : ℝ} (h : v < A.ev f) : ∃ t, v < f t := by
  by_contra! bad
  have a := A.mono (g:=fun _ => v) bad
  rw [A.const] at a
  linarith

theorem weak_domination (X Y : Ω → ℝ)
    (tower : A.ev (fun i => X i * Y i) = A.ev (fun i => X i ^ 2)) :
    A.ev (fun i => X i ^ 2) ≤ A.ev (fun i => Y i ^ 2) := by
  have a := cauchy A X Y
  rw [tower] at a
  have b := A.pos (f:=fun i => Y i^2) (fun _ => sq_nonneg _)
  by_contra! bad
  linarith only [a,mul_lt_mul_of_pos_left bad (lt_of_le_of_lt b bad)]

end Coins

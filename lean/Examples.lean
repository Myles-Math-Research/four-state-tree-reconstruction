import Boundary
noncomputable section
namespace Coins

/-- For two identical independent votes, a disagreement is a tie.
The mean absolute value of the unnormalised coefficient is unchanged. -/
theorem two_votes (t : ℝ) (h : 0 ≤ t) :
    (|t+t|+|t-t|+|-t+t|+|-t-t|)/4 = t := by
  rw [abs_of_nonneg (by linarith : 0 ≤ t+t),sub_self,neg_add_cancel,
    abs_of_nonpos (by linarith : -t-t ≤ 0),abs_zero]
  ring

theorem four_votes (a b c d : ℝ) :
    (tensor (tensor (askU a) (askU b)) (tensor (askV c) (askV d))).w = (a+b)*(c+d) := by
  simp [tensor,askU,askV]

theorem four_weak (x C : ℝ) (p : 0 ≤ x) (small : x ≤ 1/4) (pc : 0 ≤ C)
    (shape : C^2*(1+15*x^2)=16*x^2) :
    2*x ≤ C ∧ C ≤ 4*x := by
  have z := pow_le_pow_left₀ p small 2
  have q := mul_le_mul_of_nonneg_left z (sq_nonneg C)
  constructor
  · apply le_of_sq_le_sq _ pc
    linarith only [shape,q,sq_nonneg C]
  · apply le_of_sq_le_sq _ (by linarith)
    linarith only [shape,sq_nonneg (C*x)]

theorem two_weak (x C : ℝ) (p : 0 < x) (_c : 0 ≤ C)
    (shape : C^2*(1+3*x^2)=4*x^2) : C < 2*x := by
  by_contra! h
  have s := pow_le_pow_left₀ (show 0 ≤ 2*x by linarith) h 2
  have a : 0 < C := by linarith
  linarith only [shape,s,pow_pos (mul_pos a p) 2]

/-- A weak common edge multiplies correlation by t and capacity by t². -/
theorem common_edge (t x : ℝ) (C : ℝ) (h : C ≤ 4*x) (x0 : x=1/4) :
    t^2*C ≤ 16*(t*x)^2 := by
  subst x
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t)]

end Coins

import Block
noncomputable section
namespace Coins

/-- At levels 2h-1,2h replace one edge of strength squared r by
two strictly noisy edges with the same composite channel. -/
theorem subdivide (r : ℝ) (a : 0 < r) (b : r < 1) :
    let s := (1+r)/2
    1/2 ≤ s ∧ s < 1 ∧ 0 < r/s ∧ r/s < 1 ∧ s*(r/s)=r := by
  dsimp
  have p : 0 < (1+r)/2 := by linarith
  exact ⟨by linarith,by linarith,div_pos a p, (div_lt_iff₀ p).mpr (by linarith),
    mul_div_cancel₀ _ p.ne'⟩

/-- LL and RR preserve parity; the other two transitions leave the active tree. -/
theorem parity (old first second : Bool) (p : first = second) :
    ((old ^^ first) ^^ second) = old := by subst second; cases old <;> cases first <;> decide

/-- The odd frontier has two different questions per active parent. -/
theorem odd_pair (a b s t : ℝ) :
    (tensor (pass a (askU s)) (pass b (askV t))).w = (a*b)*(s*t) := by
  simp only [tensor,pass,askU,askV]; ring

/-- One potential exit per new active word. Each inactive edge afterward has
parameter 1/4, hence contributes factor 1/2 per remaining level in a union bound. -/
theorem exit_at (h k : ℕ) :
    (2:ℝ)^h*(1/8:ℝ)^h*(1/2:ℝ)^(2*k) = (1/4:ℝ)^(h+k) := by
  rw [← mul_pow,pow_mul,pow_add]
  norm_num

theorem exits (m : ℕ) :
    accum (fun i => (2:ℝ)^(i+1)*(1/8:ℝ)^(i+1)*(1/2:ℝ)^(2*(m-(i+1)))) m =
      m*(1/4:ℝ)^m := by
  suffices ∀ k, k ≤ m → accum (fun i => (2:ℝ)^(i+1)*(1/8:ℝ)^(i+1)*
      (1/2:ℝ)^(2*(m-(i+1)))) k = k*(1/4:ℝ)^m from this m le_rfl
  intro k
  induction k with
  | zero => simp [accum]
  | succ k ih =>
    intro h
    rw [accum,ih (by omega),exit_at,show k+1+(m-(k+1))=m by omega]
    push_cast
    ring

theorem vanish (m : ℕ) : (m:ℝ)*(1/4:ℝ)^m ≤ (1/2:ℝ)^m := by
  have d : (m:ℝ) ≤ (2:ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=n)]
  have h := mul_le_mul_of_nonneg_right d (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) m)
  rwa [← mul_pow,show (2:ℝ)*(1/4)=1/2 by norm_num] at h

/-- Keeping every observation on the active tree gives a lower bound.
For the converse, the inactive reports are independent after recoupling. -/
theorem couple {Ω : Type} (A : Avg Ω) (x y bad : Ω → ℝ) (u : ℝ)
    (point : ∀ i, x i ≤ y i + bad i) (guess : A.ev y ≤ 1/2+u) :
    A.ev x - 1/2 ≤ u + A.ev bad := by
  have h := A.mono point
  rw [A.add] at h
  linarith

theorem two_general (L a b C : ℝ) (l : 0 ≤ L) (h : L ≤ 1) (c : 0 ≤ C)
    (sum : C ≤ L^2*(a^2+b^2)) (m : a^2 ≤ b^2) :
    C*(C-L^2*b^2) ≤ 2*(L*a*b)^2 := by
  have d : C ≤ 2*L^2*b^2 := by linarith only [sum,mul_le_mul_of_nonneg_left m (sq_nonneg L)]
  have e : C-L^2*b^2 ≤ L^2*a^2 := by linarith
  linarith only [mul_le_mul_of_nonneg_left e c, mul_le_mul_of_nonneg_right d
    (mul_nonneg (sq_nonneg L) (sq_nonneg a)),
    mul_le_mul_of_nonneg_right (show L^2 ≤ 1 by nlinarith) (sq_nonneg (L*a*b))]

/-- Clipping the sum of local side capacities at one preserves a common
total budget. It only reduces each individual vote requirement. -/
theorem cap_sides (s x : ℝ) (_p : 0 ≤ s) (q : 0 ≤ x) :
    0 ≤ 1/(max 1 s) ∧ x/(max 1 s) ≤ x ∧ s/(max 1 s) = min 1 s := by
  have h : 1 ≤ max 1 s := le_max_left _ _
  refine ⟨div_nonneg zero_le_one (by linarith),div_le_self q h,?_⟩
  rcases le_total 1 s with a|a
  · rw [max_eq_right a,min_eq_left a,div_self (by linarith)]
  · rw [max_eq_left a,min_eq_right a,div_one]

/-- Conditioning on the first redraw along a chosen ray gives the
receiver at most a prefix of the full side star. -/
theorem side_upper {Ω : Type} (A : Avg Ω) (f : Ω → ℝ) (b S K : ℝ)
    (pos : 0 ≤ b) (oracle : b ≤ A.ev f) (prefix_bound : ∀ i, f i ^ 2 ≤ K*S) :
    b^2 ≤ K*S := by
  have e := A.mono (g:=fun _ => K*S) prefix_bound
  rw [A.const] at e
  exact le_trans (pow_le_pow_left₀ pos oracle 2) (le_trans (upper A f) e)

end Coins

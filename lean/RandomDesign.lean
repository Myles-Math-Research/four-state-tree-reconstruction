import Examples
noncomputable section
namespace Coins

/-! The labels are random before any evidence is seen. All probabilities below
refer to that design randomness. The receiver still knows the realized design. -/
variable {Ω : Type} (A : Avg Ω)

/-- Conditional Jensen for the optimal correlation given the design. -/
theorem conditional_square {T : Type} (B : Ω → Avg T) (f : Ω → T → ℝ)
    {m : ℝ} (e : A.ev (fun i => (B i).ev (fun j => (f i j)^2)) ≤ m) :
    A.ev (fun i => (B i).ev (fun j => |f i j|)^2) ≤ m := by
  apply le_trans _ e
  apply A.mono
  intro i
  simpa only [sq_abs] using upper (B i) (fun j => |f i j|)

/-- Probability of a good label assignment. The event variable b has
values zero and one. The positive scale s is a lower bound on the mean. -/
theorem good_probability (f b : Ω → ℝ) (s K : ℝ) (hs : 0 < s)
    (mean : s ≤ A.ev f) (second : A.ev (fun i => f i^2) ≤ K*s^2)
    (event : ∀ i, b i^2 = b i)
    (cut : ∀ i, f i ≤ s/2+b i*f i) : 1 ≤ 4*K*A.ev b := by
  have m := A.mono cut
  rw [A.add,A.const] at m
  have n : 0 ≤ A.ev b := A.pos (fun i => (event i) ▸ sq_nonneg (b i))
  have cs := cauchy A b f
  simp only [event] at cs
  have h := pow_le_pow_left₀ (show 0 ≤ s/2 by linarith)
    (show s/2 ≤ A.ev (fun i => b i*f i) by linarith) 2
  apply le_of_mul_le_mul_right _ (pow_pos hs 2)
  linarith only [cs,h,mul_le_mul_of_nonneg_left second n]

theorem mask_pair (n k : ℝ) (hn : 3 ≤ n) (half : n ≤ 2*k) (extra : 2 ≤ k) :
    n*(n-1) ≤ 6*k*(k-1) := by
  have h := mul_le_mul half (show n-1 ≤ 2*k-1 by linarith)
    (by linarith) (by linarith)
  linarith only [h,mul_nonneg (show 0 ≤ k by linarith) (sub_nonneg.mpr extra)]

theorem mask_size (n : ℕ) (hn : 3 ≤ n) :
    n ≤ 2*((n+1)/2) ∧ 2 ≤ (n+1)/2 ∧ 2*((n+1)/2) ≤ n+1 := by omega

theorem mask_cov (n k p q : ℝ) (hn : 3 ≤ n) (hk : k ≤ n) (pos : 0 ≤ k)
    (one : n*p=k) (two : n*(n-1)*q=k*(k-1)) : q ≤ p^2 := by
  have s := congrArg (fun x : ℝ => x^2) one
  apply le_of_mul_le_mul_left _ (show 0 < n^2*(n-1) by
    exact mul_pos (pow_pos (by linarith) _) (by linarith))
  linarith only [congrArg (fun z => (n-1)*z) s,congrArg (fun z => n*z) two,
    mul_le_mul_of_nonneg_left hk pos]

variable {ι : Type}

def portion (w : ι → ℝ) (e : ι → Ω → ℝ) : List ι → Ω → ℝ
  | [], _ => 0
  | i::l, t => w i * e i t + portion w e l t

theorem portion_prod (w : ι → ℝ) (e : ι → Ω → ℝ) (l : List ι) (g : Ω → ℝ) (u : ℝ)
    (h : ∀ i ∈ l, A.ev (fun t => e i t*g t) = u) :
    A.ev (fun t => portion w e l t*g t) = weight w l*u := by
  induction l with
  | nil => simp [portion,weight,A.const]
  | cons i l ih =>
    simp only [portion,weight,add_mul,mul_assoc,A.add,A.smul,h i (by simp)]
    rw [ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem portions (w : ι → ℝ) (e : ι → Ω → ℝ) (l r : List ι) (q : ℝ)
    (h : ∀ i ∈ l, ∀ j ∈ r, A.ev (fun t => e i t*e j t) = q) :
    A.ev (fun t => portion w e l t * portion w e r t) = weight w l*weight w r*q := by
  rw [portion_prod A w e l _ (weight w r*q) _,mul_assoc]
  intro i hi
  simp_rw [mul_comm (e i _)]
  apply portion_prod
  intro j hj
  simp_rw [mul_comm (e j _)]
  exact h i hi j hj

theorem mask_good (t b : Ω → ℝ) (m : ℝ) (p : 0 < m)
    (mean : m ≤ 6*A.ev t) (cut : ∀ i, t i ≤ m/12 + m*b i) :
    1 ≤ 12*A.ev b := by
  have a := A.mono cut
  rw [A.add,A.const,A.smul] at a
  apply le_of_mul_le_mul_left _ p
  linarith only [a,mean]

/-- Lower tail for a sample without replacement. -/
theorem mask_variance (w : ι → ℝ) (e : ι → Ω → ℝ) (l : List ι) (r : ℝ)
    (hw : ∀ i ∈ l, 0 ≤ w i ∧ w i ≤ r)
    (sq : ∀ i ∈ l, A.ev (fun t => e i t ^ 2) ≤ 1)
    (cross : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → A.ev (fun t => e i t * e j t) ≤ 0)
    (uniq : l.Nodup) :
    A.ev (fun t => portion w e l t ^ 2) ≤ r*weight w l := by
  induction l with
  | nil => simp [portion,weight,A.const]
  | cons i l ih =>
    have u := List.nodup_cons.mp uniq
    have rest : ∀ j ∈ l, 0 ≤ w j ∧ w j ≤ r :=
      fun j hj => hw j (List.mem_cons_of_mem _ hj)
    have z := ih rest (fun j hj => sq j (List.mem_cons_of_mem _ hj))
      (fun j hj k hk => cross j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk)) u.2
    have wi := hw i (by simp)
    have c : A.ev (fun t => e i t * portion w e l t) ≤ 0 := by
      suffices ∀ s : List ι, (∀ j ∈ s, j ∈ l) →
          A.ev (fun t => e i t * portion w e s t) ≤ 0 from this l (by simp)
      intro s
      induction s with
      | nil => simp [portion,A.const]
      | cons j s ind =>
        intro sub
        have mem := sub j (by simp)
        have v := cross i (by simp) j (List.mem_cons_of_mem _ mem)
          (fun a => u.1 (a ▸ mem))
        have t := ind (fun k h => sub k (List.mem_cons_of_mem _ h))
        simp only [portion,mul_add,← mul_assoc (e i _) (w j),mul_comm (e i _) (w j),
          mul_assoc (w j),A.add,A.smul]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (rest j mem).1 v) t
    have g : ∀ t, portion w e (i::l) t ^ 2 =
        (w i)^2*e i t^2 + (2*w i)*(e i t*portion w e l t) + portion w e l t^2 := by
      intro t; rw [portion]; ring
    simp only [g,A.add,A.smul,weight]
    linarith only [z,mul_le_mul_of_nonneg_left (sq i (by simp)) (sq_nonneg (w i)),
      mul_le_mul_of_nonneg_right wi.2 wi.1, mul_nonpos_of_nonneg_of_nonpos wi.1 c]

theorem mask_short (x b : Ω → ℝ) (r m : ℝ) (pos : 0 < m)
    (var : A.ev (fun t => x t^2) ≤ r*m)
    (cut : ∀ t, m^2*b t ≤ 16*x t^2) : m*A.ev b ≤ 16*r := by
  have f := A.mono cut
  rw [A.smul,A.smul] at f
  apply le_of_mul_le_mul_left _ pos
  linarith only [f,var]

end Coins

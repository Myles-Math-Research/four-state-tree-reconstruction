import Rates
noncomputable section
namespace Coins

/-- The inputs named logStep and logNext are just the endpoint bounds
for integrating 1/t over a positive interval. -/
theorem log_error (k l L θ z u v : ℝ) (hk : 4 ≤ k) (hl : 1 ≤ l) (ord : l ≤ L)
    (ht : 0 ≤ θ) (ht' : θ ≤ 2) (hz : z=θ/(k*L))
    (logStep : 1/k ≤ L-l ∧ L-l ≤ 1/(k-1))
    (logNext : (L-l)/L ≤ v ∧ v ≤ (L-l)/l)
    (logMul : z-z^2 ≤ u ∧ u ≤ z) :
    0 ≤ θ*v-u ∧ θ*v-u ≤ 8*(1/(k-1)-1/k) := by
  have kp : 0 < k := by linarith
  have mp : 0 < k-1 := by linarith
  have lp : 0 < l := by linarith
  have Lp : 0 < L := by linarith
  have gap : 1/(k-1)-1/k = 1/(k*(k-1)) := by field_simp; ring
  have pos := div_pos (show (0:ℝ)<1 by norm_num) (mul_pos kp mp)
  have small : 0 ≤ z := by rw [hz]; exact div_nonneg ht (mul_pos kp Lp).le
  have zu : z ≤ 2/k := by
    rw [hz,div_le_div_iff₀ (mul_pos kp Lp) kp]
    linarith only [mul_le_mul_of_nonneg_left ht' kp.le,
      mul_le_mul_of_nonneg_left (le_trans hl ord) kp.le]
  have z2 : z^2 ≤ 4*(1/(k-1)-1/k) := by
    apply le_trans (pow_le_pow_left₀ small zu 2)
    rw [gap,div_pow,← mul_div_assoc]
    apply (div_le_div_iff₀ (pow_pos kp 2) (mul_pos kp mp)).mpr
    linarith
  have lower : 1/(k*L) ≤ v := by
    apply le_trans _ logNext.1
    rw [show 1/(k*L)=1/k/L by ring]
    exact div_le_div_of_nonneg_right logStep.1 Lp.le
  have hi : v ≤ 1/((k-1)*l) := by
    apply le_trans logNext.2
    rw [show 1/((k-1)*l)=1/(k-1)/l by field_simp]
    exact div_le_div_of_nonneg_right logStep.2 lp.le
  have diff : 1/((k-1)*l)-1/(k*L) ≤ 2*(1/(k-1)-1/k) := by
    rw [gap]
    have e := (le_div_iff₀ mp).mp logStep.2
    have t := mul_le_mul_of_nonneg_right hl Lp.le
    have bound : k*L-(k-1)*l ≤ 2*(l*L) := by linarith
    have ident : 1/((k-1)*l)-1/(k*L) = (k*L-(k-1)*l)/(l*L)/(k*(k-1)) := by
      field_simp
    rw [ident,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (mul_pos lp Lp)).mpr bound) (mul_pos kp mp).le
  rw [show θ/(k*L)=θ*(1/(k*L)) by ring] at hz
  constructor
  · linarith only [mul_le_mul_of_nonneg_left lower ht,hz,logMul.2]
  · have g : v-1/(k*L) ≤ 2*(1/(k-1)-1/k) := by linarith
    linarith only [mul_le_mul_of_nonneg_left g ht,
      mul_le_mul_of_nonneg_right ht' (show 0 ≤ 2*(1/(k-1)-1/k) by rw [gap]; linarith),
      logMul.1,hz,z2]

/-- Telescoping comparison of log P and θ log log. -/
theorem log_product (n : ℕ) (d b : ℕ → ℝ)
    (e : ∀ i, i < n → 0 ≤ d (i+1)-d i ∧ d (i+1)-d i ≤ 8*(b i-b (i+1))) :
    d 0 ≤ d n ∧ d n ≤ d 0 + 8*(b 0-b n) := by
  induction n with
  | zero => constructor <;> linarith
  | succ n ih =>
    have h := e n (Nat.lt_succ_self _)
    have r := ih (fun i p => e i (Nat.lt_succ_of_lt p))
    constructor <;> linarith

/-- Stieltjes-style comparison using only the endpoint bounds on
integrals of a decreasing density and the normalized step weights. -/
theorem integral_sandwich (n : ℕ) (f I w : ℕ → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : ∀ i, i<n → f (i+1) ≤ I (i+1)-I i ∧ I (i+1)-I i ≤ f i)
    (h : ∀ i, i<n → a*f (i+1) ≤ w i ∧ w i ≤ b*f (i+1)) :
    a*(I n-I 0-f 0+f n) ≤ accum w n ∧ accum w n ≤ b*(I n-I 0) := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    have x := hi n (Nat.lt_succ_self _)
    have y := h n (Nat.lt_succ_self _)
    have r := ih (fun i p => hi i (Nat.lt_succ_of_lt p)) (fun i p => h i (Nat.lt_succ_of_lt p))
    rw [accum]
    constructor <;> linarith only [r,y,mul_le_mul_of_nonneg_left x.2 ha,mul_le_mul_of_nonneg_left x.1 hb]

theorem equal_rate (F C W I c d a b : ℝ) (_hd : d ≥ 0) (hc : c ≥ 0)
    (lo : c*C ≤ F^2) (hi : F^2 ≤ d*C) (pos : 0 ≤ C)
    (pow : C^2*W=1) (_en : 0 ≤ W) (h : 0 ≤ I)
    (lower : a*W ≤ I) (upper : I ≤ b*W) :
    a*c^2 ≤ I*F^4 ∧ I*F^4 ≤ b*d^2 := by
  have p := pow_le_pow_left₀ (mul_nonneg hc pos) lo 2
  have q := pow_le_pow_left₀ (sq_nonneg _) hi 2
  have t : W*(c*C)^2=c^2 := by linarith only [congrArg (fun z => c^2*z) pow]
  have u : W*(d*C)^2=d^2 := by linarith only [congrArg (fun z => d^2*z) pow]
  constructor
  · have v := mul_le_mul_of_nonneg_right lower (sq_nonneg (c*C))
    linarith only [v,mul_le_mul_of_nonneg_left p h,congrArg (fun z => a*z) t]
  · have v := mul_le_mul_of_nonneg_right upper (sq_nonneg (d*C))
    linarith only [v,mul_le_mul_of_nonneg_left q h,congrArg (fun z => b*z) u]

end Coins

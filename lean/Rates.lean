import Energy
noncomputable section
namespace Coins

theorem harmonic (a b u v t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (one : a+b=1) (hu : 0 < u) (hv : u ≤ v) (ht : 0 ≤ t)
    (eq : t*(a*v+b*u)=u*v) :
    u ≤ t ∧ t ≤ a*u+b*v ∧ t^2 ≤ a*u^2+b*v^2 := by
  have den : 0 < a*v+b*u := by
    linarith only [mul_nonneg ha (sub_nonneg.mpr hv),hu,congrArg (fun q => q*u) one]
  have low : u ≤ t := by
    apply le_of_mul_le_mul_right _ den
    linarith only [eq,congrArg (fun q => q*(u*v)) one,
      mul_nonneg (mul_nonneg hb hu.le) (sub_nonneg.mpr hv)]
  have mid : t ≤ a*u+b*v := by
    apply le_of_mul_le_mul_right _ den
    linarith only [eq,mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u-v)),
      congrArg (fun q => q^2*(u*v)) one]
  have top := pow_le_pow_left₀ ht mid 2
  refine ⟨low,mid,?_⟩
  linarith only [top,mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u-v)),
    congrArg (fun q => q*(a*u^2+b*v^2)) one]

/-- W is the next inverse power divided by the layer multiplier to that power.
The current inverse power is 1+t^d. -/
theorem shift (a b u v t W : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (one : a+b=1) (hu : 0 < u) (hv : u ≤ v) (ht : 0 ≤ t)
    (eq : t*(a*v+b*u)=u*v) :
    ((u=W-a ∧ v=W-b) → b ≤ 1+t-W ∧ 1+t-W ≤ 2*a*b) ∧
    ((u^2=W-a^2 ∧ v^2=W-b^2) → 1-a^2 ≤ 1+t^2-W ∧ 1+t^2-W ≤ 3*a*b) := by
  obtain ⟨f,g,h⟩ := harmonic a b u v t ha hb one hu hv ht eq
  have e := congrArg (fun q => q*W) one
  constructor
  · rintro ⟨i,j⟩
    rw [i,j] at g
    constructor <;> linarith only [e,g,f,i,one,congrArg (fun q : ℝ => q^2) one]
  · rintro ⟨i,j⟩
    have r := pow_le_pow_left₀ hu.le f 2
    rw [i,j] at h
    constructor <;> linarith only [e,h,i,r,congrArg (fun q : ℝ => q^3) one,
      congrArg (fun q => 3*a*b*q) one]

theorem layer (k z l a b s : ℝ) (hk : 4 ≤ k) (hz : 0 ≤ z) (hz' : z ≤ 2)
    (hl : 1 ≤ l) (fa : k*a=k-1) (fb : k*b=1+z/l) (hs : s=a+b) :
    0 < b ∧ b ≤ a ∧ a < 1 ∧ 1 ≤ s ∧ s ≤ 2 ∧ 1/(2*k) ≤ b/s ∧ b/s ≤ 3/k := by
  have kp : 0 < k := by linarith
  have lp : 0 < l := by linarith
  have g := div_nonneg hz lp.le
  have t : z/l ≤ 2 := by rw [div_le_iff₀ lp]; linarith
  have bp : 0 < b := pos_of_mul_pos_right (by linarith : 0 < k*b) kp.le
  have ba : b ≤ a := le_of_mul_le_mul_left (by linarith : k*b ≤ k*a) kp
  have ap : a < 1 := lt_of_mul_lt_mul_left (by linarith : k*a < k*1) kp.le
  have sp : 1 ≤ s := le_of_mul_le_mul_left (by rw [hs]; linarith : k*1 ≤ k*s) kp
  have sl : s ≤ 2 := by linarith
  have ps : 0 < s := by linarith
  refine ⟨bp,ba,ap,sp,sl,?_,?_⟩
  · rw [div_le_div_iff₀ (by linarith) ps]; linarith
  · rw [div_le_div_iff₀ ps kp]; linarith

theorem uniform_shift (a b k e : ℝ) (hb : 0 ≤ b) (hs : a+b=1)
    (_hk : 0 < k) (lo : 1/(2*k) ≤ b) (hi : b ≤ 3/k)
    (h : (b ≤ e ∧ e ≤ 2*a*b) ∨ (1-a^2 ≤ e ∧ e ≤ 3*a*b))
    (pos : 0 ≤ a) : 1/(2*k) ≤ e ∧ e ≤ 9/k := by
  have t := mul_nonneg hb hb
  have u := mul_nonneg pos hb
  have v := congrArg (fun x => x*b) hs
  have w := congrArg (fun x => x*a) hs
  have m : 9/k = 3*(3/k) := by ring
  rw [m]
  rcases h with h|h <;> constructor <;> linarith

def accum (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => accum f n + f n

/-- Telescoping in normalized units. Includes the terminal contribution. -/
theorem telescope (n : ℕ) (u w : ℕ → ℝ)
    (step : ∀ i, i < n → w i/2 ≤ u i-u (i+1) ∧ u i-u (i+1) ≤ 9*w i) :
    u n + accum w n/2 ≤ u 0 ∧ u 0 ≤ u n+9*accum w n := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    have h := step n (Nat.lt_succ_self _)
    have r := ih (fun i p => step i (Nat.lt_succ_of_lt p))
    rw [accum]
    constructor <;> linarith

theorem product_step (s P R W Z a b : ℝ) (_ps : 0 < s) (pp : 0 < P)
    (eq : R=P*s) (lower : a ≤ Z-W/s) (upper : Z-W/s ≤ b) :
    a/P ≤ Z/P-W/R ∧ Z/P-W/R ≤ b/P := by
  rw [eq,mul_comm P s,show W/(s*P)=W/s/P by ring,← sub_div]
  exact ⟨div_le_div_of_nonneg_right lower pp.le,div_le_div_of_nonneg_right upper pp.le⟩

end Coins

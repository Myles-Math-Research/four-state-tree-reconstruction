import Mean
import Charge
noncomputable section
namespace Coins

/-- Here p and k are the second and fourth moments of a binary posterior.
The energy includes x (not x squared) at the current vertex. -/
inductive Binary : ℝ → ℝ → ℝ → ℝ → Prop
  | tip (x E : ℝ) (lo : 0 ≤ x) (ok : x ≤ E) : Binary x E x (x^2)
  | step {x E p k : ℝ} (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1)
       (child : Binary x E p k) : Binary (t^2*x) E (t^2*p) (t^4*k)
  | fork {a b E p k q l r s : ℝ} (left : Binary a (E-b) p k) (right : Binary b (E-a) q l)
       (pos : 0 ≤ r) (low : p+q-2*p*q ≤ r) (high : r ≤ p+q-p*q)
       (moment : s ≤ k+l+4000*p*q) : Binary (a+b) E r s

/-- On a sign orbit there is zero mass at incompatible observations. -/
def fused (x y : ℝ) := if x*y=1 then 1 else (x+y-2*x*y)/(1-x*y)

theorem binary_bounds (x y : ℝ) (a : 0 ≤ x) (b : 0 ≤ y) (c : x ≤ 1) (d : y ≤ 1) :
    x+y-2*x*y ≤ fused x y ∧ fused x y ≤ x+y-x*y := by
  have u := mul_nonneg a b
  have v := mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr d)
  have m := mul_le_of_le_one_right a d
  have n := mul_le_of_le_one_left b c
  unfold fused
  split
  · constructor <;> linarith
  · have h : 0 < 1-x*y := by rcases lt_or_eq_of_le (le_trans m c) with q|q <;> first | linarith | contradiction
    rw [le_div_iff₀ h,div_le_iff₀ h]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right m u,mul_le_mul_of_nonneg_right n u]
    · linarith only [mul_nonneg u v]

theorem binary_pair (x y : ℝ) (a : |x| ≤ 1) (b : |y| ≤ 1) :
    ((x+y)^2/(1+x*y)+(x-y)^2/(1-x*y))/2 = fused (x^2) (y^2) := by
  have i := pow_le_pow_left₀ (abs_nonneg _) a 2
  have j := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs, one_pow] at i j
  unfold fused
  split
  next h =>
    have ii : x^2 = 1 := le_antisymm i (h ▸ mul_le_of_le_one_right (sq_nonneg x) j)
    have jj : y^2 = 1 := le_antisymm j (h ▸ mul_le_of_le_one_left (sq_nonneg y) i)
    have cc : x*y = 1 ∨ x*y = -1 := by
      have hz : (x*y-1)*(x*y+1) = 0 := by linarith only [h]
      rcases mul_eq_zero.mp hz with g|g
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases cc with k|k <;> rw [k] <;> norm_num <;> linarith
  next h =>
    have hn : 1-x^2*y^2 ≠ 0 := by intro b; exact h (by linarith)
    have hp : 1+x*y ≠ 0 := by
      intro k
      apply h
      linarith only [congrArg (fun z : ℝ => z^2) (show x*y = -1 by linarith)]
    have hm : 1-x*y ≠ 0 := by
      intro k
      apply h
      linarith only [congrArg (fun z : ℝ => z^2) (show x*y = 1 by linarith)]
    field_simp
    ring

theorem binary_control {x E p k : ℝ} (h : Binary x E p k) :
    0 ≤ x ∧ 0 ≤ p ∧ p ≤ x ∧ x*(1-E) ≤ p ∧ k ≤ 2000*x^2 := by
  induction h with
  | tip x E lo ok =>
    exact ⟨lo,lo,le_rfl,by nlinarith [mul_nonneg lo (le_trans lo ok)],by nlinarith [sq_nonneg x]⟩
  | step t _ _ _ ih =>
    obtain ⟨a,b,c,d,e⟩ := ih
    have ts := sq_nonneg t
    refine ⟨mul_nonneg ts a,mul_nonneg ts b,mul_le_mul_of_nonneg_left c ts,?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_left d ts]
    · linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (t^2))]
  | fork _ _ pos low high moment l r =>
    obtain ⟨a,b,c,d,e⟩ := l
    obtain ⟨u,v,w,y,z⟩ := r
    have prod := mul_le_mul c w v a
    exact ⟨add_nonneg a u,pos,by linarith [mul_nonneg b v],by linarith,by linarith⟩

theorem binary_rate {x E p k v : ℝ} (h : Binary x E p k) (he : E ≤ 1/2)
    (intp : p^3 ≤ v^2 * k) : x ≤ 16000*v^2 := by
  obtain ⟨pos,_,_,low,high⟩ := binary_control h
  rcases pos.eq_or_lt with hz|hp
  · rw [← hz]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  have e : x/2 ≤ p := by nlinarith
  linarith only [pow_le_pow_left₀ (show 0 ≤ x/2 by linarith) e 3,
    intp,mul_le_mul_of_nonneg_left high (sq_nonneg v)]

/-- Binary star: no internal transmission, one branch per weak vote. -/
theorem star_pair {x y p q k l r s : ℝ} (a : Binary x x p k) (b : Binary y y q l)
    (pos : 0 ≤ r) (low : p+q-2*p*q ≤ r) (high : r ≤ p+q-p*q)
    (moment : s ≤ k+l+4000*p*q) : Binary (x+y) (x+y) r s := by
  apply Binary.fork _ _ pos low high moment
  · rwa [add_sub_cancel_right]
  · rwa [add_sub_cancel_left]

end Coins

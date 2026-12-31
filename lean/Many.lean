import RandomDesign
noncomputable section
namespace Coins

/-- Pair a coordinate with a side star. Products of label averages come
from independent labels on disjoint terminal sets, including in the case
where the reports themselves share a long path. -/
theorem random_test (L M S u v a b m z : ℝ) (lm : 0 ≤ M) (sm : 0 ≤ S)
    (x : M ≤ 5120000000000*(L*u)^2) (y : S ≤ 16000*5120000000000*v^2)
    (h : m = L*u*v) (ea : 100000*(L^2*a) ≤ M) (eb : 100000*b ≤ S) (pb : 0 ≤ b)
    (h2 : z = L^2*a*b) :
    M*S ≤ (16000*5120000000000^2)*m^2 ∧ 10000000000*z ≤ M*S := by
  have t := mul_le_mul x y sm (le_trans lm x)
  rw [h,h2]
  constructor
  · linarith only [t]
  · linarith only [mul_le_mul ea eb (mul_nonneg (by norm_num) pb) lm]

theorem star_increment (p q r s t : ℝ) (a : 0 ≤ p) (b : 0 ≤ q)
    (cap : r ≤ p+q-p*q) (x : p ≤ s) (y : q ≤ t) : r ≤ s+t := by
  linarith only [cap,x,y,mul_nonneg a b]

theorem conditional_hit (M S s f : ℝ) (h : M*S=16000*5120000000000^2*s^2)
    (lo : s ≤ 2*f) (pos : 0 ≤ s) :
    M*S ≤ 64000*5120000000000^2*f^2 := by
  linarith only [h,pow_le_pow_left₀ pos lo 2]

theorem centered {Ω : Type} (p q : ℝ) (f g : Ω → ℝ) (A : Avg Ω)
    (i : A.ev f = p) (j : A.ev g = p) (both : A.ev (fun t => f t*g t)=q)
    (cov : q ≤ p^2) : A.ev (fun t => (f t-p)*(g t-p)) ≤ 0 := by
  have h : ∀ t, (f t-p)*(g t-p) = f t*g t - p*f t - p*g t + p^2 := by intro t; ring
  simp only [h,A.add,A.sub,A.smul,A.const,i,j,both]
  linarith

theorem mass_loss (M S C r p q : ℝ) (m : C/4 ≤ M) (s : C/4 ≤ S)
    (a : M*p ≤ 16*r) (b : S*q ≤ 16*r) (x : 0 ≤ p) (y : 0 ≤ q) :
    C*(p+q) ≤ 128*r := by
  linarith only [a,b,mul_le_mul_of_nonneg_right m x,mul_le_mul_of_nonneg_right s y]

variable {ι : Type}

theorem first_chunk (w : ι → ℝ) (l : List ι) (s : ℝ) (pos : 0 < s)
    (lim : ∀ i ∈ l, w i ≤ s) (m : s ≤ weight w l) :
    ∃ a b, a ++ b = l ∧ s ≤ weight w a ∧ weight w a ≤ 2*s ∧
      weight w a + weight w b = weight w l := by
  suffices ∀ t : ℝ, 0 < t → t ≤ weight w l →
      ∃ a b, a ++ b = l ∧ t ≤ weight w a ∧ weight w a ≤ t+s ∧
      weight w a + weight w b = weight w l by
    obtain ⟨a,b,e,h,k,r⟩ := this s pos m
    exact ⟨a,b,e,h,by linarith,r⟩
  clear m
  induction l with
  | nil => simp only [weight]; intro t p q; linarith
  | cons i l ih =>
    intro t p q
    rw [weight] at q
    by_cases done : t ≤ w i
    · refine ⟨[i],l,rfl,?_,?_,?_⟩ <;> simp only [weight,add_zero] <;>
        linarith [lim i (by simp)]
    obtain ⟨a,b,e,h,k,r⟩ := ih (fun j hj => lim j (List.mem_cons_of_mem _ hj))
      (t-w i) (by linarith) (by linarith)
    refine ⟨i::a,b,by simp [e],?_,?_,?_⟩ <;> simp only [weight] <;> linarith

theorem chunks (w : ι → ℝ) (s : ℝ) (pos : 0 < s) (n : ℕ) (l : List ι)
    (lim : ∀ i ∈ l, w i ≤ s) (m : 2*n*s ≤ weight w l) :
    ∃ blocks : List (List ι), ∃ rest, blocks.length = n ∧ blocks.flatten ++ rest = l ∧
      ∀ a ∈ blocks, s ≤ weight w a := by
  induction n generalizing l with
  | zero => exact ⟨[],l,by simp⟩
  | succ n ih =>
    rw [Nat.cast_succ] at m
    obtain ⟨a,b,e,h,k,r⟩ := first_chunk w l s pos lim
      (by linarith only [m,pos,mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) pos.le])
    have li : ∀ i ∈ b, w i ≤ s := by
      intro i hi
      apply lim
      rw [← e]
      exact List.mem_append_right _ hi
    obtain ⟨u,v,q,g,t⟩ := ih b li (by linarith)
    exact ⟨a::u,v,by simp [q],by simp [List.append_assoc,g,e],by simp [h]; exact t⟩

theorem repeat_bound (n : ℕ) (q : ℕ → ℝ) (p : ℝ) (ok : p ≤ 1) (start : q 0 ≤ 1)
    (hit : ∀ k, k < n → q (k+1) ≤ (1-p)*q k) : q n ≤ (1-p)^n := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    rw [pow_succ,mul_comm]
    exact le_trans (hit n (Nat.lt_succ_self _))
      (mul_le_mul_of_nonneg_left (ih (fun i h => hit i (by omega))) (sub_nonneg.mpr ok))

theorem sparse_three (x C : ℝ) (p : 0 ≤ x) (small : x ≤ 1/4) (pc : 0 ≤ C)
    (shape : C^2*(1+8*x^2)=9*x^2) : 2*x ≤ C := by
  have z := pow_le_pow_left₀ p small 2
  have q := mul_le_mul_of_nonneg_left z (sq_nonneg C)
  apply le_of_sq_le_sq _ pc
  linarith only [shape,q,sq_nonneg C]

end Coins

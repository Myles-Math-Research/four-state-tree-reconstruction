import Spine
import Rates
noncomputable section
namespace Coins

/-- The strength of a one-right-turn branch in the bottom block depends on
its split level j. Every such vote can be attenuated to squared strength 1/n. -/
theorem branch_strength (j n m b L R S : ℝ)
    (pn : 0 < n) (pj : 1 < j) (jn : j ≤ n) (pm : 0 ≤ m) (pb : 1 ≤ j*b)
    (allLeft : L*n=m) (spine : R*(j-1)=m) (after : S*n=j) :
    L ≤ R ∧ 1/n ≤ b*S := by
  -- The common prefix ends at j-1 and the suffix begins at j.
  have l : 0 ≤ L := nonneg_of_mul_nonneg_left (by rw [allLeft]; exact pm) pn
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < j-1 by linarith)
    linarith only [allLeft,spine,mul_le_mul_of_nonneg_left jn l,l]
  · rw [div_le_iff₀ pn,mul_assoc,after,mul_comm b]
    exact pb

/-- Combining votes. The increments for V use the prefix, and the
increments for X use the whole copied spine exactly once. -/
def prefixMom (L w : ℝ) : List ℝ → ℝ × ℝ
  | [] => (0,0)
  | r::l => (r*w+(prefixMom L w l).1,L*w+(prefixMom L w l).2)

theorem prefix_sum (L w : ℝ) (rs : List ℝ) (p : 0 ≤ w) (h : ∀ r ∈ rs, L ≤ r) :
    L*(rs.length*w) ≤ (prefixMom L w rs).1 ∧
    (prefixMom L w rs).2 = L*(rs.length*w) := by
  induction rs with
  | nil => simp [prefixMom]
  | cons r l ih =>
    have a := ih (fun u g => h u (List.mem_cons_of_mem _ g))
    have b := mul_le_mul_of_nonneg_right (h r (by simp)) p
    simp only [prefixMom,List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith

/-- A second moment bound for an arbitrary finite list. For j distinct
votes a common-prefix condition gives cross moments at most w^2.
Here w is the square of the individual attenuation. -/
theorem vote_second (n w z : ℝ) (h : n*w ≤ 1) (p : 0 ≤ n*w)
    (q : z ≤ n*w+n*(n-1)*w^2) (pn : 0 ≤ n) : z ≤ 2 := by
  linarith only [q,h,mul_nonneg pn (sq_nonneg w),mul_le_of_le_one_right p h]

theorem block_size (n m : ℕ) (start : 8 ≤ n) (half : m=n/2) :
    3*m ≥ n ∧ 2*(n-m) ≥ n ∧ 4 ≤ m ∧ m ≤ n := by omega

theorem signal (L R q : ℝ) (lo : 0 ≤ L) (l2 : 1 ≤ 3*L^2)
    (h : 1/2 ≤ q) (r : L*q ≤ R) : 1 ≤ 12*R^2 := by
  have a := mul_le_mul_of_nonneg_left h lo
  have b := pow_le_pow_left₀ (show 0 ≤ L/2 by linarith) (show L/2 ≤ R by linarith) 2
  linarith only [b,l2]

/-- A bounded posterior need only correlate with a test of bounded
second moment. This handles A, T and AT without a truncation lemma. -/
theorem test_vote {Ω : Type} (A : Avg Ω) (x t : Ω → ℝ)
    (bx : ∀ i, |x i| ≤ 1) (second : A.ev (fun i => t i^2) ≤ 2)
    (corr : 1 ≤ 12*A.ev (fun i => x i*t i)^2) : 1/24 ≤ A.ev (fun i => |x i|) := by
  have v := cauchy A x t
  have p := A.pos (f:=fun i => x i^2) (fun i => sq_nonneg _)
  have r : A.ev (fun i => x i^2) ≤ A.ev (fun i => |x i|) := by
    apply A.mono
    intro i
    have a := mul_le_of_le_one_right (abs_nonneg (x i)) (bx i)
    rwa [← sq,sq_abs] at a
  linarith only [corr,r,v,mul_le_mul_of_nonneg_left second p]

theorem probability (x y z : ℝ) (a : |x| ≤ 1) (b : |y| ≤ 1) (c : |z| ≤ 1)
    (u v w : ℝ) (p : 1/24 ≤ u) (q : 1/24 ≤ v) (r : 1/24 ≤ w) :
    0 ≤ (1+(x/u+y/v+z/w)/72)/4 := by
  have e : ∀ f g : ℝ, |f| ≤ 1 → 1/24 ≤ g → -24 ≤ f/g := by
    intro f g hf hg
    rw [le_div_iff₀ (by linarith)]
    linarith only [abs_le.mp hf,hg]
  linarith only [e _ _ a p,e _ _ b q,e _ _ c r]

def out (x y z i j : ℝ) := (1+(i*x+j*y+i*j*z)/72)/4

theorem normalized (x y z : ℝ) :
    out x y z 1 1 + out x y z 1 (-1) + out x y z (-1) 1 + out x y z (-1) (-1) = 1 := by
  unfold out
  ring

theorem potts (i j s t : ℝ) : out s t (s*t) i j =
    (1-1/72)/4 + 1/72 * ((1+i*s)/2 * ((1+j*t)/2)) := by
  unfold out
  ring

theorem weaken_terminal (t x E : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) (en : x^2 ≤ E)
    (a : 0 ≤ t) (b : t ≤ 1) : x^2 ≤ 1-t^4+t^4*E := by
  have u := pow_le_pow_left₀ lo hi 2
  have v := pow_le_pow_left₀ a b 4
  rw [one_pow] at u v
  linarith only [mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr u),
    mul_le_mul_of_nonneg_left en (pow_nonneg a 4)]

theorem spine_factor (a b i j k : ℝ) :
    (a*i)*(b*j)*(a*b*k)=a^2*b^2*i*j*k := by ring

end Coins

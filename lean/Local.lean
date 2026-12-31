import Problem
noncomputable section
namespace Coins

/-! Local inequalities for the product posterior. No division by a likelihood. -/

def size (x a b : ℝ) := x^2+a^2+b^2

theorem cs3 (x a b y c d : ℝ) :
    (x*y+a*c+b*d)^2 ≤ size x a b * size y c d := by
  unfold size
  linarith only [sq_nonneg (x*c-y*a),sq_nonneg (x*d-y*b),sq_nonneg (a*d-b*c)]

theorem e2 (x a b y c d z : ℝ) (hz : |z| ≤ 1)
    (post : (1+(x*y+a*c+b*d))*z = x+y+a*d+b*c) :
    (z-x-y)^2 ≤ 4*(size x a b * size y c d) := by
  have h₁ := cs3 x a b y c d
  have h₂ : (a*d+b*c)^2 ≤ size x a b * size y c d := by
    unfold size
    linarith only [sq_nonneg (a*c-b*d),sq_nonneg (x*y),sq_nonneg (x*c),
      sq_nonneg (x*d),sq_nonneg (a*y),sq_nonneg (b*y)]
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz 2)
    (sq_nonneg (x*y+a*c+b*d))
  rw [sq_abs] at h₃
  rw [show z-x-y = a*d+b*c - (x*y+a*c+b*d)*z by linarith only [post]]
  linarith only [sq_nonneg (a*d+b*c + (x*y+a*c+b*d)*z),h₁,h₂,h₃]

theorem cross (A B x y : ℝ) (a : x^2 ≤ A) (b : y^2 ≤ B) :
    (x*y)^2 ≤ A*B := by
  rw [mul_pow]
  exact mul_le_mul a b (sq_nonneg _) (le_trans (sq_nonneg x) a)

theorem residual (M x y e : ℝ) (a : (x*y)^2 ≤ M) (b : e^2 ≤ 4*M) :
    |x*y*e| ≤ 3*M := by
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (x*y+e),sq_nonneg (x*y-e),a,b,sq_nonneg e]

theorem two_residuals (M x d e : ℝ) (a : |x| ≤ 2) (b : d^2 ≤ 4*M) (c : e^2 ≤ 4*M) :
    |x*d*e| ≤ 8*M := by
  have t : |d*e| ≤ 4*M := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (d+e),sq_nonneg (d-e),b,c]
  rw [mul_assoc,abs_mul]
  exact le_trans (mul_le_mul a t (abs_nonneg _) (by norm_num)) (by linarith)

theorem fourth_remainder (M x y e : ℝ) (a : (x*y)^2 ≤ M) (b : e^2 ≤ 4*M)
    (c : |e| ≤ 3) (d : |x+y| ≤ 2) :
    (x+y+e)^4 ≤ x^4+y^4+4*x^3*(y+e)+4*y^3*(x+e)+1000*M := by
  have f := (abs_le.mp (residual M x y e a b))
  have g : |(x+y)*(x*y*e)| ≤ 2*(3*M) := by
    rw [abs_mul]
    exact mul_le_mul d (residual M x y e a b) (abs_nonneg _) (by norm_num)
  have i : (x+y)^2 ≤ 4 := by
    have t := pow_le_pow_left₀ (abs_nonneg _) d 2
    rw [sq_abs] at t
    linarith only [t]
  have j : e^2 ≤ 9 := by
    have t := pow_le_pow_left₀ (abs_nonneg _) c 2
    rw [sq_abs] at t
    linarith only [t]
  linarith only [a,b,sq_nonneg e, (abs_le.mp g).2,
    mul_le_mul_of_nonneg_right i (sq_nonneg e),mul_le_mul_of_nonneg_right j (sq_nonneg e),
    sq_nonneg ((x+y)*e-e^2)]

theorem third_identity (x y z a b c u v w : ℝ) :
    (x+a+u)*(y+b+v)*(z+c+w) -
      (x*y*z+a*b*c+y*z*(a+u)+x*z*(b+v)+x*y*(c+w)+b*c*(x+u)+a*c*(y+v)+a*b*(z+w)) =
      y*c*u + z*b*u + x*c*v + z*a*v + x*b*w + y*a*w +
      (x+a)*v*w + (y+b)*u*w + (z+c)*u*v + u*v*w := by ring

theorem third_remainder (M x y z a b c u v w : ℝ)
    (a₁ : (y*c)^2 ≤ M) (a₂ : (z*b)^2 ≤ M) (a₃ : (x*c)^2 ≤ M)
    (a₄ : (z*a)^2 ≤ M) (a₅ : (x*b)^2 ≤ M) (a₆ : (y*a)^2 ≤ M)
    (b₁ : u^2 ≤ 4*M) (b₂ : v^2 ≤ 4*M) (b₃ : w^2 ≤ 4*M)
    (c₁ : |x+a| ≤ 2) (c₂ : |y+b| ≤ 2) (c₃ : |z+c| ≤ 2) (c₄ : |u| ≤ 3) :
    |(x+a+u)*(y+b+v)*(z+c+w) -
      (x*y*z+a*b*c+y*z*(a+u)+x*z*(b+v)+x*y*(c+w)+b*c*(x+u)+a*c*(y+v)+a*b*(z+w))|
      ≤ 100*M := by
  have f : |u*v*w| ≤ 12*M := by
    rw [mul_assoc,abs_mul]
    have t : |v*w| ≤ 4*M := by
      rw [abs_le]
      constructor <;> linarith only [sq_nonneg (v+w),sq_nonneg (v-w),b₂,b₃]
    exact le_trans (mul_le_mul c₄ t (abs_nonneg _) (by norm_num)) (by linarith)
  rw [third_identity,abs_le]
  constructor <;> linarith only [abs_le.mp (residual M _ _ _ a₁ b₁),
    abs_le.mp (residual M _ _ _ a₂ b₁),abs_le.mp (residual M _ _ _ a₃ b₂),
    abs_le.mp (residual M _ _ _ a₄ b₂),abs_le.mp (residual M _ _ _ a₅ b₃),
    abs_le.mp (residual M _ _ _ a₆ b₃),abs_le.mp (two_residuals M _ _ _ c₁ b₂ b₃),
    abs_le.mp (two_residuals M _ _ _ c₂ b₁ b₃),abs_le.mp (two_residuals M _ _ _ c₃ b₁ b₂),
    abs_le.mp f,b₁,sq_nonneg u]

end Coins

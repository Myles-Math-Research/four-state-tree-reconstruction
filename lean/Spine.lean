import Balance
import Binary
import Bootstrap
noncomputable section
namespace Coins

/-- A randomized binary decision obtained by sampling a sign with
conditional expectation f. A simultaneous random flip of the two
coordinate systems extracts a single character. -/
def orbitU (p q r s : ℝ) := (p+q-r-s)/4
def orbitV (p q r s : ℝ) := (p-q+r-s)/4
def orbitX (p q r s : ℝ) := (p-q-r+s)/4

theorem project (p q r s : ℝ) :
    orbitU r s p q = -orbitU p q r s ∧ orbitU q p s r = orbitU p q r s ∧
    orbitV q p s r = -orbitV p q r s ∧ orbitV r s p q = orbitV p q r s ∧
    orbitX q p s r = -orbitX p q r s ∧ orbitX r s p q = -orbitX p q r s := by
  unfold orbitU orbitV orbitX
  repeat' first | constructor | ring

/-- Conditional on a fixed path V sequence, integrate the U signs.
Transitions in a copy/redraw mixture, before conditioning on V, weighting
the current row by a U-independent side likelihood. -/
def transfer (t i k f g : ℝ) :=
  t*k*((1+i)*f+(1-i)*g)/2 + (1-t)*(f+g)/4

theorem erase_fresh (t k f g : ℝ) :
    transfer t 1 k f g-transfer t (-1) k f g=t*k*(f-g) := by
  unfold transfer; ring

/-- A step has the edge parameter, the indicator of agreement along
the V path, and the likelihood of the side reports at this vertex. -/
structure Link where
  t : ℝ
  agree : ℝ
  side : ℝ

def back : List Link → ℝ → ℝ → ℝ × ℝ
  | [], f,g => (f,g)
  | l::ls,f,g =>
    let v := back ls f g
    (l.side * transfer l.t 1 l.agree v.1 v.2,
     l.side * transfer l.t (-1) l.agree v.1 v.2)

def prob : List Link → ℝ
  | [] => 1
  | l::ls => l.t * prob ls

def copied : List Link → ℝ
  | [] => 1
  | l::ls => l.agree*l.side*copied ls

theorem spine (l : List Link) (f g : ℝ) :
    (back l f g).1-(back l f g).2 = prob l * copied l * (f-g) := by
  induction l with
  | nil => simp [back,prob,copied]
  | cons a l h =>
    simp only [back,prob,copied]
    rw [← mul_sub,erase_fresh,h]
    ring

theorem path_test (L α : ℝ) (u v : ℝ) :
    ((L*u*(α-(-α)))-(L*v*(α-(-α))))/4 = L*α*((u-v)/2) := by ring

theorem amplify (x y s t : ℝ) (a : s ≤ 4*5120000000000*x^2)
    (b : t ≤ 4*5120000000000*y^2) (hx : 0 ≤ s) :
    s*t ≤ (4*5120000000000)^2*(x*y)^2 := by
  have u : 0 ≤ 4*5120000000000*y^2 := mul_nonneg (by norm_num) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left b hx,mul_le_mul_of_nonneg_right a u]

def H : ℝ := 4*5120000000000

/-- A single coordinate is obtained from a retained quarter. -/
theorem part {Ω : Type} {A : Avg Ω} {X : Ω → Vec} {m r : ℝ}
    (keep : m ≤ 4*r)
    (h : Raw (r/100000) (1/10000000000) (moments A X) (extra A X)) :
    m ≤ H*A.ev (fun t => |(X t).i|)^2 := by
  unfold H
  linarith only [keep,recover A X r h]

theorem star {s p k v : ℝ} (hs : s ≤ 1) (h : Binary (s/H) (s/H) p k)
    (intp : p^3 ≤ v^2*k) : s ≤ 16000*H*v^2 := by
  have e : s/H ≤ 1/2 := by unfold H; linarith only [hs]
  have t := binary_rate h e intp
  unfold H at t ⊢
  linarith only [t]

/-- Terminal vote strength u, side-star strength v. L is the path's
copy probability and B denotes the best correlation in a legal design. -/
def CutClaim : Prop := ∀ (t z : Plan) (L S u v B : ℝ), Plan.Spine t z (L^2) S →
    t.mass/4 ≤ L^2*z.mass → (t.mass-t.best)/2 ≤ S →
    0 ≤ t.mass → 0 ≤ S → z.mass ≤ H*u^2 → S ≤ 16000*H*v^2 →
    |L*u*v| ≤ B → t.mass*(t.mass-t.best) ≤ 128000*H^2*B^2

theorem paired : CutClaim := by
  intro t z L S u v B _ big side pos sn eu ev corr
  have h : t.mass ≤ 4*H*(L*u)^2 := by
    linarith only [big,mul_le_mul_of_nonneg_left eu (sq_nonneg L)]
  have a := mul_le_mul_of_nonneg_left side pos
  have b := mul_le_mul_of_nonneg_right h sn
  have c := mul_le_mul_of_nonneg_left ev
    (mul_nonneg (show 0 ≤ 4*H by unfold H; norm_num) (sq_nonneg (L*u)))
  have d := pow_le_pow_left₀ (abs_nonneg _) corr 2
  rw [sq_abs] at d
  linarith only [a,b,c,mul_le_mul_of_nonneg_left d (sq_nonneg H)]

theorem diffuse {C r B : ℝ} (pos : 0 ≤ C) (nb : 0 ≤ B)
    (ray : 2*r ≤ C) (cut : C*(C-r) ≤ 128000*H^2*B^2) : C ≤ 512*H*B := by
  apply le_of_sq_le_sq _ (mul_nonneg (by unfold H; norm_num) nb)
  linarith only [cut,mul_le_mul_of_nonneg_left ray pos,sq_nonneg (H*B)]

/-- Two leaves, common trunk L, individual channels a,b.
This also certifies the weak-star obstruction to a square-root guarantee. -/
theorem pair_two (L a b x y : ℝ) :
    (pass L (tensor (pass a (askU x)) (pass b (askV y)))).w = L*a*b*x*y := by
  simp only [pass,tensor,askU,askV]
  ring

theorem two_bound (L a b C : ℝ) (l : 0 ≤ L) (h : L ≤ 1) (_c : 0 ≤ C)
    (sum : C ≤ L^2*(a^2+b^2)) (ra : L^2*a^2 ≤ C/2) (rb : L^2*b^2 ≤ C/2) :
    C ≤ 2*|L*a*b| := by
  have t : L^2*a^2 = C/2 := by linarith
  have u : L^2*b^2 = C/2 := by linarith
  apply le_of_sq_le_sq _ (by linarith [abs_nonneg (L*a*b)])
  rw [mul_pow,sq_abs]
  have f := congrArg (fun z : ℝ => z*(L^2*b^2)) t
  have g := congrArg (fun z : ℝ => C/2*z) u
  have k := mul_le_mul_of_nonneg_right (show L^2 ≤ 1 by nlinarith) (sq_nonneg (L*a*b))
  linarith only [f,g,k]

theorem ray_side (L S v B : ℝ) (corr : |L*v| ≤ B)
    (star_bound : S ≤ 16000*H*v^2) : L^2*S ≤ 16000*H*B^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) corr 2
  rw [sq_abs] at h
  linarith only [mul_le_mul_of_nonneg_left star_bound (sq_nonneg L),
    mul_le_mul_of_nonneg_left h (show 0 ≤ 16000*H by unfold H; norm_num)]

end Coins

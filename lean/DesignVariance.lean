import Conclusions
noncomputable section
namespace Coins.DesignVariance

/-! All averages in this file are over the question labels. The coordinates
of a score are lower proxies for the *conditional* second moments. -/

def diff (x : Vec) := (x.i-x.j)/2
def damping (x : Vec) := 1-x.i-x.j-x.k

def join (δ : ℝ) (x y : Vec) : Vec :=
  ⟨max 0 (x.i+y.i-2*x.i*y.i+x.j*y.k+x.k*y.j-δ),
   max 0 (x.j+y.j-2*x.j*y.j+x.i*y.k+x.k*y.i-δ),
   max 0 (x.k+y.k-2*x.k*y.k+x.i*y.j+x.j*y.i-δ)⟩

theorem floor_contraction (x y : ℝ) :
    (max 0 x - max 0 y)^2 ≤ (x-y)^2 := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [max_eq_right hx,max_eq_right hy]
  · rw [max_eq_right hx,max_eq_left hy]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx hy]
  · rw [max_eq_left hx,max_eq_right hy]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hy hx]
  · rw [max_eq_left hx,max_eq_left hy,sub_self]
    simpa using sq_nonneg (x-y)

theorem diff_join (δ : ℝ) (x y : Vec) :
    diff (join δ x y)^2 ≤ (diff x*damping y + damping x*diff y)^2 := by
  unfold diff join damping
  dsimp only
  linarith only [floor_contraction (x.i+y.i-2*x.i*y.i+x.j*y.k+x.k*y.j-δ)
    (x.j+y.j-2*x.j*y.j+x.i*y.k+x.k*y.i-δ)]

theorem exchange_join (δ : ℝ) (x y : Vec) :
    join δ x.exchange y.exchange = (join δ x y).exchange := by
  simp only [join,Vec.exchange,Vec.mk.injEq,true_and]
  rw [add_right_comm (x.k+y.k-2*x.k*y.k) (x.j*y.i) (x.i*y.j)]

theorem exchange_diff (x : Vec) : diff x.exchange = -diff x := by
  unfold diff Vec.exchange
  ring

theorem exchange_damping (x : Vec) : damping x.exchange = damping x := by
  unfold damping Vec.exchange
  ring

structure Design where
  space : Type
  avg : Avg space
  score : space → Vec
  charge : space → ℝ
  swap : ∀ f : Vec → ℝ → ℝ,
    avg.ev (fun i => f (score i).exchange (charge i)) =
    avg.ev (fun i => f (score i) (charge i))

def fair : Avg Bool where
  ev := fun f => (f true + f false)/2
  add := by intro f g; ring
  smul := by intro k f; ring
  const := by intro c; ring
  mono := by intro f g h; linarith only [h true,h false]

namespace Design
variable (X Y : Design)

def d (i : X.space) := diff (X.score i)
def h (i : X.space) := damping (X.score i)
def V := X.avg.ev (fun i => X.d i ^ 2)
def R := X.avg.ev (fun i => X.charge i ^ 2)

def tip (a : ℝ) : Design where
  space := Bool
  avg := fair
  score := fun b => if b then ⟨a/2,0,0⟩ else ⟨0,a/2,0⟩
  charge := fun _ => 0
  swap := by intro f; simp [fair,Vec.exchange,add_comm]

/-- s is the edge's squared copy probability. -/
def edge (s : ℝ) : Design where
  space := X.space
  avg := X.avg
  score := fun i => (X.score i).attenuate s
  charge := fun i => s*X.charge i
  swap := by
    intro f
    exact X.swap (fun x z => f (x.attenuate s) (s*z))

def pair (g : Vec → Vec → Vec) (k : ℝ)
    (hg : ∀ x y : Vec, g x.exchange y.exchange = (g x y).exchange) : Design where
  space := X.space × Y.space
  avg := X.avg.prod Y.avg
  score := fun t => g (X.score t.1) (Y.score t.2)
  charge := fun t => X.charge t.1 + Y.charge t.2 + k*(X.d t.1 * Y.d t.2)
  swap := by
    intro f
    let F := fun x u y v => f (g x y) (u+v+k*(diff x*diff y))
    have z : X.avg.ev (fun i => Y.avg.ev (fun j =>
        F (X.score i).exchange (X.charge i) (Y.score j).exchange (Y.charge j))) =
        X.avg.ev (fun i => Y.avg.ev (fun j =>
        F (X.score i) (X.charge i) (Y.score j) (Y.charge j))) := by
      simp only [Y.swap]
      exact X.swap (fun x u => Y.avg.ev (fun j => F x u (Y.score j) (Y.charge j)))
    simpa only [F,hg,exchange_diff,neg_mul_neg,Avg.prod,d] using z

def fork (δ : ℝ) := X.pair Y (join δ) 2 (exchange_join δ)

/-- Side branches use independent labels. Their proxy vectors are summed
without a Bayesian merge or a new charge. -/
def sides := X.pair Y (fun x y => ⟨x.i+y.i,x.j+y.j,x.k+y.k⟩) 0 (by intros; rfl)

theorem odd_zero (f : Vec → ℝ → ℝ)
    (hf : ∀ x u, f x.exchange u = -f x u) :
    X.avg.ev (fun i => f (X.score i) (X.charge i)) = 0 := by
  have a := X.swap f
  have b := X.avg.smul (-1) (fun i => f (X.score i) (X.charge i))
  simp only [hf] at a
  simp only [neg_one_mul] at b
  linarith only [a,b]

theorem d_zero : X.avg.ev X.d = 0 :=
  X.odd_zero (fun x _ => diff x) (fun x _ => exchange_diff x)

theorem hd_zero : X.avg.ev (fun i => X.d i * X.h i) = 0 :=
  X.odd_zero (fun x _ => diff x * damping x)
    (by intro x u; rw [exchange_diff,exchange_damping,neg_mul])

theorem charge_d_zero : X.avg.ev (fun i => X.charge i * X.d i) = 0 :=
  X.odd_zero (fun x u => u * diff x)
    (by intro x u; rw [exchange_diff,mul_neg])

theorem product (f : X.space → ℝ) (g : Y.space → ℝ) :
    (X.avg.prod Y.avg).ev (fun t => f t.1*g t.2) = X.avg.ev f * Y.avg.ev g := by
  simp only [Avg.prod,Y.avg.smul]
  simp_rw [mul_comm (f _)]
  rw [X.avg.smul,mul_comm]

theorem V_fork (δ : ℝ) (p : ∀ i, X.h i ^ 2 ≤ 1) (q : ∀ j, Y.h j ^ 2 ≤ 1) :
    (X.fork Y δ).V ≤ X.V + Y.V := by
  let A := X.avg.prod Y.avg
  have e : ∀ t : X.space × Y.space, (X.fork Y δ).d t ^ 2 ≤
      X.d t.1 ^ 2 + Y.d t.2 ^ 2 + 2 * ((X.d t.1*X.h t.1)*(Y.d t.2*Y.h t.2)) := by
    rintro ⟨i,j⟩
    apply le_trans (diff_join δ (X.score i) (Y.score j))
    change (X.d i*Y.h j + X.h i*Y.d j)^2 ≤
      X.d i ^ 2 + Y.d j ^ 2 + 2 * ((X.d i*X.h i)*(Y.d j*Y.h j))
    linarith only [mul_le_mul_of_nonneg_left (q j) (sq_nonneg (X.d i)),
      mul_le_mul_of_nonneg_left (p i) (sq_nonneg (Y.d j))]
  have z := A.mono e
  rw [A.add,A.add,A.smul,X.product Y (fun i => X.d i*X.h i) (fun j => Y.d j*Y.h j),
    X.hd_zero,zero_mul,mul_zero,add_zero] at z
  simpa only [A,Avg.prod,X.avg.const,Y.avg.const,V,fork,pair] using z

theorem V_sides : (X.sides Y).V = X.V + Y.V := by
  have e : ∀ t : X.space × Y.space, (X.sides Y).d t ^ 2 =
      X.d t.1 ^ 2 + Y.d t.2 ^ 2 + 2 * (X.d t.1*Y.d t.2) := by
    intro t
    simp only [sides,pair,d,diff]
    ring
  have z := congrArg (X.avg.prod Y.avg).ev (funext e)
  rw [(X.avg.prod Y.avg).add,(X.avg.prod Y.avg).add,(X.avg.prod Y.avg).smul,
    X.product Y X.d Y.d,X.d_zero,zero_mul,mul_zero,add_zero] at z
  simpa only [Avg.prod,X.avg.const,Y.avg.const,V,sides,pair] using z

theorem charge_pair (g : Vec → Vec → Vec) (k : ℝ)
    (hg : ∀ x y : Vec, g x.exchange y.exchange = (g x y).exchange) (u : X.avg.ev X.charge = 0)
    (v : Y.avg.ev Y.charge = 0) :
    (X.pair Y g k hg).avg.ev (X.pair Y g k hg).charge = 0 ∧
    (X.pair Y g k hg).R = X.R + Y.R + k^2*(X.V*Y.V) := by
  let A := X.avg.prod Y.avg
  have e : ∀ t : X.space × Y.space, (X.pair Y g k hg).charge t ^ 2 =
      X.charge t.1 ^ 2 + Y.charge t.2 ^ 2 + k^2 * (X.d t.1 ^ 2 * Y.d t.2 ^ 2) +
      2 * (X.charge t.1 * Y.charge t.2) +
      (2*k) * ((X.charge t.1*X.d t.1) * Y.d t.2) +
      (2*k) * (X.d t.1 * (Y.charge t.2*Y.d t.2)) := by
    intro t
    simp only [pair]
    ring
  constructor
  · change A.ev (fun t => X.charge t.1 + Y.charge t.2 + k*(X.d t.1 * Y.d t.2)) = 0
    rw [A.add,A.add,A.smul,X.product Y X.d Y.d,X.d_zero]
    simp only [A,Avg.prod,X.avg.const,Y.avg.const,u,v,zero_mul,mul_zero,add_zero]
  · have z := congrArg A.ev (funext e)
    rw [A.add,A.add,A.add,A.add,A.add,A.smul,A.smul,A.smul,A.smul,
      X.product Y (fun i => X.d i^2) (fun j => Y.d j^2),
      X.product Y X.charge Y.charge,X.product Y (fun i => X.charge i*X.d i) Y.d,
      X.product Y X.d (fun j => Y.charge j*Y.d j),X.d_zero,Y.d_zero,u,v] at z
    simpa only [A,Avg.prod,X.avg.const,Y.avg.const,R,V,pair,zero_mul,mul_zero,add_zero] using z

/-- a is the scaled mass, w the largest scaled leaf contribution, and
E an upper bound on the local path energy. -/
structure Bound (a w E : ℝ) : Prop where
  energy : 0 ≤ E
  lo : 0 ≤ w
  hi : w ≤ a
  centered : X.avg.ev X.charge = 0
  imbalance : X.V ≤ w*a/16
  compensation : X.R ≤ w*a*E/64

theorem bound_tip (a E : ℝ) (ha : 0 ≤ a) (he : 0 ≤ E) :
    (tip a).Bound a a E := by
  refine ⟨he,ha,le_rfl,?_,?_,?_⟩
  · simp [tip,fair]
  · simp only [V,d,tip,diff,fair,if_true,if_false,Bool.false_eq_true]
    linarith
  · simp only [R,tip,fair]
    linarith only [mul_nonneg (mul_nonneg ha ha) he]

theorem bound_edge {a w E : ℝ} (s : ℝ) (hs : 0 ≤ s) (b : X.Bound a w E) :
    (X.edge s).Bound (s*a) (s*w) E := by
  refine ⟨b.energy,mul_nonneg hs b.lo,mul_le_mul_of_nonneg_left b.hi hs,?_,?_,?_⟩
  · simp only [edge,X.avg.smul,b.centered,mul_zero]
  · have e : ∀ i : X.space, (X.edge s).d i ^ 2 = s^2*X.d i ^ 2 := by
      intro i
      simp only [edge,d,diff,Vec.attenuate]
      ring
    change X.avg.ev (fun i => (X.edge s).d i ^ 2) ≤ _
    simp only [e,X.avg.smul]
    have t := b.imbalance
    unfold V at t
    linarith only [mul_le_mul_of_nonneg_left t (sq_nonneg s)]
  · simp only [R,edge,mul_pow,X.avg.smul]
    have t := b.compensation
    unfold R at t
    linarith only [mul_le_mul_of_nonneg_left t (sq_nonneg s)]

theorem bound_fork {a b u v E : ℝ} (δ : ℝ)
    (l : X.Bound a u (E-(a+b)^2+a^2)) (r : Y.Bound b v (E-(a+b)^2+b^2))
    (p : ∀ i, X.h i ^ 2 ≤ 1) (q : ∀ j, Y.h j ^ 2 ≤ 1) :
    (X.fork Y δ).Bound (a+b) (max u v) E := by
  have pa := l.lo.trans l.hi
  have pb := r.lo.trans r.hi
  have hu := le_max_left u v
  have hv := le_max_right u v
  have pw := l.lo.trans hu
  obtain ⟨m,n⟩ := X.charge_pair Y _ 2 (exchange_join δ) l.centered r.centered
  refine ⟨by linarith only [l.energy,mul_nonneg pa pb,sq_nonneg b],pw,max_le (by linarith [l.hi]) (by linarith [r.hi]),m,?_,?_⟩
  · linarith only [X.V_fork Y δ p q,l.imbalance,r.imbalance,
      mul_le_mul_of_nonneg_right hu pa,mul_le_mul_of_nonneg_right hv pb]
  · have hn : 0 ≤ Y.V := Y.avg.pos fun i => sq_nonneg _
    have lm : X.V ≤ max u v*a/16 := by
      linarith only [l.imbalance,mul_le_mul_of_nonneg_right hu pa]
    have rm : Y.V ≤ b^2/16 := by
      linarith only [r.imbalance,mul_le_mul_of_nonneg_right r.hi pb]
    have t := mul_le_mul lm rm hn (div_nonneg (mul_nonneg pw pa) (by norm_num))
    have il : X.R ≤ max u v*a*(E-(a+b)^2+a^2)/64 := by
      linarith only [l.compensation,mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hu pa) l.energy]
    have ir : Y.R ≤ max u v*b*(E-(a+b)^2+b^2)/64 := by
      linarith only [r.compensation,mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hv pb) r.energy]
    unfold fork
    rw [n]
    have pos := mul_nonneg (mul_nonneg pw pa) pb
    linarith only [t,il,ir,mul_nonneg pos pa,mul_nonneg pos pb]

theorem bound_sides {a b u v E : ℝ}
    (l : X.Bound a u E) (r : Y.Bound b v E) (he : 0 ≤ E) :
    (X.sides Y).Bound (a+b) (max u v) E := by
  have pa := l.lo.trans l.hi
  have pb := r.lo.trans r.hi
  have hu := mul_le_mul_of_nonneg_right (le_max_left u v) pa
  have hv := mul_le_mul_of_nonneg_right (le_max_right u v) pb
  obtain ⟨m,n⟩ := X.charge_pair Y (fun x y => ⟨x.i+y.i,x.j+y.j,x.k+y.k⟩) 0
    (by intros; rfl) l.centered r.centered
  refine ⟨he,l.lo.trans (le_max_left _ _),max_le (by linarith [l.hi]) (by linarith [r.hi]),m,?_,?_⟩
  · linarith only [X.V_sides Y,l.imbalance,r.imbalance,hu,hv]
  · unfold sides
    rw [n]
    linarith only [l.compensation,r.compensation,mul_le_mul_of_nonneg_right hu he,
      mul_le_mul_of_nonneg_right hv he]

/-- The semantic premise at each fork is that the two damping factors have
absolute value at most one. The three-coordinate moment estimates give this
from nonnegative proxies of total mass at most one. -/
inductive Tree : Design → ℝ → ℝ → ℝ → Prop
  | tip (a E : ℝ) (ha : 0 ≤ a) (he : a^2 ≤ E) : Tree (Design.tip a) a a E
  | edge {x : Design} {a w E : ℝ} (s : ℝ) (hs : 0 ≤ s)
      (child : Tree x a w E) : Tree (x.edge s) (s*a) (s*w) E
  | fork {x y : Design} {a b u v E : ℝ} (δ : ℝ)
      (left : Tree x a u (E-(a+b)^2+a^2)) (right : Tree y b v (E-(a+b)^2+b^2))
      (p : ∀ i, x.h i ^ 2 ≤ 1) (q : ∀ j, y.h j ^ 2 ≤ 1) :
      Tree (x.fork y δ) (a+b) (max u v) E
  | sides {x y : Design} {a b u v E : ℝ}
      (left : Tree x a u E) (right : Tree y b v E) :
      Tree (x.sides y) (a+b) (max u v) E

theorem variance {a w E : ℝ} (tree : X.Tree a w E) : X.Bound a w E := by
  induction tree with
  | tip a E p q => exact bound_tip a E p ((sq_nonneg _).trans q)
  | edge s hs _ child => exact bound_edge _ _ hs child
  | fork δ _ _ p q l r => exact bound_fork _ _ δ l r p q
  | sides _ _ l r => exact bound_sides _ _ l r l.energy

theorem error_second (t : ℝ) (ht : t^2 = 1) :
    X.avg.ev (fun i => (X.charge i - t*X.d i)^2) = X.R + X.V := by
  have e : ∀ i, (X.charge i - t*X.d i)^2 =
      X.charge i^2 + X.d i^2 - (2*t)*(X.charge i*X.d i) := by
    intro i
    linarith only [congrArg (fun z : ℝ => z*X.d i ^ 2) ht]
  simp only [e,X.avg.add,X.avg.sub,X.avg.smul,X.charge_d_zero,mul_zero,sub_zero,R,V]

/-- A supporting line for the cubic avoids all divisions by local masses. -/
theorem tangent_vote {a p k β : ℝ} (pa : 0 ≤ a) (pp : 0 ≤ p)
    (interp : p^3 ≤ β^2*k) (fourth : k ≤ 100000*a^2) :
    p/48-a/864 ≤ 100000*β^2 := by
  rcases pa.eq_or_lt with h|h
  · have e : p^3 ≤ 0 := by
      linarith only [interp,mul_le_mul_of_nonneg_left fourth (sq_nonneg β),
        congrArg (fun z : ℝ => 100000*β^2*z^2) h]
    have j : p ≤ 0 := by
      by_contra! b
      exact (not_lt_of_ge e) (pow_pos b 3)
    linarith only [j,pa,sq_nonneg β]
  apply le_of_mul_le_mul_right _ (pow_pos h 2)
  have g : 0 ≤ p+a/6 := by linarith
  linarith only [interp,mul_le_mul_of_nonneg_left fourth (sq_nonneg β),
    mul_nonneg (sq_nonneg (p-a/12)) g]

/-- t is +1 for U and -1 for V. b is a squared correlation, or the
sum of squared correlations from side experiments. -/
def Output (a E t : ℝ) (b : X.space → ℝ) : Prop :=
  ∀ i, a/8-12000000*a*E + t*X.d i ≤ X.charge i + 48*(100000*b i+a/864)

theorem output {a E t u : ℝ} (p k β : X.space → ℝ)
    (pa : 0 ≤ a) (pp : ∀ i, 0 ≤ p i)
    (interp : ∀ i, (p i)^3 ≤ (β i)^2*k i)
    (fourth : ∀ i, k i ≤ 100000*a^2)
    (credit : ∀ i, a/8+1200000*a*(Q a u-10*E) + t*X.d i ≤ p i + X.charge i) :
    X.Output a E t (fun i => β i^2) := by
  intro i
  linarith only [credit i,tangent_vote pa (pp i) (interp i) (fourth i),
    mul_nonneg pa (q_pos a u)]

theorem output_sides {a b E t : ℝ} {f : X.space → ℝ} {g : Y.space → ℝ}
    (l : X.Output a E t f) (r : Y.Output b E t g) :
    (X.sides Y).Output (a+b) E t (fun i => f i.1 + g i.2) := by
  rintro ⟨i,j⟩
  have l' := l i
  have r' := r j
  simp only [sides,pair,d,diff] at l' r' ⊢
  linarith only [l',r']

def failure (a b : ℝ) : ℝ := if H*b < 100000*a then 1 else 0

theorem failure_pos (a b : ℝ) : 0 ≤ failure a b := by
  unfold failure
  split <;> norm_num

theorem tail {a w E t : ℝ} {b : X.space → ℝ} (ba : X.Bound a w E)
    (pa : 0 < a) (small : E ≤ 1/10000000000) (ht : t^2 = 1)
    (o : X.Output a E t b) :
    a * X.avg.ev (fun i => failure a (b i)) ≤ 40*w := by
  have cut : ∀ i, a^2*failure a (b i) ≤ 625*(X.charge i - t*X.d i)^2 := by
    intro i
    unfold failure
    split
    next h =>
      unfold H at h
      have z : a/25 ≤ X.charge i - t*X.d i := by
        linarith only [o i,h,mul_le_mul_of_nonneg_left small pa.le,pa]
      linarith only [pow_le_pow_left₀ (show 0 ≤ a/25 by linarith) z 2]
    next =>
      rw [mul_zero]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
  have j := X.avg.mono cut
  rw [X.avg.smul,X.avg.smul,X.error_second t ht] at j
  apply le_of_mul_le_mul_left _ pa
  have z := mul_nonneg ba.lo pa.le
  linarith only [j,ba.imbalance,ba.compensation,mul_le_mul_of_nonneg_left small z,z]

end Design

/-- c denotes the positive constant satisfying 16000 H² c² = 1.
The decoder's advantage B is half its correlation. -/
theorem hits_threshold {C m s L u v B c : ℝ} (hc : 16000*H^2*c^2 = 1)
    (pos : 0 < C) (pm : C/16 ≤ m) (ps : C/16 ≤ s)
    (left : m ≤ H*(L*u)^2) (right : s ≤ 16000*H*v^2)
    (test : |L*u*v| ≤ 2*B) :
    c*C/32 ≤ B := by
  have p : 0 ≤ C/16 := by linarith
  have t := mul_le_mul pm ps p (p.trans pm)
  have z := mul_le_mul left right (p.trans ps) ((p.trans pm).trans left)
  have e := pow_le_pow_left₀ (abs_nonneg _) test 2
  rw [sq_abs] at e
  have r : C^2 ≤ 1024*16000*H^2*B^2 := by
    linarith only [t,z,mul_le_mul_of_nonneg_left e (sq_nonneg H)]
  apply le_of_sq_le_sq _ (show 0 ≤ B by linarith [abs_nonneg (L*u*v)])
  linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg c),
    congrArg (fun x : ℝ => x*B^2) hc]

def miss (c C B : ℝ) : ℝ := if B < c*C/32 then 1 else 0

/-- Given the retained positions, the two blocks use independent labels.
a and b are scaled masses, including the side-branch discounts in b.
L² discounts the subtree at the stopping vertex. The binary aggregation
premise is the star estimate at the chosen total squared strength s/H. -/
theorem conditional_tail (X Y : Design)
    {C r m s L a b w z c : ℝ} (hc : 16000*H^2*c^2 = 1)
    (pos : 0 < C) (pm : C/16 ≤ m) (ps : C/16 ≤ s)
    (ma : m = 100000*L^2*a) (sb : s = 100000*b)
    (wm : 100000*L^2*w ≤ r) (zs : 100000*z ≤ r)
    (hx : X.Bound a w (1/10000000000)) (hy : Y.Bound b z (1/10000000000))
    (u : X.space → ℝ) (d v : Y.space → ℝ) (B : X.space × Y.space → ℝ)
    (ox : X.Output a (1/10000000000) 1 (fun i => u i^2))
    (oy : Y.Output b (1/10000000000) (-1) d)
    (star : ∀ j, s ≤ H*d j → s ≤ 16000*H*v j^2)
    (test : ∀ i j, |L*u i*v j| ≤ 2*B (i,j)) :
    C*(X.avg.prod Y.avg).ev (fun t => miss c C (B t)) ≤ 1280*r := by
  have pa : 0 < a := by
    by_contra! h
    linarith only [ma,pm,pos,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg L) h]
  have pb : 0 < b := by linarith only [sb,ps,pos]
  let f := fun i => Design.failure a (u i^2)
  let g := fun j => Design.failure b (d j)
  have ex : a*X.avg.ev f ≤ 40*w := X.tail hx pa le_rfl (by norm_num : (1:ℝ)^2=1) ox
  have ey : b*Y.avg.ev g ≤ 40*z := Y.tail hy pb le_rfl (by norm_num : (-1:ℝ)^2=1) oy
  have fx := X.avg.pos (f:=f) (fun _ => Design.failure_pos _ _)
  have gy := Y.avg.pos (f:=g) (fun _ => Design.failure_pos _ _)
  have xm : m*X.avg.ev f ≤ 40*r := by
    rw [ma]
    linarith only [mul_le_mul_of_nonneg_left ex (sq_nonneg L),wm]
  have ys : s*Y.avg.ev g ≤ 40*r := by
    rw [sb]
    linarith only [ey,zs]
  have bound : C*(X.avg.ev f + Y.avg.ev g) ≤ 1280*r := by
    linarith only [xm,ys,mul_le_mul_of_nonneg_right pm fx,mul_le_mul_of_nonneg_right ps gy]
  have cut : ∀ t : X.space × Y.space, miss c C (B t) ≤ f t.1 + g t.2 := by
    rintro ⟨i,j⟩
    change miss c C (B (i,j)) ≤ Design.failure a (u i^2) + Design.failure b (d j)
    unfold miss
    split
    next bad =>
      unfold Design.failure
      split
      · split <;> norm_num
      next lx =>
        split
        · norm_num
        next ry =>
          have h : m ≤ H*(L*u i)^2 := by
            linarith only [ma,mul_le_mul_of_nonneg_left (le_of_not_gt lx) (sq_nonneg L)]
          have k : s ≤ H*d j := by linarith only [sb,le_of_not_gt ry]
          exact False.elim ((not_lt_of_ge
            (hits_threshold hc pos pm ps h (star j k) (test i j))) bad)
    next => exact add_nonneg (Design.failure_pos _ _) (Design.failure_pos _ _)
  have h := (X.avg.prod Y.avg).mono cut
  rw [(X.avg.prod Y.avg).add] at h
  have j : (X.avg.prod Y.avg).ev (fun t => miss c C (B t)) ≤ X.avg.ev f + Y.avg.ev g := by
    simpa only [Avg.prod,X.avg.const,Y.avg.const] using h
  exact (mul_le_mul_of_nonneg_left j pos.le).trans bound

/-- p and q are indicators of retaining less than a quarter of a block.
The conditional failure f is averaged over the uniform half-subset. -/
theorem balanced_tail {Ω : Type} (A : Avg Ω) (p q f : Ω → ℝ)
    {C r M S : ℝ} (pos : 0 < C) (hr : 0 ≤ r)
    (left : C/4 ≤ M) (right : C/4 ≤ S)
    (x : M*A.ev p ≤ 16*r) (y : S*A.ev q ≤ 16*r)
    (ep : ∀ i, p i=0 ∨ p i=1) (eq : ∀ i, q i=0 ∨ q i=1)
    (one : ∀ i, f i ≤ 1)
    (conditional : ∀ i, p i = 0 → q i = 0 → C*f i ≤ 1280*r) :
    A.ev f ≤ 1408*r/C := by
  have hp : ∀ i, 0 ≤ p i := by
    intro i
    rcases ep i with h|h <;> simp [h]
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    rcases eq i with h|h <;> simp [h]
  have h := mass_loss M S C r (A.ev p) (A.ev q) left right x y (A.pos hp) (A.pos hq)
  have b : ∀ i, C*f i ≤ 1280*r + C*(p i + q i) := by
    intro i
    have t := mul_le_mul_of_nonneg_left (one i) pos.le
    rcases ep i with v|v
    · rcases eq i with w|w
      · linarith only [conditional i v w,congrArg (fun z : ℝ => C*z) v,
          congrArg (fun z : ℝ => C*z) w]
      · rw [w,v]; linarith only [t,hr]
    · rw [v]; linarith only [t,hr,mul_nonneg pos.le (hq i)]
  have a := A.mono b
  rw [A.smul,A.add,A.const,A.smul,A.add] at a
  exact (le_div_iff₀ pos).mpr (by linarith only [a,h])

end Coins.DesignVariance

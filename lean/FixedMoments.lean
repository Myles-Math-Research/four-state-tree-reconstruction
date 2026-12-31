import Conclusions

noncomputable section
namespace Coins.Fixed

/-! Fixed question labels preserve sign changes but need not preserve exchange.
A vector here lists three second moments or three lower bounds, in U,V,UV order.
The input for each coordinate is the sign-orbit drift and its fourth-moment
tail bound. Neither equality between coordinates nor a complete-data bound is
used. The mass a is already diluted, and the terminal noise has square a/2. -/

def mid (x : Vec) := (x.i+x.j)/2
def diff (x : Vec) := (x.i-x.j)/2
def damping (x : Vec) := 1-x.i-x.j-x.k
def pay (x : Vec) := min (mid x) ((mid x+x.k)/2)

def lead (i j k r s t : ℝ) := i+r-2*i*r+j*t+k*s
def raw (δ : ℝ) (x y : Vec) : Vec :=
  ⟨lead x.i x.j x.k y.i y.j y.k-δ,
   lead x.j x.i x.k y.j y.i y.k-δ,
   lead x.k x.i x.j y.k y.i y.j-δ⟩

def join (δ : ℝ) (x y : Vec) : Vec :=
  ⟨max 0 (raw δ x y).i, max 0 (raw δ x y).j, max 0 (raw δ x y).k⟩

def loss (a b u v : ℝ) := 1200000*a*b*(u+v)
def reserve (a E u : ℝ) := a/8 + 1200000*a*(Q a u-10*E)

def Band (l x c : ℝ) : Prop := 0 ≤ l ∧ l ≤ x ∧ x ≤ c
def Box (p x : Vec) (c : ℝ) : Prop :=
  Band p.i x.i c ∧ Band p.j x.j c ∧ Band p.k x.k c

theorem lead_mono {i j k r s t I J K R S T : ℝ}
    (a : i ≤ I) (b : j ≤ J) (c : k ≤ K) (d : r ≤ R) (e : s ≤ S) (f : t ≤ T)
    (hi : I ≤ 1/2) (hr : r ≤ 1/2)
    (hj : 0 ≤ J) (hk : 0 ≤ K) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    lead i j k r s t ≤ lead I J K R S T := by
  unfold lead
  linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr hr),
    mul_nonneg (sub_nonneg.mpr d) (sub_nonneg.mpr hi),mul_le_mul b f ht hj,
    mul_le_mul c e hs hk]

/-- A single coordinate, with j and k the other coordinates in either order. -/
def Interval (a b i j k h r s t g z : ℝ) : Prop :=
  0 ≤ z ∧ drift i j k h r s t g ≤ z ∧
  z ≤ drift i j k h r s t g + 172800000*a*b*(a+b)

theorem scalar {a b E u v w : ℝ} {i j k h r s t g z l m n o p q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ea : a ≤ 1/2) (eb : b ≤ 1/2) (en : E ≤ 1/10000000000)
    (hw : (a+b)*w=a*u+b*v+a*b)
    (hh : |h| ≤ 3*a) (hu' : |h| ≤ 100000*a*u) (hv' : |g| ≤ 100000*b*v)
    (x : Band l i (capMax a (E-(a+b)^2+a^2) u))
    (y : Band m j (capMax a (E-(a+b)^2+a^2) u))
    (z' : Band n k (capMax a (E-(a+b)^2+a^2) u))
    (d : Band o r (capMax b (E-(a+b)^2+b^2) v))
    (e : Band p s (capMax b (E-(a+b)^2+b^2) v))
    (f : Band q t (capMax b (E-(a+b)^2+b^2) v))
    (data : Interval a b i j k h r s t g z) :
    Band (max 0 (lead l m n o p q-loss a b u v)) z (capMax (a+b) E w) := by
  have ab := mul_nonneg ha hb
  have ca := capMax_small u ha (show E-(a+b)^2+a^2 ≤ 1/10000000000 by
    linarith only [ab,en,sq_nonneg b])
  have cb := capMax_small v hb (show E-(a+b)^2+b^2 ≤ 1/10000000000 by
    linarith only [ab,en,sq_nonneg a])
  have ji := y.1.trans y.2.1
  have ki := z'.1.trans z'.2.1
  have si := e.1.trans e.2.1
  have ti := f.1.trans f.2.1
  have ia := ca.trans ea
  have rb := d.2.2.trans (cb.trans eb)
  have A := lead_mono x.2.1 y.2.1 z'.2.1 d.2.1 e.2.1 f.2.1
    (x.2.2.trans ia) (d.2.1.trans rb) ji ki e.1 f.1
  have B := lead_mono x.2.2 y.2.2 z'.2.2 d.2.2 e.2.2 f.2.2
    ia rb (ji.trans y.2.2) (ki.trans z'.2.2) si ti
  have aa : j+k ≤ 3*a := by linarith only [ha,y.2.2,z'.2.2,ca]
  have bb : s+t ≤ 3*b := by linarith only [hb,e.2.2,f.2.2,cb]
  have err := error a b (j+k) (s+t) h g ha hb (add_nonneg ji ki) (add_nonneg si ti) aa bb hh
  have rev := error_rev a b (j+k) (s+t) h g ha hb (add_nonneg ji ki) (add_nonneg si ti) aa bb hh
  have L : 12*(b*|h|+a*|g|) ≤ loss a b u v := by
    unfold loss
    linarith only [mul_le_mul_of_nonneg_left hu' hb,mul_le_mul_of_nonneg_left hv' ha]
  obtain ⟨nz,lo,hi⟩ := data
  refine ⟨le_max_left _ _,max_le nz ?_,?_⟩
  · unfold drift at lo
    unfold lead at A ⊢
    linarith only [A,lo,err,L]
  · have c := capMax_fork (E:=E) ha hb hu hv hw
    unfold drift at hi
    unfold lead at B
    unfold loss at L
    linarith only [B,hi,rev,L,c]

theorem fork_box {a b E u v w h g : ℝ} {x y z p q : Vec}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (en : E ≤ 1/10000000000) (mass : (a+b)^2 ≤ E) (hw : (a+b)*w=a*u+b*v+a*b)
    (hh : |h| ≤ 3*a) (hu' : |h| ≤ 100000*a*u) (hv' : |g| ≤ 100000*b*v)
    (l : Box p x (capMax a (E-(a+b)^2+a^2) u))
    (r : Box q y (capMax b (E-(a+b)^2+b^2) v))
    (i : Interval a b x.i x.j x.k h y.i y.j y.k g z.i)
    (j : Interval a b x.j x.i x.k h y.j y.i y.k g z.j)
    (k : Interval a b x.k x.i x.j h y.k y.i y.j g z.k) :
    Box (join (loss a b u v) p q) z (capMax (a+b) E w) ∧ capMax (a+b) E w ≤ a+b := by
  have sm := tiny mass (by linarith only [en])
  have ea : a ≤ 1/2 := by linarith
  have eb : b ≤ 1/2 := by linarith
  exact ⟨⟨scalar ha hb hu hv ea eb en hw hh hu' hv' l.1 l.2.1 l.2.2 r.1 r.2.1 r.2.2 i,
    scalar ha hb hu hv ea eb en hw hh hu' hv' l.2.1 l.1 l.2.2 r.2.1 r.1 r.2.2 j,
    scalar ha hb hu hv ea eb en hw hh hu' hv' l.2.2 l.1 l.2.1 r.2.2 r.1 r.2.1 k⟩,
    capMax_small w (add_nonneg ha hb) en⟩

theorem fourth_all {Ω : Type} (A : Avg Ω) (X : Ω → Vec) {a : ℝ}
    (i : A.ev (fun t => (X t).i^4) ≤ 100000*a^2)
    (j : A.ev (fun t => (X t).j^4) ≤ 100000*a^2)
    (k : A.ev (fun t => (X t).k^4) ≤ 100000*a^2) :
    A.ev (fun t => (X t).energy^2) ≤ 900000*a^2 := by
  have f := A.mono (fun t => energy_four (X t))
  rw [A.smul,A.add,A.add] at f
  linarith only [i,j,k,f]

theorem higher_fork {a b u v w h g t i j k : ℝ}
    (hw : (a+b)*w=a*u+b*v+a*b) (l : |h| ≤ 100000*a*u) (r : |g| ≤ 100000*b*v)
    (mix : |t| ≤ |h|+|g|+100000*a*b)
    (li : i ≤ 100000*a^2) (ri : j ≤ 100000*b^2)
    (four : k ≤ i+j+200000*a*b) :
    |t| ≤ 100000*(a+b)*w ∧ k ≤ 100000*(a+b)^2 := by
  constructor <;> linarith only [hw,l,r,mix,li,ri,four]

theorem damping_bounds {p x : Vec} {a c : ℝ} (h : Box p x c) (b : c ≤ a) (s : 3*a ≤ 1) :
    0 ≤ damping p ∧ damping p ≤ 1 := by
  obtain ⟨⟨il,im,iu⟩,⟨jl,jm,ju⟩,⟨kl,km,ku⟩⟩ := h
  unfold damping
  constructor <;> linarith

theorem imbalance (δ : ℝ) (x y : Vec) :
    diff (raw δ x y) = diff x*damping y+diff y*damping x := by
  unfold diff raw lead damping
  ring

theorem shrink_diff (δ : ℝ) (x y : Vec) :
    |diff (join δ x y)| ≤ |diff x*damping y+diff y*damping x| := by
  rw [← imbalance]
  suffices h : ∀ a b : ℝ, |(max 0 a-max 0 b)/2| ≤ |(a-b)/2| from h _ _
  intro a b
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · rw [max_eq_right ha,max_eq_right hb]
  · rw [max_eq_right ha,max_eq_left hb]
    rw [abs_le]
    constructor <;> linarith only [ha,hb,le_abs_self ((a-b)/2)]
  · rw [max_eq_left ha,max_eq_right hb]
    rw [abs_le]
    constructor <;> linarith only [ha,hb,neg_le_abs ((a-b)/2)]
  · rw [max_eq_left ha,max_eq_left hb,sub_self,zero_div,abs_zero]
    exact abs_nonneg _

theorem raw_pay (δ : ℝ) (x y : Vec) :
    mid (raw δ x y) = mid x+mid y+mid x*y.k+x.k*mid y-2*mid x*mid y-2*diff x*diff y-δ ∧
    (raw δ x y).k = x.k+y.k+2*mid x*mid y-2*x.k*y.k-2*diff x*diff y-δ := by
  unfold mid raw lead diff
  constructor <;> ring

theorem changes (δ : ℝ) (x y : Vec)
    (i : 0 ≤ mid x) (j : mid x ≤ 1/2) (k : 0 ≤ x.k) (l : x.k ≤ 1/2)
    (m : 0 ≤ mid y) (n : mid y ≤ 1/2) (o : 0 ≤ y.k) (p : y.k ≤ 1/2) :
    pay x+pay y-δ-2*diff x*diff y ≤ pay (join δ x y) := by
  have h (v : Vec) : pay v ≤ mid v ∧ 2*pay v ≤ mid v+v.k := by
    unfold pay
    exact ⟨min_le_left _ _,by linarith only [min_le_right (mid v) ((mid v+v.k)/2)]⟩
  obtain ⟨a,b⟩ := h x
  obtain ⟨c,d⟩ := h y
  obtain ⟨f,g⟩ := raw_pay δ x y
  have u : mid (raw δ x y) ≤ mid (join δ x y) := by
    unfold mid join
    linarith only [le_max_right 0 (raw δ x y).i,le_max_right 0 (raw δ x y).j]
  have v : (raw δ x y).k ≤ (join δ x y).k := le_max_right _ _
  refine le_min ?_ ?_
  · linarith only [u,f,(slack _ _ _ _ a b m n).1,(slack _ _ _ _ c d i j).1]
  · linarith only [u,v,f,g,(slack _ _ _ _ a b o p).2,(slack _ _ _ _ c d k l).2]

theorem fork_credit {a b E u v w P R : ℝ} {p q : Vec}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : (a+b)*w=a*u+b*v+a*b)
    (i : 0 ≤ mid p) (j : mid p ≤ 1/2) (k : 0 ≤ p.k) (l : p.k ≤ 1/2)
    (m : 0 ≤ mid q) (n : mid q ≤ 1/2) (o : 0 ≤ q.k) (s : q.k ≤ 1/2)
    (left : reserve a (E-(a+b)^2+a^2) u ≤ pay p+P)
    (right : reserve b (E-(a+b)^2+b^2) v ≤ pay q+R) :
    reserve (a+b) E w ≤ pay (join (loss a b u v) p q)+(P+R+2*diff p*diff q) := by
  have f := changes (loss a b u v) p q i j k l m n o s
  have g := credit a b E u v w ha hb hu hv hw
  unfold budget at g
  unfold reserve at left right ⊢
  unfold loss at f ⊢
  linarith only [f,g,left,right]

theorem reserve_lower {a E : ℝ} (u : ℝ) (ha : 0 ≤ a) (he : E ≤ 1/10000000000) :
    a*(1/8-12/10000) ≤ reserve a E u := by
  unfold reserve
  linarith only [mul_le_mul_of_nonneg_left he ha,mul_nonneg ha (q_pos a u)]

def tip (first : Bool) (a : ℝ) : Vec :=
  if first then ⟨a/2,0,0⟩ else ⟨0,a/2,0⟩

theorem leaf (first : Bool) {a E : ℝ} (ha : 0 ≤ a) (en : a^2 ≤ E) :
    Box (tip first a) (tip first a) (capMax a E 0) ∧
    reserve a E 0 ≤ pay (tip first a)+0 ∧ (diff (tip first a))^2=a^2/16 := by
  have ca : a/2 ≤ capMax a E 0 := by
    unfold capMax Q
    linarith only [mul_le_mul_of_nonneg_left en ha,mul_nonneg ha (sq_nonneg a)]
  have cr : reserve a E 0 ≤ a/8 := by
    unfold reserve Q
    linarith only [mul_le_mul_of_nonneg_left en ha,mul_nonneg ha (sq_nonneg a)]
  cases first <;> simp only [Box,Band,tip,mid,pay,diff,if_false,if_true,Bool.false_eq_true,
    le_refl,true_and,le_min_iff,add_zero,zero_add] <;>
    repeat' first | constructor | linarith only [ha,ca,cr]

theorem along {a E u t P : ℝ} {p x : Vec}
    (ha : 0 ≤ a) (lo : 0 ≤ t) (hi : t ≤ 1)
    (h : Box p x (capMax a E u)) (r : reserve a E u ≤ pay p+P) :
    Box (p.attenuate (t^2)) (x.attenuate (t^2)) (capMax (t^2*a) E (t*u)) ∧
    reserve (t^2*a) E (t*u) ≤ pay (p.attenuate (t^2))+t^2*P ∧
    diff (p.attenuate (t^2))=t^2*diff p := by
  have tn := sq_nonneg t
  have g := mul_le_mul_of_nonneg_left (q_channel a u t lo hi) (mul_nonneg tn ha)
  have ca : t^2*capMax a E u ≤ capMax (t^2*a) E (t*u) := by
    unfold capMax
    linarith only [g]
  have cr : reserve (t^2*a) E (t*u) ≤ t^2*reserve a E u := by
    unfold reserve
    linarith only [g]
  have f {i j : ℝ} (ij : Band i j (capMax a E u)) :
      Band (t^2*i) (t^2*j) (capMax (t^2*a) E (t*u)) :=
    ⟨mul_nonneg tn ij.1,mul_le_mul_of_nonneg_left ij.2.1 tn,
      (mul_le_mul_of_nonneg_left ij.2.2 tn).trans ca⟩
  refine ⟨⟨f h.1,f h.2.1,f h.2.2⟩,?_,?_⟩
  · have b : reserve a E u-P ≤ pay p := by linarith
    obtain ⟨i,j⟩ := le_min_iff.mp b
    rw [← sub_le_iff_le_add]
    refine le_min ?_ ?_
    · unfold mid Vec.attenuate
      unfold mid at i
      linarith only [cr,mul_le_mul_of_nonneg_left i tn]
    · unfold mid Vec.attenuate
      unfold mid at j
      linarith only [cr,mul_le_mul_of_nonneg_left j tn]
  · unfold Vec.attenuate diff
    ring

end Coins.Fixed

import Conclusions
noncomputable section
namespace Coins

/-! A finite obstruction. Label the first two reports U, the last two V.
Conditionally on the edge indicators, the four relevant correlations count
pairs of paths on which every edge copied. No shape assumption is needed. -/

def fourDensity (a b c d : ℝ) : ℝ := (1+a)*(1+b)*(1+c)*(1+d)

/-- Extract the terms odd in both groups by the two global sign flips.
The arguments include the signs of the word being scored. -/
theorem four_filter (a b c d : ℝ) :
    (fourDensity a b c d - fourDensity (-a) (-b) c d -
      fourDensity a b (-c) (-d) + fourDensity (-a) (-b) (-c) (-d))/4 =
    a*c+a*d+b*c+b*d := by
  unfold fourDensity
  ring

/-- A report word is (i, i*x, j, j*y), where x,y are the two relative signs. -/
theorem four_relative (p q r s i j x y : ℝ) (hi : |i| = 1) (hj : |j| = 1) :
    |i*j*p+i*(j*y)*q+(i*x)*j*r+(i*x)*(j*y)*s| = |p+y*q+x*r+x*y*s| := by
  rw [show i*j*p+i*(j*y)*q+(i*x)*j*r+(i*x)*(j*y)*s = i*j*(p+y*q+x*r+x*y*s) by ring,
    abs_mul,abs_mul,hi,hj,one_mul,one_mul]

def fourWalsh (p q r s : ℝ) : ℝ :=
  (|p+q+r+s| + |p+q-r-s| + |p-q+r-s| + |p-q-r+s|)/4

theorem four_walsh_bound (p q r s M : ℝ)
    (hp : 0 ≤ p ∧ p ≤ M) (hq : 0 ≤ q ∧ q ≤ M)
    (hr : 0 ≤ r ∧ r ≤ M) (hs : 0 ≤ s ∧ s ≤ M)
    (a : p+q+r-s ≤ 2*M) (b : q+p+s-r ≤ 2*M)
    (c : r+s+p-q ≤ 2*M) (d : s+r+q-p ≤ 2*M) :
    fourWalsh p q r s ≤ M := by
  unfold fourWalsh
  rw [abs_of_nonneg (show 0 ≤ p+q+r+s by linarith)]
  rcases abs_choice (p+q-r-s) with h|h <;>
    rcases abs_choice (p-q+r-s) with k|k <;>
    rcases abs_choice (p-q-r+s) with l|l <;> linarith

variable {Ω : Type} (A : Avg Ω)

def pathMass (a b : Ω → ℝ) : ℝ := A.ev (fun i => a i * b i)
def pathBound (M : ℝ) (a : Ω → ℝ) : Prop :=
  (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ A.ev a ≤ M

theorem path_intersection {M : ℝ} {a b : Ω → ℝ}
    (ha : pathBound A M a) (hb : pathBound A M b) :
    0 ≤ pathMass A a b ∧ pathMass A a b ≤ M := by
  exact ⟨A.pos (fun i => mul_nonneg (ha.1 i).1 (hb.1 i).1),
    (A.mono (f:=fun i => a i*b i) (g:=a)
      (fun i => mul_le_of_le_one_right (ha.1 i).1 (hb.1 i).2)).trans ha.2⟩

theorem path_corner {M : ℝ} {a b c d : Ω → ℝ}
    (ha : pathBound A M a) (hb : pathBound A M b)
    (hc : pathBound A M c) (hd : pathBound A M d) :
    pathMass A a c + pathMass A a d + pathMass A b c - pathMass A b d ≤ 2*M := by
  have point : ∀ i, a i*c i+a i*d i+b i*c i-b i*d i ≤ a i+c i := by
    intro i
    obtain ⟨xa,ya⟩ := ha.1 i
    obtain ⟨xb,yb⟩ := hb.1 i
    obtain ⟨xc,yc⟩ := hc.1 i
    obtain ⟨xd,yd⟩ := hd.1 i
    linarith only [
      mul_nonneg (mul_nonneg xa (sub_nonneg.mpr yc)) (sub_nonneg.mpr yd),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ya) xc) xd,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr yb) xc) (sub_nonneg.mpr yd),
      mul_nonneg (mul_nonneg xb xd) (sub_nonneg.mpr yc)]
  have t := A.mono point
  simp only [A.sub,A.add] at t
  unfold pathMass
  linarith only [t,ha.2,hc.2]

/-- Twice the advantage of any balanced four-terminal split is at most
the best single direct correlation M. The four functions are the path
copy indicators on the same probability space. -/
theorem four_terminal {M : ℝ} {a b c d : Ω → ℝ}
    (ha : pathBound A M a) (hb : pathBound A M b)
    (hc : pathBound A M c) (hd : pathBound A M d) :
    fourWalsh (pathMass A a c) (pathMass A a d) (pathMass A b c) (pathMass A b d) ≤ M :=
  four_walsh_bound _ _ _ _ M (path_intersection A ha hc) (path_intersection A ha hd)
    (path_intersection A hb hc) (path_intersection A hb hd)
    (path_corner A ha hb hc hd) (path_corner A ha hb hd hc)
    (path_corner A hb ha hc hd) (path_corner A hb ha hd hc)

/-! Random balanced labels. After the all-left label has been revealed,
k of the remaining n labels match it. -/

def matching : ℕ → ℕ → ℕ → ℝ
  | _,_,0 => 1
  | k,n,r+1 => (k:ℝ)/n * matching (k-1) (n-1) r

theorem matching_bound (k n r : ℕ) (half : 2*k ≤ n) :
    2^r * matching k n r ≤ 1 := by
  induction r generalizing k n with
  | zero => simp [matching]
  | succ r ih =>
    by_cases h : k = 0
    · simp [matching,h]
    have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have lo : 0 ≤ (k:ℝ)/n := div_nonneg (Nat.cast_nonneg _) np.le
    have hi : (k:ℝ)/n ≤ 1/2 := by
      rw [div_le_iff₀ np]
      have h' : 2*(k:ℝ) ≤ n := by exact_mod_cast half
      linarith only [h']
    have t := ih (k-1) (n-1) (by omega)
    rw [matching,pow_succ]
    linarith only [hi,mul_le_mul_of_nonneg_left t lo]

/-- A packet is a quartet of distinct one-turn reports.
Its predicate says that all four match their all-left report. -/
def everyPacket : List (Ω → Bool) → Ω → ℝ
  | [],_ => 1
  | g::l,t => if g t then everyPacket l t else 0

def packetCount : List (Ω → Bool) → Ω → ℕ
  | [],_ => 0
  | g::l,t => if g t then packetCount l t + 1 else packetCount l t

/-- Union bound over the sublists of packets. The weight w records
the events already required, multiplied by 16 per required packet. -/
theorem packet_union (l : List (Ω → Bool)) (m : ℕ) (w : Ω → ℝ) (wp : ∀ t, 0 ≤ w t)
    (bound : ∀ s, s.Sublist l → 16^s.length * A.ev (fun t => w t * everyPacket s t) ≤ 1) :
    16^m * A.ev (fun t => if m ≤ packetCount l t then w t else 0) ≤ 2^l.length := by
  induction l generalizing m w with
  | nil =>
    cases m with
    | zero => simpa [packetCount,everyPacket] using bound [] (List.nil_sublist [])
    | succ m => simp [packetCount,A.const]
  | cons g l ih =>
    cases m with
    | zero =>
      have a : A.ev w ≤ 1 := by simpa [everyPacket] using bound [] (List.nil_sublist _)
      simpa only [pow_zero,one_mul,Nat.zero_le,ite_true] using
        a.trans (one_le_pow₀ (n:=(g::l).length) (by norm_num : (1:ℝ) ≤ 2))
    | succ m =>
      have drop := ih (m+1) w wp (fun s h => bound s (h.cons g))
      let v : Ω → ℝ := fun t => if g t then 16*w t else 0
      have vp : ∀ t, 0 ≤ v t := by
        intro t
        cases e : g t <;> simp [v,e,wp t]
      have grow : ∀ s, s.Sublist l → 16^s.length * A.ev (fun t => v t * everyPacket s t) ≤ 1 := by
        intro s h
        have e : ∀ t, v t * everyPacket s t = 16*(w t * everyPacket (g::s) t) := by
          intro t
          cases u : g t <;> simp [v,u,everyPacket,mul_assoc]
        simp only [e,A.smul]
        have b := bound (g::s) (h.cons_cons g)
        rwa [List.length_cons,pow_succ,mul_assoc] at b
      have keep := ih m v vp grow
      have event : ∀ t,
          16*(if m+1 ≤ packetCount (g::l) t then w t else 0) ≤
          16*(if m+1 ≤ packetCount l t then w t else 0) +
             (if m ≤ packetCount l t then v t else 0) := by
        intro t
        cases e : g t <;> simp [v,e,packetCount]
        split_ifs <;> linarith only [wp t]
      have j := A.mono event
      rw [A.smul,A.add,A.smul] at j
      rw [List.length_cons,pow_succ,pow_succ]
      rw [pow_succ] at drop
      linarith only [drop,keep,mul_le_mul_of_nonneg_left j (pow_nonneg (by norm_num : (0:ℝ) ≤ 16) m)]

/-- Sampling from the balanced population conditional on the all-left label.
The sublists select disjoint sets of four positions per packet. -/
def fairPackets (N : ℕ) (l : List (Ω → Bool)) : Prop :=
  ∀ s, s.Sublist l → A.ev (everyPacket s) = matching (N/2-1) (N-1) (4*s.length)

theorem one_cut (N m : ℕ) (l : List (Ω → Bool)) (len : l.length = 2*m)
    (law : fairPackets A N l) :
    2^(2*m) * A.ev (fun t => if m ≤ packetCount l t then (1:ℝ) else 0) ≤ 1 := by
  have b : ∀ s, s.Sublist l → 16^s.length * A.ev (fun t => 1 * everyPacket s t) ≤ 1 := by
    intro s h
    simp only [one_mul,law s h]
    have q := matching_bound (N/2-1) (N-1) (4*s.length) (by omega)
    rw [pow_mul] at q
    norm_num at q
    exact q
  have e := packet_union A l m (fun _ => 1) (fun _ => zero_le_one) b
  rw [len,show (16:ℝ)^m = 2^(2*m) * 2^(2*m) by
    rw [← pow_add,show 2*m+2*m=4*m by omega,pow_mul]; norm_num] at e
  apply le_of_mul_le_mul_left _ (pow_pos (by norm_num : (0:ℝ) < 2) (2*m))
  rw [mul_one,← mul_assoc]
  exact e

def someCut (m : ℕ) : List (List (Ω → Bool)) → Ω → ℝ
  | [],_ => 0
  | l::ls,t => if m ≤ packetCount l t then 1 else someCut m ls t

theorem cut_union (N m : ℕ) (ls : List (List (Ω → Bool)))
    (h : ∀ l ∈ ls, l.length = 2*m ∧ fairPackets A N l) :
    2^(2*m) * A.ev (someCut m ls) ≤ ls.length := by
  have nn : ∀ l t, (0:ℝ) ≤ someCut (Ω:=Ω) m l t := by
    intro l t
    induction l with
    | nil => simp [someCut]
    | cons _ _ ih => simp only [someCut]; split <;> first | exact ih | norm_num
  induction ls with
  | nil => simp [someCut,A.const]
  | cons l ls ih =>
    have z := h l (by simp)
    have a := one_cut A N m l z.1 z.2
    have b := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have d : ∀ t, someCut m (l::ls) t ≤
        (if m ≤ packetCount l t then (1:ℝ) else 0) + someCut m ls t := by
      intro t
      rw [someCut]
      split <;> linarith only [nn ls t]
    have e := A.mono d
    rw [A.add] at e
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [a,b,mul_le_mul_of_nonneg_left e (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (2*m))]

theorem random_coverage (N m : ℕ) (lo : 3 ≤ m) (ls : List (List (Ω → Bool)))
    (len : ls.length = 2^(m-3))
    (h : ∀ l ∈ ls, l.length = 2*m ∧ fairPackets A N l) :
    2^(m+3) * A.ev (someCut m ls) ≤ 1 := by
  have e := cut_union A N m ls h
  rw [len,Nat.cast_pow,Nat.cast_ofNat,show 2*m=m-3+(m+3) by omega,pow_add,mul_assoc] at e
  apply le_of_mul_le_mul_left _ (pow_pos (by norm_num : (0:ℝ) < 2) (m-3))
  rwa [mul_one]

/-- Outside the event just bounded, at least m disjoint packets per cut
contain a report of the other coordinate. One such report per packet suffices. -/
theorem retained_packets (m : ℕ) (ls : List (List (Ω → Bool))) (t : Ω)
    (len : ∀ l ∈ ls, l.length = 2*m) (ok : someCut m ls t = 0) :
    ∀ l ∈ ls, m ≤ l.length - packetCount l t := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [someCut] at ok
    split at ok
    · norm_num at ok
    intro s hs
    rcases List.mem_cons.mp hs with e|r
    · subst s
      have := len l (by simp)
      omega
    · exact ih (fun u hu => len u (List.mem_cons_of_mem _ hu)) ok s r

theorem sparse_block_size (n m : ℕ) (start : 36 ≤ n) (cut : m = n/9) :
    4 ≤ m ∧ 8*m ≤ n-m ∧ 1/12 ≤ (m:ℝ)/n ∧ (m:ℝ)/n ≤ 1 := by
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have sz : (n:ℝ) ≤ 12*m := by exact_mod_cast (show n ≤ 12*m by omega)
  have mn : (m:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  rw [le_div_iff₀ pn,div_le_iff₀ pn]
  exact ⟨by omega,by omega,by linarith only [sz],by linarith only [mn]⟩

theorem sparse_second (j w z : ℝ) (count : 0 ≤ j) (lo : 0 ≤ j*w) (hi : j*w ≤ 1)
    (bound : z ≤ j*w + j*(j-1)*w^2) : z ≤ 2*(j*w) := by
  linarith only [bound,mul_le_of_le_one_right lo hi,mul_nonneg count (sq_nonneg w)]

/-- Unlike the coarser absolute bound on the second moment, 2q retains a
factor of the relative number of selected one-turn reports. -/
theorem sparse_vote (x t : Ω → ℝ) (L q : ℝ) (lo : 0 ≤ L) (strength : 1/12 ≤ L^2)
    (fraction : 1/12 ≤ q) (bx : ∀ i, |x i| ≤ 1)
    (second : A.ev (fun i => t i^2) ≤ 2*q)
    (corr : L*q ≤ A.ev (fun i => x i*t i)) :
    1/288 ≤ A.ev (fun i => |x i|) := by
  have qp : 0 < q := by linarith only [fraction]
  have v := cauchy A x t
  have p := A.pos (f:=fun i => x i^2) (fun i => sq_nonneg _)
  have r : A.ev (fun i => x i^2) ≤ A.ev (fun i => |x i|) := by
    apply A.mono
    intro i
    have a := mul_le_of_le_one_right (abs_nonneg (x i)) (bx i)
    rwa [← sq,sq_abs] at a
  have a := pow_le_pow_left₀ (mul_nonneg lo qp.le) corr 2
  have b := mul_le_mul_of_nonneg_right strength (sq_nonneg q)
  have c := mul_le_mul_of_nonneg_right fraction qp.le
  apply le_of_mul_le_mul_left _ qp
  linarith only [a,b,c,v,mul_le_mul_of_nonneg_left second p,mul_le_mul_of_nonneg_left r qp.le]

def sparseOut (x y z i j : ℝ) : ℝ := (1+(i*x+j*y+i*j*z)/864)/4

theorem sparse_probability (x y z : ℝ) (a : |x| ≤ 1) (b : |y| ≤ 1) (c : |z| ≤ 1)
    (u v w : ℝ) (p : 1/288 ≤ u) (q : 1/288 ≤ v) (r : 1/288 ≤ w) :
    0 ≤ (1+(x/u+y/v+z/w)/864)/4 := by
  have e : ∀ f g : ℝ, |f| ≤ 1 → 1/288 ≤ g → -288 ≤ f/g := by
    intro f g hf hg
    rw [le_div_iff₀ (by linarith)]
    linarith only [abs_le.mp hf,hg]
  linarith only [e _ _ a p,e _ _ b q,e _ _ c r]

theorem sparse_normalized (x y z : ℝ) :
    sparseOut x y z 1 1 + sparseOut x y z 1 (-1) +
    sparseOut x y z (-1) 1 + sparseOut x y z (-1) (-1) = 1 := by
  unfold sparseOut
  ring

theorem sparse_potts (i j s t : ℝ) : sparseOut s t (s*t) i j =
    (1-1/864)/4 + 1/864 * ((1+i*s)/2 * ((1+j*t)/2)) := by
  unfold sparseOut
  ring

end Coins

import Scale
namespace Coins
namespace FiveShape

/-! Binary topology and the three labelled clade representatives.
The colors true and false have multiplicities two and three. -/

inductive Limb
  | leaf (u : Bool)
  | fork (x y : Limb)
  deriving DecidableEq

open Limb

def forget : ScaleTree → Limb
  | .leaf u => leaf u
  | .step _ x => forget x
  | .fork x y => fork (forget x) (forget y)

def leaves : Limb → ℕ
  | .leaf _ => 1
  | .fork x y => leaves x + leaves y

def first : Limb → ℕ
  | .leaf u => if u then 1 else 0
  | .fork x y => first x + first y

/-- Prohibits a same-color two-leaf clade. After a root contraction
the two singleton children of a ternary root need not be mixed. -/
def clean : Limb → Prop
  | .leaf _ => True
  | .fork x y => clean x ∧ clean y ∧ (leaves x + leaves y = 2 → first x + first y = 1)

theorem positive (x : Limb) : 0 < leaves x := by
  induction x with
  | leaf _ => exact Nat.zero_lt_one
  | fork _ _ a b => rw [leaves]; omega

theorem one (x : Limb) (e : leaves x = 1) :
    (x = leaf true ∧ first x = 1) ∨ (x = leaf false ∧ first x = 0) := by
  cases x with
  | leaf u => cases u <;> decide
  | fork a b =>
    rw [leaves] at e
    have := positive a
    have := positive b
    omega

abbrev mixed (x : Limb) :=
  x = fork (leaf true) (leaf false) ∨ x = fork (leaf false) (leaf true)

theorem two (x : Limb) (e : leaves x = 2) (h : clean x) :
    mixed x ∧ first x = 1 := by
  cases x with
  | leaf _ => simp [leaves] at e
  | fork a b =>
    rw [leaves] at e
    have ha := positive a
    have hb := positive b
    have k := h.2.2 e
    refine ⟨?_,k⟩
    rcases one a (by omega) with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
      rcases one b (by omega) with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
      simp [first,mixed] at k ⊢

abbrev triple (u : Bool) (x : Limb) :=
  ∃ p, mixed p ∧ (x = fork (leaf u) p ∨ x = fork p (leaf u))

theorem three (x : Limb) (e : leaves x = 3) (h : clean x) :
    (triple true x ∧ first x = 2) ∨ (triple false x ∧ first x = 1) := by
  cases x with
  | leaf _ => simp [leaves] at e
  | fork a b =>
    rw [leaves] at e
    rw [first]
    have ha := positive a
    have hb := positive b
    by_cases k : leaves a = 1
    · obtain ⟨m,r⟩ := two b (by omega) h.2.1
      rcases one a k with ⟨rfl,s⟩|⟨rfl,s⟩
      · exact Or.inl ⟨⟨b,m,Or.inl rfl⟩,by omega⟩
      · exact Or.inr ⟨⟨b,m,Or.inl rfl⟩,by omega⟩
    · obtain ⟨m,r⟩ := two a (by omega) h.1
      rcases one b (by omega) with ⟨rfl,s⟩|⟨rfl,s⟩
      · exact Or.inl ⟨⟨a,m,Or.inr rfl⟩,by omega⟩
      · exact Or.inr ⟨⟨a,m,Or.inr rfl⟩,by omega⟩

inductive Named
  | tip (i : ℕ)
  | join (x y : Named)

open Named

def color : Named → Limb
  | tip i => leaf (decide (i < 2))
  | join x y => fork (color x) (color y)

def tips : Named → List ℕ
  | tip i => [i]
  | join x y => tips x ++ tips y

def mask : Named → ℕ
  | tip i => 2^i
  | join x y => mask x + mask y

def clades : Named → List ℕ
  | tip _ => []
  | join x y => clades x ++ clades y ++ [mask x + mask y]

abbrev certificate (x y z : Limb) (a b c : Named) :=
  [color a,color b,color c].Perm [x,y,z] ∧
  (tips a ++ tips b ++ tips c).Perm [0,1,2,3,4] ∧
  (clades a ++ clades b ++ clades c = [5,10] ∨
   clades a ++ clades b ++ clades c = [5,7] ∨
   clades a ++ clades b ++ clades c = [5,13])

def covered (x y z : Limb) := ∃ a b c, certificate x y z a b c

theorem paired (y z : Limb) (a : mixed y) (b : mixed z) :
    covered (leaf false) y z := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · exact ⟨tip 4,join (tip 0) (tip 2),join (tip 1) (tip 3),by decide⟩
  · exact ⟨tip 4,join (tip 0) (tip 2),join (tip 3) (tip 1),by decide⟩
  · exact ⟨tip 4,join (tip 2) (tip 0),join (tip 1) (tip 3),by decide⟩
  · exact ⟨tip 4,join (tip 2) (tip 0),join (tip 3) (tip 1),by decide⟩

theorem third_U (z : Limb) (h : triple true z) :
    covered (leaf false) (leaf false) z := by
  obtain ⟨p,a,b⟩ := h
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · exact ⟨tip 3,tip 4,join (tip 1) (join (tip 0) (tip 2)),by decide⟩
  · exact ⟨tip 3,tip 4,join (join (tip 0) (tip 2)) (tip 1),by decide⟩
  · exact ⟨tip 3,tip 4,join (tip 1) (join (tip 2) (tip 0)),by decide⟩
  · exact ⟨tip 3,tip 4,join (join (tip 2) (tip 0)) (tip 1),by decide⟩

theorem third_V (z : Limb) (h : triple false z) :
    covered (leaf true) (leaf false) z := by
  obtain ⟨p,a,b⟩ := h
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · exact ⟨tip 1,tip 4,join (tip 3) (join (tip 0) (tip 2)),by decide⟩
  · exact ⟨tip 1,tip 4,join (join (tip 0) (tip 2)) (tip 3),by decide⟩
  · exact ⟨tip 1,tip 4,join (tip 3) (join (tip 2) (tip 0)),by decide⟩
  · exact ⟨tip 1,tip 4,join (join (tip 2) (tip 0)) (tip 3),by decide⟩

theorem swap_left {x y z : Limb} (h : covered x y z) : covered y x z := by
  obtain ⟨a,b,c,p,q⟩ := h
  exact ⟨a,b,c,p.trans (List.Perm.swap y x [z]),q⟩

theorem swap_right {x y z : Limb} (h : covered x y z) : covered x z y := by
  obtain ⟨a,b,c,p,q⟩ := h
  exact ⟨a,b,c,p.trans ((List.Perm.swap z y []).cons x),q⟩

def eligible (x y z : Limb) :=
  clean x ∧ clean y ∧ clean z ∧
  leaves x + leaves y + leaves z = 5 ∧ first x + first y + first z = 2

theorem interchange {x y z : Limb} (h : eligible x y z) : eligible y x z := by
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨b,a,c,by omega,by omega⟩

theorem sorted (x y z : Limb) (h : eligible x y z)
    (l : leaves x ≤ leaves y) (r : leaves y ≤ leaves z) : covered x y z := by
  obtain ⟨a,b,c,n,k⟩ := h
  have p := positive x
  have i : leaves x = 1 := by omega
  by_cases j : leaves y = 2
  · obtain ⟨f,t⟩ := two y j b
    obtain ⟨g,s⟩ := two z (by omega) c
    rcases one x i with ⟨_,m⟩|⟨rfl,_⟩
    · omega
    · exact paired y z f g
  · have q := one y (by omega)
    rcases three z (by omega) c with ⟨f,t⟩|⟨f,t⟩
    · rcases one x i with ⟨_,m⟩|⟨rfl,_⟩
      · omega
      rcases q with ⟨_,m⟩|⟨rfl,_⟩
      · omega
      exact third_U z f
    · rcases one x i with ⟨rfl,m⟩|⟨rfl,m⟩ <;>
        rcases q with ⟨rfl,w⟩|⟨rfl,w⟩
      · omega
      · exact third_V z f
      · exact swap_left (third_V z f)
      · omega

theorem partial_order (x y z : Limb) (h : eligible x y z)
    (l : leaves x ≤ leaves y) : covered x y z := by
  rcases le_total (leaves y) (leaves z) with e|e
  · exact sorted x y z h l e
  have k : eligible x z y := by
    obtain ⟨a,b,c,d,f⟩ := h
    exact ⟨a,c,b,by omega,by omega⟩
  rcases le_total (leaves x) (leaves z) with q|q
  · exact swap_right (sorted x z y k q e)
  · exact swap_right (swap_left (sorted z x y (interchange k) q l))

/-- Witnesses label every leaf exactly once, preserve its color, and
reorder only the three root children. All lower left-right orders are
retained. Their internal masks, in postorder, are the claimed pair. -/
theorem three_shapes (x y z : Limb) (h : eligible x y z) : covered x y z := by
  rcases le_total (leaves x) (leaves y) with p|p
  · exact partial_order x y z h p
  · exact swap_left (partial_order y x z (interchange h) p)

/-- A perfect root edge ends in one terminal or opens two subtrees. -/
def endpoint (perfect other : Limb) : Prop :=
  match perfect with
  | leaf _ => True
  | fork x y => covered x y other

theorem endpoint_case (x y : Limb) (a : clean x) (b : clean y)
    (n : leaves x + leaves y = 5) (k : first x + first y = 2) : endpoint x y := by
  cases x with
  | leaf _ => trivial
  | fork p q => exact three_shapes p q y ⟨a.1,a.2.1,b,n,k⟩

/-- Both choices are valid even when the two root strengths tie.
Suppression of unary chains is encoded by forgetting step nodes. -/
theorem binary_root (X Y : ScaleTree)
    (h : clean (forget (.fork X Y))) (n : leaves (forget (.fork X Y)) = 5)
    (k : first (forget (.fork X Y)) = 2) :
    endpoint (forget X) (forget Y) ∧ endpoint (forget Y) (forget X) := by
  simp only [forget,clean,leaves,first] at h n k
  exact ⟨endpoint_case _ _ h.1 h.2.1 n k, endpoint_case _ _ h.2.1 h.1 (by omega) (by omega)⟩

/-- The strengths of the two incoming root branches have already
absorbed their respective initial unary chains. -/
def exposed : ScaleTree → Prop
  | .step _ _ => False
  | _ => True

def dominates (X : ScaleTree) := X.success true ≤ X.success false

/-- Exactly the remaining statistical comparison. Both bracketings
are included so no identification of word spaces is presumed. -/
def shape_checks : Prop :=
  ∀ p q r : ScaleTree, p.legal → q.legal → r.legal →
    covered (forget p) (forget q) (forget r) →
    dominates (.fork (.fork p q) r) ∧ dominates (.fork r (.fork p q))

theorem opened (X Y : ScaleTree) (a : X.legal) (b : Y.legal)
    (e : exposed X) (h : endpoint (forget X) (forget Y)) (check : shape_checks) :
    dominates (.fork X Y) ∧ dominates (.fork Y X) := by
  cases X with
  | leaf u => exact ScaleTree.perfect_leaf Y u b
  | step _ _ => exact False.elim e
  | fork p q => exact check p q Y a.1 a.2 b h

/-- No parameter cases are discarded. The radial comparison from Scale
also handles the zero-zero corner. Only the three-shape comparison remains
as a hypothesis, not the reduction to those shapes. -/
theorem reduce_to_shapes (X Y : ScaleTree) (t u : ℝ)
    (a : X.legal) (b : Y.legal) (e : exposed X) (f : exposed Y)
    (lo : 0 ≤ t) (hi : t ≤ 1) (lo' : 0 ≤ u) (hi' : u ≤ 1)
    (h : clean (forget (.fork X Y))) (n : leaves (forget (.fork X Y)) = 5)
    (k : first (forget (.fork X Y)) = 2) (check : shape_checks) :
    (X.root Y t u).success true ≤ (X.root Y t u).success false := by
  have d := binary_root X Y h n k
  apply X.reduce_root Y t u lo lo' hi hi'
  intro s r ps hs pr hr perfect
  rcases perfect with rfl | rfl
  · rw [(X.contract Y r true).1,(X.contract Y r false).1]
    exact (opened X (.step r Y) a ⟨pr,hr,b⟩ e d.1 check).1
  · rw [(X.contract Y s true).2,(X.contract Y s false).2]
    exact (opened Y (.step s X) b ⟨ps,hs,a⟩ f d.2 check).2

theorem compose_edges (X Y : ScaleTree) (s t u : ℝ) (mode : Bool) :
    ((ScaleTree.step s X).root Y t u).success mode = (X.root Y (t*s) u).success mode ∧
    (Y.root (.step s X) u t).success mode = (Y.root X u (t*s)).success mode := by
  have h (p : Row) : pass t (pass s p) = pass (t*s) p := by simp [pass,mul_assoc]
  simp only [ScaleTree.bayes,ScaleTree.corr,ScaleTree.root,ScaleTree.avg,ScaleTree.obs,h]
  exact ⟨rfl,rfl⟩

theorem absorb_right (X Y : ScaleTree) (t u : ℝ)
    (a : X.legal) (b : Y.legal) (e : exposed X)
    (lo : 0 ≤ t) (hi : t ≤ 1) (lo' : 0 ≤ u) (hi' : u ≤ 1)
    (h : clean (forget (.fork X Y))) (n : leaves (forget (.fork X Y)) = 5)
    (k : first (forget (.fork X Y)) = 2) (check : shape_checks) :
    (X.root Y t u).success true ≤ (X.root Y t u).success false := by
  induction Y generalizing u with
  | leaf _ | fork _ _ _ _ =>
    exact reduce_to_shapes _ _ t u a b e trivial lo hi lo' hi' h n k check
  | step s Y ih =>
    rw [(compose_edges Y X s u t true).2,(compose_edges Y X s u t false).2]
    exact ih (u*s) b.2.2 (mul_nonneg lo' b.1)
      ((mul_le_of_le_one_right lo' b.2.1).trans hi') h n k

/-- Arbitrary chains on both root branches; no preliminary normalization
of strengths or extra nonvanishing assumption is required. -/
theorem reduction (X Y : ScaleTree) (t u : ℝ)
    (a : X.legal) (b : Y.legal)
    (lo : 0 ≤ t) (hi : t ≤ 1) (lo' : 0 ≤ u) (hi' : u ≤ 1)
    (h : clean (forget (.fork X Y))) (n : leaves (forget (.fork X Y)) = 5)
    (k : first (forget (.fork X Y)) = 2) (check : shape_checks) :
    (X.root Y t u).success true ≤ (X.root Y t u).success false := by
  induction X generalizing t with
  | leaf _ | fork _ _ _ _ =>
    exact absorb_right _ _ t u a b trivial lo hi lo' hi' h n k check
  | step s X ih =>
    rw [(compose_edges X Y s t u true).1,(compose_edges X Y s t u false).1]
    exact ih (t*s) a.2.2 (mul_nonneg lo a.1)
      ((mul_le_of_le_one_right lo a.2.1).trans hi) h n k

/-- Includes an arbitrary common stem above the first genuine split. -/
theorem all_trees (T : ScaleTree) (a : T.legal) (h : clean (forget T))
    (n : leaves (forget T) = 5) (k : first (forget T) = 2) (check : shape_checks) :
    T.success true ≤ T.success false := by
  induction T with
  | leaf _ => simp [forget,leaves] at n
  | step s X ih =>
    have d := mul_le_mul_of_nonneg_left (ih a.2.2 h n k) a.1
    linarith only [d,X.unary s a.1 true,X.unary s a.1 false]
  | fork X Y _ _ =>
    have d := reduction X Y 1 1 a.1 a.2 zero_le_one le_rfl zero_le_one le_rfl h n k check
    have p (x : Row) : pass 1 x = x := by simp [pass]
    simp only [ScaleTree.bayes,ScaleTree.corr,ScaleTree.root,ScaleTree.avg,ScaleTree.obs,p] at d ⊢
    exact d

end FiveShape
end Coins

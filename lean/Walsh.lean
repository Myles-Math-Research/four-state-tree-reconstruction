import Scale
noncomputable section
namespace Coins

/-! A subset is a Boolean mask with exactly the same shape as a response.
A true mask bit selects that report. The reference distribution on masks
is uniform, just as on response words. -/

abbrev WalshTag := Bool × Bool

def wordXor (x y : WalshTag) : WalshTag := (x.1.xor y.1, x.2.xor y.2)
def characterAt (x : WalshTag) (i j : ℝ) : ℝ :=
  (if x.1 then i else 1) * (if x.2 then j else 1)

def ScaleTree.wordSign : (T : ScaleTree) → T.words → T.words → ℝ
  | .leaf _, e, b => if (show Bool from e) then scaleSign b else 1
  | .step _ x, e, b => x.wordSign e b
  | .fork x y, e, b => x.wordSign e.1 b.1 * y.wordSign e.2 b.2

def ScaleTree.wordTag : (T : ScaleTree) → Bool → T.words → WalshTag
  | .leaf first, split, e =>
    if (show Bool from e) then (if split then (first,!first) else (true,true))
    else (false,false)
  | .step _ x, split, e => x.wordTag split e
  | .fork x y, split, e => wordXor (x.wordTag split e.1) (y.wordTag split e.2)

/-- Every edge whose descendants have a nonzero sum contributes once. -/
def ScaleTree.wordWeight : (T : ScaleTree) → Bool → T.words → ℝ
  | .leaf _, _, _ => 1
  | .step t x, split, e =>
    (if x.wordTag split e = (false,false) then 1 else t) * x.wordWeight split e
  | .fork x y, split, e => x.wordWeight split e.1 * y.wordWeight split e.2

def ScaleTree.walsh (T : ScaleTree) (f : T.words → ℝ) (e : T.words) : ℝ :=
  T.avg.ev (fun b => T.wordSign e b * f b)

theorem xor_character (x y : WalshTag) (i j : ℝ) (hi : i^2 = 1) (hj : j^2 = 1) :
    characterAt (wordXor x y) i j = characterAt x i j * characterAt y i j := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [wordXor,characterAt] <;> ring_nf <;> simp [hi,hj]

theorem ScaleTree.walsh_smul (T : ScaleTree) (k : ℝ) (f : T.words → ℝ) (e : T.words) :
    T.walsh (fun b => k*f b) e = k*T.walsh f e := by
  simp only [walsh,mul_left_comm (T.wordSign e _) k,T.avg.smul]

theorem ScaleTree.walsh_add (T : ScaleTree) (f g : T.words → ℝ) (e : T.words) :
    T.walsh (fun b => f b+g b) e = T.walsh f e + T.walsh g e := by
  simp only [walsh,mul_add,T.avg.add]

theorem ScaleTree.walsh_fork (x y : ScaleTree) (f : (x.fork y).words → ℝ)
    (e : (x.fork y).words) :
    (x.fork y).walsh f e =
      x.walsh (fun a => y.walsh (fun b => f (a,b)) e.2) e.1 := by
  change x.avg.ev (fun a => y.avg.ev
    (fun b => (x.wordSign e.1 a * y.wordSign e.2 b) * f (a,b))) = _
  simp only [mul_assoc,y.avg.smul,walsh]

/-- Conditional moment of any subset of reports, for any fixed choice
of the labels. At a shared edge the charge depends on the sum of tags. -/
theorem ScaleTree.walsh_conditional (T : ScaleTree) (split : Bool) (e : T.words)
    (i j : ℝ) (hi : i^2 = 1) (hj : j^2 = 1) :
    T.walsh (fun b => atSpin (T.obs split b) i j) e =
      characterAt (T.wordTag split e) i j * T.wordWeight split e := by
  induction T generalizing i j with
  | leaf first =>
    change Bool at e
    cases first <;> cases split <;> cases e <;>
      simp [walsh,avg,scaleBit,wordSign,wordWeight,wordTag,characterAt,obs,
        scaleSign,atSpin,askX,askU,askV] <;> ring
  | step t x ih =>
    change x.words at e
    change x.walsh (fun b => atSpin (pass t (x.obs split b)) i j) e = _
    have a (p : Row) : atSpin (pass t p) i j = t*atSpin p i j + ((1-t)/4)*
        (atSpin p 1 1 + atSpin p 1 (-1) + atSpin p (-1) 1 + atSpin p (-1) (-1)) := by
      rw [edge]; ring
    simp only [a,wordWeight,wordTag]
    rw [x.walsh_add]
    simp only [x.walsh_smul,x.walsh_add,ih e i j hi hj,
      ih e 1 1 (by norm_num) (by norm_num),ih e 1 (-1) (by norm_num) (by norm_num),
      ih e (-1) 1 (by norm_num) (by norm_num),ih e (-1) (-1) (by norm_num) (by norm_num)]
    generalize x.wordTag split e = z
    obtain ⟨u,v⟩ := z
    cases u <;> cases v <;> simp [characterAt] <;> ring
  | fork x y ix iy =>
    rw [walsh_fork]
    simp only [obs,fun p q => independent p q i j hi hj,y.walsh_smul,
      iy e.2 i j hi hj,wordTag,wordWeight,xor_character _ _ i j hi hj]
    rw [show (fun a => atSpin (x.obs split a) i j *
          (characterAt (y.wordTag split e.2) i j * y.wordWeight split e.2)) =
        (fun a => (characterAt (y.wordTag split e.2) i j * y.wordWeight split e.2) *
          atSpin (x.obs split a) i j) by funext a; exact mul_comm _ _,
      x.walsh_smul,ix e.1 i j hi hj]
    ring

/-- Walsh transform of the unnormalized contrast for the target X. -/
theorem ScaleTree.walsh_target (T : ScaleTree) (split : Bool) (e : T.words) :
    T.walsh (fun b => (T.obs split b).w) e =
      if T.wordTag split e = (true,true) then T.wordWeight split e else 0 := by
  have w (p : Row) : p.w = (1/4) * (atSpin p 1 1 + atSpin p (-1) (-1) +
      (-1)*atSpin p 1 (-1) + (-1)*atSpin p (-1) 1) := by unfold atSpin; ring
  simp only [w,T.walsh_add,T.walsh_smul,T.walsh_conditional split e 1 1 (by norm_num) (by norm_num),
    T.walsh_conditional split e (-1) (-1) (by norm_num) (by norm_num),
    T.walsh_conditional split e 1 (-1) (by norm_num) (by norm_num),
    T.walsh_conditional split e (-1) 1 (by norm_num) (by norm_num)]
  generalize T.wordTag split e = z
  obtain ⟨u,v⟩ := z
  cases u <;> cases v <;> simp [characterAt]
  ring

/-- Unnormalized sum over masks. A leaf has the two choices include/omit. -/
def ScaleTree.wordSum : (T : ScaleTree) → (T.words → ℝ) → ℝ
  | .leaf _, f => f false + f true
  | .step _ x, f => x.wordSum f
  | .fork x y, f => y.wordSum fun j => x.wordSum fun i => f (i,j)

theorem ScaleTree.wordSum_smul (T : ScaleTree) (k : ℝ) (f : T.words → ℝ) :
    T.wordSum (fun e => k * f e) = k * T.wordSum f := by
  induction T with
  | leaf first => simp [wordSum,mul_add]
  | step t x ih => exact ih f
  | fork x y ix iy =>
    change y.wordSum (fun j => x.wordSum (fun i => k * f (i,j))) = _
    simp only [ix,iy,wordSum]

theorem ScaleTree.wordSum_avg (T : ScaleTree) {Ω : Type} (A : Avg Ω)
    (f : T.words → Ω → ℝ) :
    A.ev (fun b => T.wordSum (fun e => f e b)) = T.wordSum (fun e => A.ev (f e)) := by
  induction T with
  | leaf first => simp only [wordSum,A.add]
  | step t x ih => exact ih f
  | fork x y ix iy =>
    change A.ev (fun b => y.wordSum (fun j => x.wordSum (fun i => f (i,j) b))) = _
    rw [iy (fun j b => x.wordSum (fun i => f (i,j) b))]
    exact congrArg y.wordSum (funext (fun j => ix (fun i => f (i,j))))

/-- True means selected in the mask and positive in the answer. Use the
transposed sign matrix for inversion, retaining this distinction. -/
theorem ScaleTree.walsh_inverse (T : ScaleTree) (f : T.words → ℝ) (b : T.words) :
    T.wordSum (fun e => T.wordSign e b * T.walsh f e) = f b := by
  induction T with
  | leaf first =>
    change Bool at b
    cases b <;> simp [wordSum,walsh,wordSign,avg,scaleBit,scaleSign] <;> ring
  | step t x ih => exact ih f b
  | fork x y ix iy =>
    have q (j : y.words) :
        x.wordSum (fun i => x.wordSign i b.1 * y.wordSign j b.2 *
          (x.fork y).walsh f (i,j)) =
        y.wordSign j b.2 * y.walsh (fun v => f (b.1,v)) j := by
      let g := fun u => y.walsh (fun v => f (u,v)) j
      calc
        _ = y.wordSign j b.2 * x.wordSum (fun i => x.wordSign i b.1 * x.walsh g i) := by
          rw [← x.wordSum_smul]
          apply congrArg x.wordSum
          funext i
          erw [x.walsh_fork y f (i,j)]
          change x.wordSign i b.1 * y.wordSign j b.2 * x.walsh g i = _
          ring
        _ = _ := by rw [ix]
    exact (congrArg y.wordSum (funext q)).trans (iy (fun v => f (b.1,v)) b.2)

def ScaleTree.targetMask (T : ScaleTree) (split : Bool) (e : T.words) : ℝ :=
  if T.wordTag split e = (true,true) then T.wordWeight split e else 0

theorem ScaleTree.target_inversion (T : ScaleTree) (split : Bool) (b : T.words) :
    (T.obs split b).w = T.wordSum (fun e => T.wordSign e b * T.targetMask split e) := by
  have h := T.walsh_inverse (fun z => (T.obs split z).w) b
  simp only [T.walsh_target] at h
  exact h.symm

/-- Exact correlation of an arbitrary decoder with the root product. The
decoder may be a real conditional mean under its private randomization. -/
theorem ScaleTree.decoder_expansion (T : ScaleTree) (split : Bool) (f : T.words → ℝ) :
    T.avg.ev (fun b => f b * (T.obs split b).w) =
    T.wordSum (fun e => T.walsh f e * T.targetMask split e) := by
  have h (b : T.words) :
      f b * (T.obs split b).w = T.wordSum (fun e =>
        T.targetMask split e * (T.wordSign e b * f b)) := by
    rw [T.target_inversion split b,← T.wordSum_smul]
    apply congrArg T.wordSum
    funext e
    ring
  rw [funext h,T.wordSum_avg T.avg (fun e b => T.targetMask split e * (T.wordSign e b * f b))]
  apply congrArg T.wordSum
  funext e
  rw [T.avg.smul,mul_comm]
  rfl

theorem ScaleTree.decoder_upper (T : ScaleTree) (split : Bool) (f : T.words → ℝ)
    (bounded : ∀ b, |f b| ≤ 1) :
    T.wordSum (fun e => T.walsh f e * T.targetMask split e) ≤ T.corr split := by
  rw [← T.decoder_expansion]
  apply T.avg.mono
  intro b
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (bounded b)

theorem ScaleTree.decoder_attains (T : ScaleTree) (split : Bool) :
    ∃ f : T.words → ℝ, (∀ b, |f b| = 1) ∧
      T.wordSum (fun e => T.walsh f e * T.targetMask split e) = T.corr split := by
  let f := fun b => if 0 ≤ (T.obs split b).w then (1:ℝ) else -1
  refine ⟨f,?_,?_⟩
  · intro b; unfold f; split <;> norm_num
  rw [← T.decoder_expansion]
  apply congrArg T.avg.ev
  funext b
  unfold f
  split
  · rename_i h
    rw [one_mul,abs_of_nonneg h]
  · rename_i h
    rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]

end Coins

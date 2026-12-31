import Roots
noncomputable section
namespace Coins.Plan

/-! Finite variational characterization of the two energy recursions.
A shape fixes every edge parameter but allows new terminal masses.
The homogeneous inequality applies also to competitors above unit cost. -/

structure Optimal (d : ℕ) (t : Plan) (C : ℝ) : Prop where
  lo : 0 ≤ C
  hi : C ≤ 1
  attained : ∃ v : Plan, v.shape = t.shape ∧ v.good ∧ v.cost d ≤ 1 ∧ v.mass = C
  bound : ∀ v : Plan, v.shape = t.shape → v.good → v.mass^d ≤ C^d * v.cost d

variable {d : ℕ} {l r t : Plan} {A B C : ℝ}

theorem Optimal.maximal (h : Optimal d t C) (hd : 0 < d) (v : Plan)
    (e : v.shape = t.shape) (g : v.good) (u : v.cost d ≤ 1) : v.mass ≤ C :=
  le_of_pow_le_pow_left₀ hd.ne' h.lo
    ((h.bound v e g).trans (mul_le_of_le_one_right (pow_nonneg h.lo d) u))

theorem Optimal.unique (h : Optimal d t C) (k : Optimal d t A) (hd : 0 < d) : C = A := by
  obtain ⟨x,i,j,u,rfl⟩ := h.attained
  obtain ⟨y,p,q,v,rfl⟩ := k.attained
  exact le_antisymm (k.maximal hd x i j u) (h.maximal hd y p q v)

theorem Optimal.interval (h : Optimal 2 t C) (x : ℝ) :
    t.carries x ↔ 0 ≤ x ∧ x ≤ C := by
  constructor
  · rintro ⟨v,e,g,k,rfl⟩
    exact ⟨(nonneg v g).1,h.maximal (by decide) v e g k⟩
  · exact fun a => smaller h.attained a.1 a.2

theorem optimal_tip (d : ℕ) (x : ℝ) : Optimal d (tip x) 1 := by
  refine ⟨zero_le_one,le_rfl,⟨tip 1,rfl,⟨zero_le_one,le_rfl⟩,by simp [cost],rfl⟩,?_⟩
  intro v _ g
  simpa only [one_pow,one_mul] using mass_bound (d:=d) v g

theorem optimal_step (h : Optimal d t C) (s : ℝ) (lo : 0 ≤ s) (hi : s ≤ 1) :
    Optimal d (step s t) (s*C) := by
  obtain ⟨x,i,j,u,m⟩ := h.attained
  refine ⟨mul_nonneg lo h.lo,(mul_le_of_le_one_left h.lo hi).trans h.hi,
    ⟨step s x,by simp [shape,i],⟨lo,hi,j⟩,u,by simp [mass,m]⟩,?_⟩
  intro v e g
  cases v with
  | tip _ | fork _ _ => simp [shape] at e
  | step b y =>
    simp only [shape,step.injEq] at e
    obtain ⟨rfl,p⟩ := e
    rw [mass,cost,mul_pow,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.bound y p g.2.2) (pow_nonneg lo d)

/-- The unused branch in a saturated fork is realized by an actual
zero-cost profile, even if its own capacity is positive. -/
theorem Optimal.extreme (h : Optimal d t C) (hd : 0 < d) (x : ℝ)
    (k : x=0 ∨ (x=C ∧ C=1)) :
    ∃ v : Plan, v.shape=t.shape ∧ v.good ∧ v.mass=x ∧ v.cost d ≤ v.mass^d := by
  obtain ⟨v,e,g,m,f⟩ := h.attained
  rcases k with rfl|⟨rfl,rfl⟩
  · exact ⟨v.shrink 0,(shrink_shape _ _).trans e,shrink_good g le_rfl zero_le_one,
      by simp [shrink_mass],by simp [shrink_mass,shrink_cost d 0 le_rfl,zero_pow hd.ne']⟩
  · exact ⟨v,e,g,f,by simpa only [f,one_pow] using m⟩

theorem optimal_unit (hd : 0 < d) (L : Optimal d l A) (R : Optimal d r B)
    (full : A=1 ∨ B=1) : Optimal d (fork l r) 1 := by
  obtain ⟨a,b,p,q,k⟩ : ∃ a b : ℝ, (a=0 ∨ (a=A ∧ A=1)) ∧
      (b=0 ∨ (b=B ∧ B=1)) ∧ a+b=1 := by
    rcases full with e|e
    · exact ⟨A,0,Or.inr ⟨rfl,e⟩,Or.inl rfl,by simp [e]⟩
    · exact ⟨0,B,Or.inl rfl,Or.inr ⟨rfl,e⟩,by simp [e]⟩
  obtain ⟨x,i,j,u,v⟩ := L.extreme hd a p
  obtain ⟨y,m,n,w,z⟩ := R.extreme hd b q
  have f : x.mass+y.mass=1 := by rw [u,w,k]
  refine ⟨zero_le_one,le_rfl,⟨fork x y,by simp [shape,i,m],⟨j,n⟩,?_,f⟩,?_⟩
  · rw [cost,f,one_pow]
    exact add_le_of_nonpos_right (max_le (sub_nonpos.mpr v) (sub_nonpos.mpr z))
  · intro s _ g
    simpa only [one_pow,one_mul] using mass_bound (d:=d) s g

/-- Supply the requested mass with a common residual allowance.
The zero-capacity case never divides by the capacity. -/
theorem Optimal.supply (h : Optimal d t C) (hd : 0 < d) (a y : ℝ)
    (pa : 0 ≤ a) (py : 0 ≤ y) (eq : (1-C^d)*a^d=C^d)
    (budget : y^d*(1+a^d) ≤ 1) :
    ∃ v : Plan, v.shape=t.shape ∧ v.good ∧ v.mass=y*a ∧ v.cost d-v.mass^d ≤ y^d := by
  rcases h.lo.eq_or_lt with z|pos
  · have e : a^d=0 := by simpa only [← z,zero_pow hd.ne',sub_zero,one_mul] using eq
    have az : a=0 := by
      refine le_antisymm (le_of_pow_le_pow_left₀ hd.ne' le_rfl ?_) pa
      rw [zero_pow hd.ne',e]
    obtain ⟨v,i,j,u,k⟩ := h.extreme hd 0 (Or.inl rfl)
    exact ⟨v,i,j,by rw [az,mul_zero,u],(sub_nonpos.mpr k).trans (pow_nonneg py d)⟩
  obtain ⟨v,i,j,u,k⟩ := h.attained
  let s := y*a/C
  have low : 0 ≤ s := div_nonneg (mul_nonneg py pa) pos.le
  have sp : s^d = y^d*(1+a^d) := by
    unfold s
    rw [div_pow,mul_pow,div_eq_iff (pow_pos pos d).ne']
    have f : a^d = (1+a^d)*C^d := by linarith only [eq]
    rw [mul_assoc]
    exact congrArg (y^d * ·) f
  have high : s ≤ 1 := le_of_pow_le_pow_left₀ hd.ne' zero_le_one (by rw [sp,one_pow]; exact budget)
  have m : (v.shrink s).mass = y*a := by
    rw [shrink_mass,k]
    exact div_mul_cancel₀ _ pos.ne'
  refine ⟨v.shrink s,(shrink_shape _ _).trans i,shrink_good j low high,m,?_⟩
  rw [shrink_cost d s low,m,mul_pow]
  linarith only [sp,mul_le_of_le_one_right (pow_nonneg low d) u]

theorem Optimal.residual (h : Optimal d t C) (v : Plan) (e : v.shape=t.shape)
    (g : v.good) (a : ℝ) (pa : 0 ≤ a) (eq : (1-C^d)*a^d=C^d) :
    v.mass^d ≤ a^d*(v.cost d-v.mass^d) := by
  have f : (1+a^d)*C^d=a^d := by linarith only [eq]
  have p : 0 ≤ 1+a^d := add_nonneg zero_le_one (pow_nonneg pa d)
  have k := mul_le_mul_of_nonneg_left (h.bound v e g) p
  rw [← mul_assoc (1+a^d) (C^d),f] at k
  linarith only [k]

/-- Normalize by the larger requested ratio. This gives a power bound
on the sum without taking a root of an arbitrary competitor's cost. -/
theorem sum_residual (hd : 0 < d) (a b x y E : ℝ)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (px : 0 ≤ x) (py : 0 ≤ y)
    (f : x^d ≤ a^d*E) (g : y^d ≤ b^d*E) :
    (x+y)^d ≤ (a+b)^d*E := by
  rcases pa.eq_or_lt with z|ha
  · have e : x=0 := le_antisymm (le_of_pow_le_pow_left₀ hd.ne' le_rfl
      (by simpa only [← z,zero_pow hd.ne',zero_mul] using f)) px
    simpa only [e,← z,zero_add] using g
  rcases pb.eq_or_lt with z|hb
  · have e : y=0 := le_antisymm (le_of_pow_le_pow_left₀ hd.ne' le_rfl
      (by simpa only [← z,zero_pow hd.ne',zero_mul] using g)) py
    simpa only [e,← z,add_zero] using f
  let s := max (x/a) (y/b)
  have p := div_nonneg px pa
  have q := div_nonneg py pb
  have u : x/a ≤ s := le_max_left _ _
  have v : y/b ≤ s := le_max_right _ _
  have k : s^d ≤ E := by
    rcases le_total (x/a) (y/b) with c|c
    · rw [show s=y/b from max_eq_right c,div_pow,div_le_iff₀ (pow_pos hb d),mul_comm E]
      exact g
    · rw [show s=x/a from max_eq_left c,div_pow,div_le_iff₀ (pow_pos ha d),mul_comm E]
      exact f
  have m := parallel_rule d hd a b x y s ha hb px py (p.trans u)
    (pow_le_pow_left₀ p u d) (pow_le_pow_left₀ q v d)
  refine (pow_le_pow_left₀ (add_nonneg px py) m.1 d).trans ?_
  rw [mul_pow,mul_comm (s^d)]
  exact mul_le_mul_of_nonneg_left k (pow_nonneg (add_nonneg pa pb) d)

theorem residual_normalize (d : ℕ) (s y x E : ℝ) (py : 0 ≤ y)
    (norm : y^d*(1+s^d) = 1) (q : x^d ≤ s^d*E) :
    x^d ≤ (y*s)^d*(x^d+E) := by
  calc
    x^d = (y^d*(1+s^d))*x^d := by rw [norm,one_mul]
    _ = y^d*(x^d+s^d*x^d) := by ring
    _ ≤ y^d*(s^d*E+s^d*x^d) :=
      mul_le_mul_of_nonneg_left (add_le_add_left q _) (pow_nonneg py d)
    _ = (y*s)^d*(x^d+E) := by rw [mul_pow]; ring

theorem optimal_fork (hd : 0 < d) (L : Optimal d l A) (R : Optimal d r B)
    (a b y : ℝ) (pa : 0 ≤ a) (pb : 0 ≤ b) (py : 0 ≤ y)
    (fa : (1-A^d)*a^d=A^d) (fb : (1-B^d)*b^d=B^d) (norm : y^d*(1+(a+b)^d)=1) :
    Optimal d (fork l r) (y*(a+b)) := by
  have budget (c : ℝ) (p : 0 ≤ c) (q : c ≤ a+b) : y^d*(1+c^d) ≤ 1 := by
    refine le_trans ?_ norm.le
    exact mul_le_mul_of_nonneg_left (by gcongr) (pow_nonneg py d)
  obtain ⟨x,i,j,m,u⟩ := L.supply hd a y pa py fa (budget a pa (le_add_of_nonneg_right pb))
  obtain ⟨z,p,q,n,v⟩ := R.supply hd b y pb py fb (budget b pb (le_add_of_nonneg_left pa))
  have g : (fork x z).good := ⟨j,q⟩
  have f : (fork x z).mass = y*(a+b) := by rw [mass,m,n,mul_add]
  have e : (fork x z).cost d ≤ 1 := by
    rw [cost]
    refine (add_le_add_right (max_le u v) _).trans ?_
    rw [m,n,← mul_add,mul_pow]
    linarith only [norm]
  have hi : y*(a+b) ≤ 1 := by
    rw [← f]
    exact le_of_pow_le_pow_left₀ hd.ne' zero_le_one
      (by rw [one_pow]; exact (mass_bound _ g).trans e)
  refine ⟨mul_nonneg py (add_nonneg pa pb),hi,⟨fork x z,by simp [shape,i,p],g,e,f⟩,?_⟩
  intro w eq ok
  cases w with
  | tip _ | step _ _ => simp [shape] at eq
  | fork w₁ w₂ =>
    simp only [shape,fork.injEq] at eq
    have left := L.residual w₁ eq.1 ok.1 a pa fa
    have right := R.residual w₂ eq.2 ok.2 b pb fb
    let E := max (w₁.cost d-w₁.mass^d) (w₂.cost d-w₂.mass^d)
    have h := sum_residual hd a b w₁.mass w₂.mass E pa pb (nonneg _ ok.1).1
      (nonneg _ ok.2).1 (left.trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (pow_nonneg pa d))) (right.trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (pow_nonneg pb d)))
    exact residual_normalize d (a+b) y _ E py norm h

/-- The deterministic recursion, including the convention for a unit
input. The equations avoid division by a zero or unit capacity. -/
inductive Capacity (d : ℕ) : Plan → ℝ → Prop
  | tip (x : ℝ) : Capacity d (.tip x) 1
  | step {t : Plan} {C : ℝ} (s : ℝ) (lo : 0 ≤ s) (hi : s ≤ 1) (child : Capacity d t C) :
      Capacity d (.step s t) (s*C)
  | unit {l r : Plan} {A B : ℝ} (L : Capacity d l A) (R : Capacity d r B)
      (full : A=1 ∨ B=1) : Capacity d (.fork l r) 1
  | fork {l r : Plan} {A B : ℝ} (L : Capacity d l A) (R : Capacity d r B)
      (a b y : ℝ) (pa : 0 ≤ a) (pb : 0 ≤ b) (py : 0 ≤ y)
      (fa : (1-A^d)*a^d=A^d) (fb : (1-B^d)*b^d=B^d) (norm : y^d*(1+(a+b)^d)=1) :
      Capacity d (.fork l r) (y*(a+b))

theorem Capacity.optimal (h : Capacity d t C) (hd : 0 < d) : Optimal d t C := by
  induction h with
  | tip x => exact optimal_tip d x
  | step s lo hi _ ih => exact optimal_step ih s lo hi
  | unit _ _ full L R => exact optimal_unit hd L R full
  | fork _ _ a b y pa pb py fa fb norm L R =>
    exact optimal_fork hd L R a b y pa pb py fa fb norm

theorem unit_root (d : ℕ) (sel : d=1 ∨ d=2) (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) :
    ∃ u : ℝ, 0 ≤ u ∧ u^d=x := by
  rcases sel with rfl|rfl
  · exact ⟨x,lo,pow_one _⟩
  · obtain ⟨u,p,_,e⟩ := real_roots x lo hi
    exact ⟨u,p,e⟩

theorem branch_parameter (d : ℕ) (sel : d=1 ∨ d=2) (x : ℝ) (lo : 0 ≤ x) (hi : x < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ (1-x^d)*a^d=x^d := by
  have hd : 0 < d := by omega
  have p : 0 < 1-x^d := by
    rw [sub_pos]
    by_contra! h
    exact hi.not_ge (le_of_pow_le_pow_left₀ hd.ne' lo (by rw [one_pow]; exact h))
  obtain ⟨u,q,f⟩ := unit_root d sel _ p.le (sub_le_self _ (pow_nonneg lo d))
  refine ⟨x/u,div_nonneg lo q,?_⟩
  rw [div_pow,f,mul_div_cancel₀ _ p.ne']

theorem common_parameter (d : ℕ) (sel : d=1 ∨ d=2) (s : ℝ) (lo : 0 ≤ s) :
    ∃ y : ℝ, 0 ≤ y ∧ y^d*(1+s^d)=1 := by
  have hi : 1 ≤ 1+s^d := le_add_of_nonneg_right (pow_nonneg lo d)
  have pos := zero_lt_one.trans_le hi
  obtain ⟨y,q,f⟩ := unit_root d sel (1/(1+s^d)) (div_nonneg zero_le_one pos.le)
    ((div_le_one pos).mpr hi)
  exact ⟨y,q,by rw [f,div_mul_cancel₀ _ pos.ne']⟩

theorem capacity_exists (d : ℕ) (sel : d=1 ∨ d=2) (t : Plan) (g : t.good) :
    ∃ C, Capacity d t C := by
  have hd : 0 < d := by omega
  induction t with
  | tip x => exact ⟨1,.tip x⟩
  | step s t ih =>
    obtain ⟨C,e⟩ := ih g.2.2
    exact ⟨s*C,.step s g.1 g.2.1 e⟩
  | fork l r il ir =>
    obtain ⟨A,L⟩ := il g.1
    obtain ⟨B,R⟩ := ir g.2
    by_cases full : A=1 ∨ B=1
    · exact ⟨1,.unit L R full⟩
    have x := L.optimal hd
    have z := R.optimal hd
    obtain ⟨a,pa,fa⟩ := branch_parameter d sel A x.lo
      (x.hi.lt_of_ne (fun e => full (Or.inl e)))
    obtain ⟨b,pb,fb⟩ := branch_parameter d sel B z.lo
      (z.hi.lt_of_ne (fun e => full (Or.inr e)))
    obtain ⟨y,py,f⟩ := common_parameter d sel _ (add_nonneg pa pb)
    exact ⟨y*(a+b),.fork L R a b y pa pb py fa fb f⟩

theorem finite_capacity (d : ℕ) (sel : d=1 ∨ d=2) (t : Plan) (g : t.good) :
    ∃! C, Capacity d t C ∧ Optimal d t C := by
  obtain ⟨C,h⟩ := capacity_exists d sel t g
  have hd : 0 < d := by omega
  exact ⟨C,⟨h,h.optimal hd⟩,fun _ k => k.2.unique (h.optimal hd) hd⟩

theorem capacity_iff_optimal (sel : d=1 ∨ d=2) (g : t.good) :
    Capacity d t C ↔ Optimal d t C := by
  have hd : 0 < d := by omega
  refine ⟨fun h => h.optimal hd,fun h => ?_⟩
  obtain ⟨A,k⟩ := capacity_exists d sel t g
  rw [h.unique (k.optimal hd) hd]
  exact k

theorem finite_profile (t : Plan) (g : t.good) :
    ∃ v : Plan, v.shape=t.shape ∧ v.good ∧ v.cost 2 ≤ 1 ∧ Capacity 2 t v.mass ∧
      ∀ x : ℝ, t.carries x → x ≤ v.mass := by
  obtain ⟨C,h⟩ := capacity_exists 2 (Or.inr rfl) t g
  have k := h.optimal (by decide)
  obtain ⟨v,a,b,e,rfl⟩ := k.attained
  exact ⟨v,a,b,e,h,fun x q => ((k.interval x).mp q).2⟩

theorem Capacity.information (h : Capacity 2 t C) {m : ℝ} (f : Information t m) :
    m ≤ 60*C :=
  full_cost f (fun x q => (((h.optimal (by decide)).interval x).mp q).2)

/-- Identify the degree-one rule with the rational fork formula used
for the binary observation experiment. -/
theorem optimal_fused (L : Optimal 1 l A) (R : Optimal 1 r B) :
    Optimal 1 (fork l r) (fused A B) := by
  by_cases full : A=1 ∨ B=1
  · obtain ⟨top,left,right,_⟩ := binary_parallel A B L.lo R.lo L.hi R.hi
    have eq : fused A B = 1 := by rcases full with h|h <;> linarith
    rw [eq]
    exact optimal_unit (by decide) L R full
  have small := L.hi.lt_of_ne (fun e => full (Or.inl e))
  have ne : A*B ≠ 1 := ((mul_le_of_le_one_right L.lo R.hi).trans_lt small).ne
  obtain ⟨a,pa,u⟩ := branch_parameter 1 (Or.inl rfl) A L.lo small
  obtain ⟨b,pb,v⟩ := branch_parameter 1 (Or.inl rfl) B R.lo
    (R.hi.lt_of_ne (fun e => full (Or.inr e)))
  obtain ⟨y,py,w⟩ := common_parameter 1 (Or.inl rfl) _ (add_nonneg pa pb)
  have k := optimal_fork (by decide) L R a b y pa pb py u v w
  simp only [pow_one] at u v w
  have p : (1-A)*(1-B)*(a+b)=A+B-2*A*B := by
    linarith only [congrArg (fun t : ℝ => t*(1-B)) u,congrArg (fun t : ℝ => t*(1-A)) v]
  have q : (1-A)*(1-B)*(1+(a+b))=1-A*B := by linarith only [p]
  have e : fused A B = y*(a+b) := by
    rw [fused,if_neg ne]
    apply (div_eq_iff (sub_ne_zero.mpr (Ne.symm ne))).mpr
    rw [← p,← q]
    calc
      _ = (y*(1+(a+b)))*((1-A)*(1-B)*(a+b)) := by rw [w,one_mul]
      _ = _ := by ring
  rw [e]
  exact k

end Coins.Plan

namespace Coins

theorem Trial.binary_optimal (x : Trial) : Plan.Optimal 1 x.plan x.binaryCap := by
  induction x with
  | ask t _ _ => exact Plan.optimal_tip 1 (t^2)
  | step t lo hi _ ih =>
    exact Plan.optimal_step ih (t^2) (sq_nonneg t)
      (by simpa only [one_pow] using pow_le_pow_left₀ lo hi 2)
  | fork _ _ L R => exact Plan.optimal_fused L R

end Coins

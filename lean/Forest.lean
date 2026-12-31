import Roots
noncomputable section
namespace Coins.Plan

def tips : Plan → ℕ
  | tip _ => 1
  | step _ t => t.tips
  | fork a b => a.tips + b.tips

theorem support (t : Plan) : t.used ≤ t.tips := by
  induction t with
  | tip => simp [used,tips]; split <;> decide
  | step _ _ ih => exact ih
  | fork _ _ i j => exact Nat.add_le_add i j

theorem few (t : Plan) (p : t.good) : t.mass ≤ (t.tips:ℝ)*t.best := by
  induction t with
  | tip => simpa only [mass,tips,best,Nat.cast_one,mul_one] using p.2
  | step r t ih =>
    simp only [mass,tips,best]
    linarith only [mul_le_mul_of_nonneg_left (ih p.2.2) p.1]
  | fork a b i j =>
    simp only [mass,tips,best,Nat.cast_add,add_mul]
    exact add_le_add ((i p.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)))
      ((j p.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)))

/-- Each side plan has its terminal masses rescaled to account
for the copy probabilities above the point of departure. -/
inductive PathBlocks : Plan → Plan → ℝ → List Plan → Prop
  | here (t : Plan) : PathBlocks t t 1 []
  | edge {t z d l} (r : ℝ) (p : PathBlocks t z d l) :
      PathBlocks (step r t) z (r*d) (l.map (shrink r))
  | left {t z d l} (a : Plan) (p : PathBlocks t z d l) :
      PathBlocks (fork t a) z d (a::l)
  | right {t z d l} (a : Plan) (p : PathBlocks t z d l) :
      PathBlocks (fork a t) z d (a::l)

def span : List Plan → ℕ
  | [] => 0
  | a::l => a.tips+span l

def ready (t : Plan) := t.good ∧ t.cost 2 ≤ 1

theorem shrink_tips (t : Plan) (r : ℝ) : (t.shrink r).tips = t.tips := by
  induction t with
  | tip => rfl
  | step _ _ i => exact i
  | fork _ _ i j => simp only [shrink,tips,i,j]

theorem push (l : List Plan) (r : ℝ) :
    sideMass ((l.map (shrink r)).map mass) = r * sideMass (l.map mass) ∧
      span (l.map (shrink r)) = span l := by
  induction l with
  | nil => simp [sideMass,span]
  | cons a l ih =>
    simp only [List.map_cons,sideMass,shrink_mass,span,shrink_tips,ih.1,ih.2,mul_add]
    exact ⟨trivial,trivial⟩

theorem separate {t z : Plan} {d s : ℝ} (p : Spine t z d s) :
    ∃ l, PathBlocks t z d l ∧ sideMass (l.map mass)=s ∧ t.tips=z.tips+span l := by
  induction p with
  | here t => exact ⟨[],.here t,rfl,rfl⟩
  | edge r _ ih =>
    obtain ⟨l,b,c,h⟩ := ih
    exact ⟨l.map (shrink r),.edge r b,by rw [(push l r).1,c],by rw [(push l r).2,tips,h]⟩
  | left a _ ih =>
    obtain ⟨l,b,c,h⟩ := ih
    exact ⟨a::l,.left a b,by simp only [List.map_cons,sideMass,c,add_comm],
      by simp only [tips,span]; omega⟩
  | right a _ ih =>
    obtain ⟨l,b,c,h⟩ := ih
    exact ⟨a::l,.right a b,by simp only [List.map_cons,sideMass,c],
      by simp only [tips,span]; omega⟩

theorem budget {a b : Plan} (e : (fork a b).ready) : a.ready ∧ b.ready := by
  obtain ⟨x,y⟩ := (fork_budget 2 a b 1).mp e.2
  have h : 0 ≤ a.mass*b.mass := mul_nonneg (nonneg a e.1.1).1 (nonneg b e.1.2).1
  exact ⟨⟨e.1.1,by linarith only [x,h,sq_nonneg b.mass]⟩,
    ⟨e.1.2,by linarith only [y,h,sq_nonneg a.mass]⟩⟩

theorem path_budget {t z d l} (p : PathBlocks t z d l) (e : t.ready) :
    z.ready ∧ (∀ a ∈ l, ready a) ∧ 0 ≤ d ∧ d ≤ 1 := by
  induction p with
  | here => exact ⟨e,by simp,zero_le_one,le_rfl⟩
  | edge r _ ih =>
    obtain ⟨i,j,k,u⟩ := ih ⟨e.1.2.2,e.2⟩
    refine ⟨i,?_,mul_nonneg e.1.1 k,(mul_le_of_le_one_left k e.1.2.1).trans u⟩
    intro a h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    refine ⟨shrink_good (j b hb).1 e.1.1 e.1.2.1,?_⟩
    rw [shrink_cost _ _ e.1.1]
    have le : r^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ e.1.1 e.1.2.1 2
    exact (mul_le_of_le_one_right (sq_nonneg _) (j b hb).2).trans le
  | left a _ ih =>
    obtain ⟨i,j,k,u⟩ := ih (budget e).1
    exact ⟨i,by simpa only [List.forall_mem_cons] using And.intro (budget e).2 j,k,u⟩
  | right a _ ih =>
    obtain ⟨i,j,k,u⟩ := ih (budget e).2
    exact ⟨i,by simpa only [List.forall_mem_cons] using And.intro (budget e).1 j,k,u⟩

def bundle : List Plan → Plan
  | [] => tip 0
  | a::l => fork a (bundle l)

theorem bundle_rule (l : List Plan) (h : ∀ a ∈ l, ready a) :
    (bundle l).good ∧ (bundle l).mass=sideMass (l.map mass) ∧ (bundle l).used ≤ span l := by
  induction l with
  | nil => simp [bundle,good,mass,used,sideMass,span]
  | cons a l ih =>
    obtain ⟨p,q,r⟩ := ih fun b k => h b (List.mem_cons_of_mem _ k)
    exact ⟨⟨(h _ (by simp)).1,p⟩,by simp only [bundle,mass,List.map_cons,sideMass,q],
      Nat.add_le_add (support a) r⟩

inductive Chosen : List Plan → List BinaryVote → ℕ → List ℝ → Prop
  | nil : Chosen [] [] 0 []
  | cons {l xs n w} (a : Plan) (v : Plan) (u : Retained (4*v.mass)) (p : u.profile.plan=v)
      (r : Pruned v a) (c : Chosen l xs n w) :
      Chosen (a::l) (⟨u.data.cor,u.data.cor_bounds.1,u.data.cor_bounds.2⟩::xs)
        (v.used+n) (4*v.mass::w)

theorem unbundle {v : Plan} {l : List Plan} (p : Pruned v (bundle l)) (h : ∀ a ∈ l, ready a) :
    ∃ xs w, Chosen l xs v.used w ∧ Sources w (xs.map BinaryVote.t) ∧
      sideMass w=4*v.mass := by
  induction l generalizing v with
  | nil =>
    simp only [bundle] at p
    cases p with
    | tip a b =>
      have e := le_antisymm b a
      simp only [e,used,if_true,mass,mul_zero]
      exact ⟨[],[],.nil,.nil,rfl⟩
  | cons a l ih =>
    simp only [bundle] at p
    cases p with
    | @fork y z _ _ r t =>
      obtain ⟨xs,w,c,s,i⟩ := ih t fun b k => h b (List.mem_cons_of_mem _ k)
      have e := h a (by simp)
      obtain ⟨x,f⟩ := lift real_roots (pruned_good r e.1)
      obtain ⟨q,d,u,k⟩ := real_roots (1/100000) (by norm_num) (by norm_num)
      let vote : Retained (4*y.mass) := ⟨x,by rw [f]; exact (pruning r e.1).2.2.trans e.2,
        by rw [f],q,d,u,k⟩
      refine ⟨_,_,Chosen.cons a y vote f r c,.add _ vote s,?_⟩
      simp only [sideMass,i,mass,mul_add]

theorem votes_exist (l : List Plan) (p : ∀ a ∈ l, ready a) :
    ∃ xs n w, Chosen l xs n w ∧ Sources w (xs.map BinaryVote.t) ∧
      sideMass (l.map mass) ≤ sideMass w ∧ 4*n ≤ span l+3 := by
  obtain ⟨i,j,r⟩ := bundle_rule l p
  obtain ⟨v,h,k,b⟩ := keep_quarter i
  obtain ⟨xs,w,c,s,e⟩ := unbundle h p
  exact ⟨xs,v.used,w,c,s,by rw [e,← j]; exact k,by omega⟩

end Coins.Plan

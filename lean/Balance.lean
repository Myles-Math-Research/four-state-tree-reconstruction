import Cut
noncomputable section
namespace Coins

/-- Disjoint subsequences of labels, where a label can include its weight. -/
inductive Deal {α : Type} : List α → List α → List α → Prop
  | nil : Deal [] [] []
  | keep {u v l : List α} (x : α) (h : Deal l u v) : Deal (x::l) (x::u) v
  | drop {u v l : List α} (x : α) (h : Deal l u v) : Deal (x::l) u (x::v)

variable {α : Type}

theorem Deal.swap {l u v : List α} (h : Deal l u v) : Deal l v u := by
  induction h with
  | nil => exact Deal.nil
  | keep x _ i => exact Deal.drop x i
  | drop x _ i => exact Deal.keep x i

def weight (w : α → ℝ) : List α → ℝ
  | [] => 0
  | a::l => w a + weight w l

theorem bisect (w : α → ℝ) (l : List α) :
    ∃ u v, Deal l u v ∧ u.length ≤ v.length ∧ v.length ≤ u.length+1 ∧
    u.length+v.length = l.length ∧ weight w l = weight w u + weight w v := by
  induction l with
  | nil => exact ⟨[],[],Deal.nil,by simp [weight]⟩
  | cons a l ih =>
    obtain ⟨u,v,h,g,t,e,k⟩ := ih
    refine ⟨v,a::u,(h.keep a).swap,?_,?_,?_,?_⟩
    · exact t
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · simp only [weight,k]; ring

theorem select_half (w : α → ℝ) (l : List α) :
    ∃ u v, Deal l u v ∧ 2*u.length ≤ l.length+1 ∧ weight w l ≤ 2*weight w u := by
  obtain ⟨u,v,h,g,t,e,k⟩ := bisect w l
  rcases le_total (weight w u) (weight w v) with a|a
  · exact ⟨v,u,h.swap,by omega,by linarith⟩
  · exact ⟨u,v,h,by omega,by linarith⟩

/-- A second bisection costs another factor two but fixes both odd lengths. -/
theorem select_quarter (w : α → ℝ) (l : List α) :
    ∃ u v a b, Deal l u v ∧ Deal u a b ∧ 4*a.length ≤ l.length+3 ∧
      weight w l ≤ 4*weight w a := by
  obtain ⟨u,v,h,g,t⟩ := select_half w l
  obtain ⟨a,b,p,q,s⟩ := select_half w u
  exact ⟨u,v,a,b,h,p,by omega,by linarith⟩

theorem room (n m i j : ℕ) (_nn : 1 ≤ n) (_nm : 1 ≤ m) (total : 3 ≤ n+m)
    (a : 4*i ≤ n+3) (b : 4*j ≤ m+3) : 2*(i+j) ≤ n+m+1 := by omega

/-- Separate half budgets suffice if only one block uses mixed tags
and the other consists of a single predetermined question. -/
theorem reserve (w : α → ℝ) (l r : List α) (hl : 0 < l.length) (hr : 0 < r.length) :
    ∃ a b c d, Deal l a b ∧ Deal r c d ∧ weight w l ≤ 2*weight w a ∧
      weight w r ≤ 2*weight w c ∧ 2*a.length ≤ l.length+r.length ∧
      2*c.length ≤ l.length+r.length := by
  obtain ⟨a,b,p,q,s⟩ := select_half w l
  obtain ⟨c,d,u,v,t⟩ := select_half w r
  exact ⟨a,b,c,d,p,u,s,t,by omega,by omega⟩

theorem fill (n u v : ℕ) (hu : 2*u ≤ n) (hv : 2*v ≤ n) :
    ∃ a b : ℕ, u+a+v+b=n ∧ u+a ≤ v+b ∧ v+b ≤ u+a+1 := by
  exact ⟨n/2-u,n-n/2-v,by omega⟩

theorem reserve_total (i j k l : ℕ)
    (even : 2*i+2*j ≤ k+l+1) (u v : ℕ) (d : u+v=i+j) :
    ∃ x y : ℕ, u+x+v+y=k+l ∧ u+x ≤ v+y+1 ∧ v+y ≤ u+x+1 := by
  by_cases h : 2*u ≤ k+l
  · exact ⟨(k+l)/2-u,k+l-(k+l)/2-v,by omega⟩
  · exact ⟨k+l-(k+l)/2-u,(k+l)/2-v,by omega⟩

end Coins

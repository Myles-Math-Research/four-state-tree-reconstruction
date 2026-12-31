import Six
noncomputable section
namespace Coins

/-- With prior odds 9:1 on the positive product, two children with
transmission 1/2. Joint weights have denominator 20 * 8². -/
def priorWeight (x : Bool) (a b : SixColor) : ℕ :=
  (if x then 9 else 1) * sixBitSum fun u => sixFactor 5 (x,u) a * sixFactor 5 (x,u) b

def priorDirect (x a b : Bool) :=
  sixBitSum fun i => sixBitSum fun j => priorWeight x (a,i) (b,j)

theorem prior_rule (a b : SixColor) :
    priorDirect false a.1 b.1 ≤ priorDirect true a.1 b.1 ∧
    ((priorWeight true a b < priorWeight false a b) ↔ a=b ∧ a.1=false) := by
  obtain ⟨x,u⟩ := a
  obtain ⟨y,v⟩ := b
  cases x <;> cases y <;> cases u <;> cases v <;> decide

theorem prior_counts :
    (sixColorSum fun a => sixColorSum fun b => priorWeight true a b + priorWeight false a b) =
      1280 ∧
    (sixBitSum fun a => sixBitSum fun b => max (priorDirect true a b) (priorDirect false a b)) =
      1152 ∧
    (sixColorSum fun a => sixColorSum fun b => max (priorWeight true a b) (priorWeight false a b)) =
      1168 ∧ (1152:ℝ)/1280=9/10 ∧ (1168:ℝ)/1280=73/80 := by
  refine ⟨by decide,by decide,by decide,by norm_num,by norm_num⟩

/-- Two complete child colours and a third second-sign vote.
The root is (+,+). In the switch event, replace the second sign in
the first product by the independent third second sign of mean t. -/
def firstSign (a : SixColor) : ℝ := if a.2 then 1 else -1
def productSign (a : SixColor) : ℝ := if a.1 then 1 else -1
def expectationOn (t : ℝ) (a b : SixColor) : ℝ :=
  let u := firstSign a
  let v := firstSign b
  if u=v ∧ u*productSign a= -(v*productSign b) then u*t else productSign a

def fairChildren (t : ℝ) (f : SixColor → ℝ) :=
  ((1+3*t)*f (true,true)+(1-t)*(f (false,true)+f (true,false)+f (false,false)))/4

theorem five_gain (t : ℝ) (lo : 0 < t) (hi : t < 1) :
    (fairChildren t fun a => fairChildren t fun b => expectationOn t a b) =
      t+(1-t)*t^2/2 ∧ t < t+(1-t)*t^2/2 := by
  constructor
  · norm_num [fairChildren,expectationOn,firstSign,productSign]
    ring
  · exact lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr hi) (pow_pos lo 2)) (by norm_num))

theorem six_noise {p d : ℝ} (x : 73/90-6/1000 ≤ p) (y : d ≤ 4/5) : d < p := by
  linarith only [x,y]

end Coins

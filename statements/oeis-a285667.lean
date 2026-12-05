import Mathlib
namespace OMA.S_oeis_a285667

/-- Left-to-right nonoverlapping replacements 00→001 and 1→010. -/
def replace : List Bool → List Bool
  | [] => []
  | [false] => [false]
  | false::false::xs => [false,false,true] ++ replace xs
  | false::true::xs => [false,false,true,false] ++ replace xs
  | true::xs => [false,true,false] ++ replace xs

def stage (k : ℕ) := replace^[k] [false,false]

/-- Actual replacement stages determine occurrences. Both ranks and positions start at one. -/
def Occurs (bit : Bool) (n p : ℕ) : Prop := ∃ k, ∃ u v : List Bool,
  stage k=u++bit::v ∧ n=u.count bit+1 ∧ p=u.length+1
noncomputable def position (bit : Bool) (n : ℕ) := sInf {p | Occurs bit n p}
noncomputable def ratio (bit : Bool) (n : ℕ) : ℝ := (position bit n:ℝ)/n

def Statement : Prop :=
  (∀ k l, k≤ l → (stage k).IsPrefix (stage l)) ∧
  (∀ bit n, 0< n → ∃! p, Occurs bit n p) ∧
  ∃ l m z : ℝ, 1< l ∧ l<2 ∧ l^3=l^2+l+1 ∧
    m=l^2 ∧ z=(l+1)/2 ∧
    338/100< m ∧ m<339/100 ∧ 141/100< z ∧ z<142/100 ∧
    Filter.Tendsto (ratio true) Filter.atTop (nhds m) ∧
    Filter.Tendsto (ratio false) Filter.atTop (nhds z) ∧
    (∀ n, 0< n → |ratio true n-m|<1 ∧ |ratio false n-z|<1) ∧
    (∀ n, 0< n → 5/2≤ ratio true n ∧ ratio true n≤44/13 ∧
      1≤ ratio false n ∧ ratio false n≤3/2) ∧
    ratio true 2=5/2 ∧ ratio true 52=44/13 ∧ ratio false 1=1 ∧ ratio false 4=3/2

theorem main : Statement := by sorry
end OMA.S_oeis_a285667

import Mathlib

namespace OMA.S_oeis_a288553

/-- One left-to-right, nonoverlapping application of Kimberling's binary replacement. -/
def replace : List Bool → List Bool
  | false :: false :: xs => [false,true,false,true] ++ replace xs
  | true :: xs => [false,true,true] ++ replace xs
  | false :: true :: xs => false :: replace (true :: xs)
  | [false] => [false]
  | [] => []

/-- The even and odd subsequences of actual replacements of the seed 00. -/
def stage (odd : Bool) (k : ℕ) : List Bool :=
  replace^[2*k + (if odd then 1 else 0)] [false,false]

/-- The n-th occurrence is in position p, counting from one, in a finite prefix of the limit. -/
def Occurs (odd bit : Bool) (n p : ℕ) : Prop := ∃ k, ∃ u v : List Bool,
  stage odd k = u ++ bit :: v ∧ n = u.count bit + 1 ∧ p = u.length + 1

noncomputable def position (odd bit : Bool) (n : ℕ) : ℕ := sInf {p | Occurs odd bit n p}

noncomputable def ratio (odd bit : Bool) (n : ℕ) : ℝ := (position odd bit n : ℝ)/n

/-- Sharp extrema, including occurrence witnesses for both equalities. -/
def extremal (odd bit : Bool) (start i j : ℕ) (lo hi : ℝ) : Prop :=
  (∀ n ≥ start, lo ≤ ratio odd bit n ∧ ratio odd bit n ≤ hi) ∧
  ratio odd bit i = lo ∧ ratio odd bit j = hi

def Statement : Prop :=
  (∀ o b n, 0<n → ∃! p, Occurs o b n p) ∧
  ∃ l m : ℝ, 234/100 < l ∧ l < 235/100 ∧ l^3=l^2+4*l-2 ∧
    m=l/(l-1) ∧ 174/100 < m ∧ m < 175/100 ∧
    (∀ o, Filter.Tendsto (ratio o true) Filter.atTop (nhds m) ∧
      Filter.Tendsto (ratio o false) Filter.atTop (nhds l)) ∧
    (∀ n ≥ 1, -2 < m-ratio false true n ∧ m-ratio false true n < 1) ∧
    (∀ n ≥ 1, -1 < m-ratio true true n ∧ m-ratio true true n < 1) ∧
    (∀ o n, 1 ≤ n → -1 < l-ratio o false n ∧ l-ratio o false n < 2) ∧
    (∀ n ≥ 1, m ≤ ratio false true n ∧ ratio false true n ≤ 3 ∧
                 1 ≤ ratio false false n ∧ ratio false false n ≤ l) ∧
    ratio false true 1=3 ∧ ratio false false 1=1 ∧
    IsGLB (Set.range (fun n : ℕ => ratio false true (n+1))) m ∧
    IsLUB (Set.range (fun n : ℕ => ratio false false (n+1))) l ∧
    extremal true true 1 6 1 (5/3) 2 ∧ extremal true false 1 1 57 1 (139/57)

theorem main : Statement := by sorry
end OMA.S_oeis_a288553

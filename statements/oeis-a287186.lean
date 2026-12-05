import Mathlib

namespace OMA.S_oeis_a287186

/-- One left-to-right, nonoverlapping application of Kimberling's binary replacement. -/
def replace : List Bool → List Bool
  | false :: false :: xs => [true,false,false,false] ++ replace xs
  | true :: false :: xs => [false,false,false] ++ replace xs
  | a :: true :: xs => a :: replace (true :: xs)
  | [a] => [a]
  | [] => []

/-- Odd iterates start at the first iterate of 00, even iterates at its second iterate. -/
def stage (odd : Bool) (k : ℕ) : List Bool :=
  replace^[2*k + (if odd then 1 else 2)] [false,false]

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
  (∀ odd bit n, 0 < n → ∃! p, Occurs odd bit n p) ∧
  (∃ l m : ℝ, 1 < l ∧ l^3 = 2*l+2 ∧ m=(4+4*l^2+7*l)/(l^2+l) ∧
    5899/1000 < m ∧ m < 5900/1000 ∧
    (∀ n ≥ 3, -1 < m-ratio true true n ∧ m-ratio true true n < 1) ∧
    (∀ n ≥ 1, -1 < m-ratio false true n ∧ m-ratio false true n ≤ m-4 ∧ m-4 < 2) ∧
    (∀ odd n, 1 ≤ n → -1 < m/(m-1)-ratio odd false n ∧ m/(m-1)-ratio odd false n < 1) ∧
    ∀ odd : Bool,
    Filter.Tendsto (ratio odd true) Filter.atTop (nhds m) ∧
    Filter.Tendsto (ratio odd false) Filter.atTop (nhds (m/(m-1)))) ∧
  extremal true true 3 3 7 (16/3) 6 ∧
  extremal true false 1 7 1 (8/7) 2 ∧
  extremal false true 1 1 101 4 (600/101) ∧
  extremal false false 1 1 10 1 (13/10)

theorem main : Statement := by sorry

end OMA.S_oeis_a287186

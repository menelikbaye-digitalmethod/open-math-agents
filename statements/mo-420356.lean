import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic


/-!
# Recursive runoff voting

Gro-Tsen, MathOverflow 420356, April 2022.
https://mathoverflow.net/questions/420356/recursive-runoff-voting-schemes

Each profile is a probability distribution on complete rankings of the n
candidates. Restricting a ranking to a menu transfers its mass to the first
candidate still present. The state records the ordinary rule on every menu
and the dual rule on that menu with all rankings reversed. Restriction and
reversal commute. Consequently each new table repeatedly eliminates the
previous other table's choice until one candidate remains. A tie for an
extremum gives an undefined result.

Gro-Tsen's four-candidate examples include a two-cycle. The April 2022
discussion asked whether the even and odd subsequences each stabilize.
The first clause exhibits five candidates with winners A,A,E,E repeated
from depth three, even after avoiding any specified countable family of
proper affine hyperplanes. The two distinct winners show that the
eventual period is exactly four. An affine equation with coefficients c
and level b is proper on the simplex exactly when at least one vertex
fails it. The earlier examples and code are at
https://gist.github.com/Gro-Tsen/4c5c6eda84a7d7e503bc119a188c9d63 .

The second clause asks for eventual periodicity and a bound
depending only on n. Unique extrema on each restricted menu are sufficient
to rule out undefined choices. In particular this condition holds off the
finitely many initial pairwise score-tie hyperplanes.
-/
namespace OMA.S_mo_420356

namespace RecursiveRunoff

abbrev Menu (n : ℕ) := Finset (Fin n)
abbrev Table (n : ℕ) := Menu n → Option (Fin n)
abbrev State (n : ℕ) := Table n × Table n
abbrev Scores (n : ℕ) (α : Type*) := Menu n → Fin n → α

/-- Find a unique largest score if largest=true, and a unique smallest score otherwise.
Candidates outside the menu are excluded. -/
def extreme {n : ℕ} {α : Type*} [LinearOrder α] (largest : Bool)
    (score : Scores n α) (S : Menu n) : Option (Fin n) :=
  (List.finRange n).find? (fun i =>
    decide (i ∈ S) && (List.finRange n).all (fun j =>
      decide (j ∉ S ∨ i = j) || if largest then decide (score S j < score S i)
        else decide (score S i < score S j)))

def initial {n : ℕ} {α : Type*} [LinearOrder α] (score : Scores n α) : State n :=
  (extreme true score, extreme false score)

/-- Apply the given choice table to successive menus, removing its choice.
A singleton survives. A tie or invalid elimination gives no result. -/
def survivorAux {n : ℕ} (f : Table n) : ℕ → Menu n → Option (Fin n)
  | 0, S => if S.card = 1 then (List.finRange n).find? (fun i => decide (i ∈ S)) else none
  | k+1, S =>
    if S.card = 1 then (List.finRange n).find? (fun i => decide (i ∈ S))
    else match f S with
      | none => none
      | some i => if i ∈ S then survivorAux f k (S.erase i) else none

def survivor {n : ℕ} (f : Table n) : Table n := survivorAux f n

/-- The second component is the dual rule applied to the reversed profile. -/
def step {n : ℕ} (x : State n) : State n := (survivor x.2, survivor x.1)

def evolve {n : ℕ} (x : State n) : ℕ → State n
  | 0 => x
  | k+1 => step (evolve x k)

def winner {n : ℕ} (x : State n) (k : ℕ) := (evolve x k).1 Finset.univ

/-- Top-ranked candidate of the indicated restricted ballot. -/
def firstOn {n : ℕ} (order : List (Fin n)) (S : Menu n) : Option (Fin n) :=
  order.find? (fun i => decide (i ∈ S))

end RecursiveRunoff

namespace RecursiveRunoff
/-- A ranking lists each candidate exactly once, from first to last. -/
abbrev Ranking (n : ℕ) := ↥((List.finRange n).permutations.toFinset)

/-- Total first-place weight after restricting the ballots to a menu. -/
noncomputable def profileScores {n : ℕ} (w : Ranking n → ℝ) : Scores n ℝ :=
  fun S i => ∑ r : Ranking n, (if firstOn r.val S = some i then (1:ℝ) else 0) * w r

end RecursiveRunoff

namespace RecursiveRunoff

def Simplex {n : ℕ} (p : Ranking n → ℝ) : Prop :=
  (∀ r, 0 ≤ p r) ∧ ∑ r, p r = 1

noncomputable def result {n : ℕ} (p : Ranking n → ℝ) (k : ℕ) : Option (Fin n) :=
  winner (initial (profileScores p)) k

def UniqueExtrema {n : ℕ} (p : Ranking n → ℝ) : Prop :=
  ∀ S : Menu n, S.Nonempty →
    ((initial (profileScores p)).1 S).isSome = true ∧
    ((initial (profileScores p)).2 S).isSome = true

def Stabilizes {n : ℕ} (p : Ranking n → ℝ) : Prop :=
  ∃ i : Fin n, ∃ K : ℕ, ∀ k ≥ K, result p k = some i

/-- From depth three onward the two distinct winners alternate in pairs.
This specifies the four phases without identifying a transient as a cycle. -/
def FourPhases (p : Ranking 5 → ℝ) : Prop :=
  ∀ k : ℕ, result p (3+4*k) = some 0 ∧ result p (3+4*k+1) = some 0 ∧
    result p (3+4*k+2) = some 4 ∧ result p (3+4*k+3) = some 4

end RecursiveRunoff
open RecursiveRunoff

theorem main :
    (∀ (c : ℕ → Ranking 5 → ℝ) (b : ℕ → ℝ),
        (∀ j, ∃ r, c j r ≠ b j) →
        ∃ p : Ranking 5 → ℝ, Simplex p ∧
          (∀ j, ∑ r, c j r * p r ≠ b j) ∧
          UniqueExtrema p ∧ FourPhases p ∧ ¬ Stabilizes p) ∧
    (∃ B : ℕ → ℕ, ∀ (n : ℕ), 0 < n →
      ∀ p : Ranking n → ℝ, Simplex p → UniqueExtrema p →
        (∀ k, (result p k).isSome = true) ∧
        ∃ a d : ℕ, 0 < d ∧ a+d ≤ B n ∧ ∀ k, result p (a+k+d) = result p (a+k)) := by
  sorry

end OMA.S_mo_420356

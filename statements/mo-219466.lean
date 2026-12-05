import Mathlib

-- MathOverflow 219466, asked by Francis Raj S.
-- https://mathoverflow.net/questions/219466
-- Credit: @altock
namespace OMA.S_mo_219466

abbrev Vertex (n : ℕ) := Finset (Fin n)

def hDist {n : ℕ} (x y : Vertex n) : ℕ := (symmDiff x y).card

def admissible {n : ℕ} (k : ℕ) (F : Finset (Vertex n)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, hDist x y ≤ k

open Classical in
noncomputable def commonOutside {n : ℕ} (k : ℕ) (F : Finset (Vertex n)) : Finset (Vertex n) :=
  (Finset.univ.filter (fun x => ∀ y ∈ F, hDist y x ≤ k)) \ F

-- At equal cardinality the larger binary encoding comes first.
def binaryCode {n : ℕ} (x : Vertex n) : ℕ := ∑ i ∈ x, 2 ^ (i : ℕ)

def comesBeforeOrEq {n : ℕ} (x y : Vertex n) : Prop :=
  x.card < y.card ∨ (x.card = y.card ∧ binaryCode y ≤ binaryCode x)

open Classical in
noncomputable def initial (n l : ℕ) : Finset (Vertex n) :=
  Finset.univ.filter fun x =>
    (Finset.univ.filter (fun y => comesBeforeOrEq y x ∧ ¬ comesBeforeOrEq x y)).card < l

/-- The first `l` sets in simplicial order form a maximizing family whenever
there is a feasible family of size `l`. The competitor `F` is arbitrary. -/
theorem main : ∀ (n k l : ℕ), 2 ≤ l → l ≤ 2 ^ (n - 1) → ∀ F : Finset (Vertex n),
    F.card = l → admissible k F →
    (initial n l).card = l ∧ admissible k (initial n l) ∧
      (commonOutside k F).card ≤ (commonOutside k (initial n l)).card := by sorry

end OMA.S_mo_219466

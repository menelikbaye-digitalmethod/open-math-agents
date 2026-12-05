import Mathlib

/-!
# Tiling squares with oblongs

Source: https://mathoverflow.net/questions/314229

Credit: @max-otc

Claim: there is N such that the first N oblongs (k x (k+1), k = 1..N) can be partitioned into at least 2 sets, each of which tiles a square.
Conventions: the oblong with index k has sides k and k+1. Rotations by 90 degrees are allowed, and the tiles are axis-parallel on the integer grid. A square of positive integer side s is tiled when every cell is covered by exactly one placed oblong and every oblong lies inside the square. Every oblong of the set must be used.
The question asks whether such an N exists, so the statement asserts existence.
-/

namespace OMA.S_mo_314229

/-- Width of oblong k in orientation b (true: k, false: k+1). -/
def wd (k : ℕ) (b : Bool) : ℕ := if b then k else k + 1

/-- Height of oblong k in orientation b. -/
def ht (k : ℕ) (b : Bool) : ℕ := if b then k + 1 else k

/-- The oblongs with indices in S tile a square of some positive integer side. -/
def Tiles (S : Finset ℕ) : Prop :=
  ∃ s : ℕ, 0 < s ∧ ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
    (∀ k ∈ S, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s) ∧
    (∀ i < s, ∀ j < s, ∃! k, k ∈ S ∧ x k ≤ i ∧ i < x k + wd k (r k) ∧
        y k ≤ j ∧ j < y k + ht k (r k))

theorem main : ∃ N : ℕ, ∃ P : Finset (Finset ℕ), 2 ≤ P.card ∧
    (∀ A ∈ P, A ⊆ Finset.Icc 1 N ∧ Tiles A) ∧
    (∀ k ∈ Finset.Icc 1 N, ∃! A, A ∈ P ∧ k ∈ A) := by
  sorry

end OMA.S_mo_314229

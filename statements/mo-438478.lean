import Mathlib

/-!
# Characters of alternating groups

Source: https://mathoverflow.net/questions/438478
Credit: @zarnab222-dev

The source asserts: S_12 has no character of dimension 2 * 3696 = 7392, and there are precisely
two characters of dimension 3696, with partitions (5,2,2,1,1,1) and (6,3,1,1,1); likewise for
S_13 (6864, partitions (4,2,2,2,1,1,1) and (7,4,1,1), none of 13728) and S_15 (32032, partitions
(3,3,2,2,2,1,1,1) and (8,5,2), none of 64064). This states these three assertions. The degree of
the irreducible character of S_n attached to a partition is given by the hook length formula
n! / (product of hook lengths); a partition of n is a nonincreasing list of positive naturals
with sum n.
-/

namespace OMA.S_mo_438478

/-- A partition of `n`: a nonincreasing list of positive naturals summing to `n`. -/
def IsPartition (n : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n

/-- Length of column `j` of the Young diagram of `l` (the conjugate partition). -/
def colLen (l : List ℕ) (j : ℕ) : ℕ := (l.filter (fun x => decide (j < x))).length

/-- Hook length of the cell in row `i`, column `j`: arm + leg + 1. -/
def hook (l : List ℕ) (i j : ℕ) : ℕ := (l.getD i 0 - j) + (colLen l j - i) - 1

/-- Product of all hook lengths of the Young diagram of `l`. -/
def hookProd (l : List ℕ) : ℕ :=
  ∏ i ∈ Finset.range l.length, ∏ j ∈ Finset.range (l.getD i 0), hook l i j

/-- Degree of the irreducible character of `S_n` for the partition `l` (hook length formula). -/
def hookDim (l : List ℕ) : ℕ := (l.sum).factorial / hookProd l

theorem main :
    (∀ l : List ℕ, IsPartition 12 l →
      ((hookDim l = 3696 ↔ l = [6, 3, 1, 1, 1] ∨ l = [5, 2, 2, 1, 1, 1]) ∧ hookDim l ≠ 7392)) ∧
    (∀ l : List ℕ, IsPartition 13 l →
      ((hookDim l = 6864 ↔ l = [7, 4, 1, 1] ∨ l = [4, 2, 2, 2, 1, 1, 1]) ∧ hookDim l ≠ 13728)) ∧
    (∀ l : List ℕ, IsPartition 15 l →
      ((hookDim l = 32032 ↔ l = [8, 5, 2] ∨ l = [3, 3, 2, 2, 2, 1, 1, 1]) ∧
        hookDim l ≠ 64064)) := by
  sorry

end OMA.S_mo_438478

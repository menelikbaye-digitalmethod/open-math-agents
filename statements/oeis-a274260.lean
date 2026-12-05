import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.ExistsUnique

/-!
# A274260: Unique forbidden residues for the greedy prime offsets

Source: https://oeis.org/A274260 (R. Michael Perry)
Credit: @Alienchisel

The greedy sequence A135311 begins at 0. Each new offset is the least
integer greater than all earlier offsets that leaves at least one
residue class missing modulo every prime. The conjecture is that exactly
one residue class is absent from the entire sequence for every prime.
-/

namespace OMA.S_oeis_a274260

/-- A finite set of offsets omits some residue class modulo every prime. -/
def IsAdmissible (s : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ x ∈ s, x % p ≠ r

/-- The least larger offset preserving admissibility. For the greedy sets,
one exists by taking a sufficiently large multiple of the product of
the primes up to the size of the enlarged set. -/
noncomputable def nextOffset (s : Finset ℕ) : ℕ := by
  classical
  exact if h : ∃ x : ℕ, (∀ y ∈ s, y < x) ∧ IsAdmissible (insert x s) then
    Nat.find h
  else
    0

/-- The first n + 1 offsets of A135311. -/
noncomputable def greedyOffsets : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 =>
    let s := greedyOffsets n
    insert (nextOffset s) s

theorem main : ∀ p : ℕ, p.Prime → ∃! r : ℕ,
    r < p ∧ ∀ n : ℕ, ∀ x ∈ greedyOffsets n, x % p ≠ r := by
  sorry

end OMA.S_oeis_a274260

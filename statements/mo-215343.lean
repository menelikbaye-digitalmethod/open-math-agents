import Mathlib

/-!
# Counting the size of the largest sets of independent strings

For a binary string of length `2n - 1`, its counting array lists, for each of its `n` substrings of length `n`,
the number of `1`s in it. Two strings match when their counting arrays `L₁, L₂` satisfy `L₁[i] ≤ 2 L₂[i]` and
`L₂[i] ≤ 2 L₁[i]` for every `i`. The question asks how the size of the largest set of strings of length `2n - 1`
in which no two match grows with `n`, and lists the optimal sizes `2, 4, 10, 16, 31` for `n = 1, …, 5`.
Formalized here: the optimal sizes for `n = 1, 2, 3`, namely `2`, `4` and `10`.

Source: https://mathoverflow.net/questions/215343
-/

namespace OMA.S_mo_215343

/-- The counting array of a binary string `s` of length `2n - 1`: entry `i` is the number of `1`s in the
substring of length `n` starting at position `i`. -/
def countArray (n : ℕ) (s : Fin (2 * n - 1) → Bool) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun j =>
    s ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩ = true).card

/-- Two strings match when their counting arrays agree within a factor of 2 in every entry. -/
def Match (n : ℕ) (s t : Fin (2 * n - 1) → Bool) : Prop :=
  ∀ i : Fin n, countArray n s i ≤ 2 * countArray n t i ∧ countArray n t i ≤ 2 * countArray n s i

/-- A set of strings no two of which match. -/
def Independent (n : ℕ) (S : Finset (Fin (2 * n - 1) → Bool)) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ Match n s t

theorem main :
    IsGreatest {k | ∃ S, Independent 1 S ∧ S.card = k} 2 ∧
    IsGreatest {k | ∃ S, Independent 2 S ∧ S.card = k} 4 ∧
    IsGreatest {k | ∃ S, Independent 3 S ∧ S.card = k} 10 := by
  sorry

end OMA.S_mo_215343

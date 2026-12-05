import Mathlib

/-!
# OEIS A379404: Eventual increase in the columns of a run-end index array

Source: https://oeis.org/A379404
Input word: https://oeis.org/A039702

Start with the residues of successive primes modulo four. In each round,
retain the original indices of the last terms of the runs, then delete
them before the next round. This uses the residual word at every round,
as in the source's program and displayed array. The array starts with
the first row of extracted indices.
-/

namespace OMA.S_oeis_a379404

noncomputable def residue (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime i % 4

def RunEnds (remaining : Set ℕ) : Set ℕ :=
  {i | i ∈ remaining ∧ ∃ j,
    IsLeast {k | i < k ∧ k ∈ remaining} j ∧ residue i ≠ residue j}

def remaining : ℕ → Set ℕ
  | 0 => Set.univ
  | r + 1 => remaining r \ RunEnds (remaining r)

def rowIndices (r : ℕ) : Set ℕ :=
  RunEnds (remaining r)

noncomputable def entry (r c : ℕ) : ℕ :=
  1 + Nat.nth (fun i => i ∈ rowIndices r) c

theorem main :
    (∀ r : ℕ, (rowIndices r).Infinite) ∧
      ∀ c : ℕ, ∃ R : ℕ, ∀ r ≥ R, entry r c < entry (r + 1) c := by
  sorry

end OMA.S_oeis_a379404


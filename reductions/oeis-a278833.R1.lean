import OMAStatements.S_oeis_a278833
import Mathlib

/-!
# Reduction oeis-a278833.R1

A278833 records the indices where `v n = (digit sum of F n) - n` attains a new maximum, and
conjectures that the index set is exactly the thirteen listed terms. Two independent inputs
suffice:

* `H1`: a finite verification up to `2619`, matching the listed terms;
* `H2`: for every `n > 2619` some earlier index already has `v` at least as large.

`main` assembles the exact set equality from these two hypotheses.
-/

open OMA.S_oeis_a278833

namespace OMA.R_oeis_a278833_R1

/-- Finite verification: below `2619` the record indices are exactly the listed terms. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 2619 →
    ((∀ m : ℕ, m < n → v m < v n) ↔
      n ∈ ({0, 6, 11, 16, 58, 178, 195, 273, 695, 862, 989, 2477, 2619} : Set ℕ))

/-- No record index is larger than `2619`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2619 < n → ¬ (∀ m : ℕ, m < n → v m < v n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a278833.main := by
  intro h1 h2
  show {n : ℕ | ∀ m : ℕ, m < n → v m < v n}
      = ({0, 6, 11, 16, 58, 178, 195, 273, 695, 862, 989, 2477, 2619} : Set ℕ)
  ext n
  constructor
  · intro hn
    by_cases hle : n ≤ 2619
    · exact (h1 n hle).mp hn
    · exact absurd hn (h2 n (by omega))
  · intro hn
    have hb : n ≤ 2619 := by
      have hmem := hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      omega
    exact (h1 n hb).mpr hn

end OMA.R_oeis_a278833_R1

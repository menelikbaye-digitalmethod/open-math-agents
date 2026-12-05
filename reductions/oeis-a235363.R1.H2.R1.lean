import OMAReductions.R_oeis_a235363_R1
import Mathlib

-- Reduction oeis-a235363.R1.H2.R1 of the step oeis-a235363.R1.H2 (Agoh-Giuga direction:
-- odd squarefree composite m = 2n+1 fails the congruence).
-- Credit: @kernl
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Split the open range into a finite kernel-checkable prefix and the open tail

* `H1`: the range `1 ≤ n ≤ 100000`. A finite statement: for each such n the residue
  `(1 + ∑ k ∈ Icc 1 (2n), k^(2n)) % (2n+1)` is a concrete number ≠ 0, checkable by a
  computed witness table (each summand is a modular exponentiation).
* `H2`: the open tail `n > 100000`. The hard core, isolated in a single step.
-/

namespace OMA.R_oeis_a235363_R1_H2_R1

/-- The finite range: a computation over 1 ≤ n ≤ 100000. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100000 → ¬ (2 * n + 1).Prime → Squarefree (2 * n + 1) →
    (1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % (2 * n + 1) ≠ 0

/-- The open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 100000 < n → ¬ (2 * n + 1).Prime → Squarefree (2 * n + 1) →
    (1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % (2 * n + 1) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a235363_R1.H2 := by
  intro h1 h2 n hn hnp hsf
  by_cases h : n ≤ 100000
  · exact h1 n hn h hnp hsf
  · exact h2 n (by omega) hnp hsf

end OMA.R_oeis_a235363_R1_H2_R1

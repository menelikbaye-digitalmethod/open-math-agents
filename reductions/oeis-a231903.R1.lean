import OMAStatements.S_oeis_a231903

-- Reduction oeis-a231903.R1 of A231903: even numbers with exactly one Goldbach representation
-- Credit: @ds-oeis-2

/-!
# Reduction of A231903 to the two residue classes modulo `6`

A representation `n = p + q` with `p < q` and `p, q > 3` prime has both primes coprime to `6`,
so each is `1` or `5` modulo `6`.  The conjecture is that exactly one such representation occurs
only for `n = 12, 16, 20, 22, 26, 32, 38, 62`.

The finite range `n ≤ 62` is decided directly.  For the tail `n > 62` the conjecturally hard
statement is that `numReps n ≠ 1`; it is split here by `n % 6 = 0` (`H1`) and `n % 6 ≠ 0` (`H2`),
the two cases in which the residues of the two primes are constrained differently.
-/

namespace OMA.R_oeis_a231903_R1

open OMA.S_oeis_a231903

/-- Tail with `n ≡ 0 (mod 6)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 62 < n → Even n → n % 6 = 0 → numReps n ≠ 1

/-- Tail with `n ≢ 0 (mod 6)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 62 < n → Even n → n % 6 ≠ 0 → numReps n ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a231903.main := by
  intro h1 h2
  ext n
  rw [Set.mem_setOf_eq]
  by_cases hn : n ≤ 62
  · interval_cases n <;> decide
  · have hn62 : 62 < n := by omega
    constructor
    · rintro ⟨he, hrep⟩
      by_cases h6 : n % 6 = 0
      · exact absurd hrep (h1 n hn62 he h6)
      · exact absurd hrep (h2 n hn62 he h6)
    · intro hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end OMA.R_oeis_a231903_R1

import OMAStatements.S_oeis_a357678

/-!
# A357678 split at the generalized Fermat exponents

The entry itself records that the terms past the first correspond to generalized Fermat primes
in base ten. That is the split taken here.

H1 is the elementary half. If the exponent carries an odd factor above one, write n = m * d with
d odd and d above one; then 10 ^ m + 1 divides 10 ^ n + 1 and lies strictly between one and it,
so the value is composite. Hence a prime value forces the exponent to be a power of two.

H2 is the open half: no base ten generalized Fermat number of index at least two is prime.

Together they pin the set to the three exponents 0, 2 ^ 0 and 2 ^ 1, whose values are the primes
2, 11 and 101.
-/

namespace OMA.R_oeis_a357678_R1

/-- A positive exponent giving a prime value of `10 ^ n + 1` must be a power of two. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → (10 ^ n + 1).Prime → ∃ k : ℕ, n = 2 ^ k

/-- No base ten generalized Fermat number of index at least two is prime. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k → ¬ (10 ^ 2 ^ k + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357678.main := by
  intro h1 h2
  apply Set.eq_of_subset_of_subset
  · intro n hn
    simp only [Set.mem_setOf_eq] at hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · obtain ⟨k, rfl⟩ := h1 n hpos hn
      rcases lt_or_ge k 2 with hk | hk
      · interval_cases k <;> norm_num
      · exact absurd hn (h2 k hk)
  · intro n hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    simp only [Set.mem_setOf_eq]
    rcases hn with rfl | rfl | rfl <;> norm_num

end OMA.R_oeis_a357678_R1

import FormalConjectures.Wikipedia.Lemoine

-- Reduction Lemoine.lemoine_conjecture_extension.R1 of Lemoine's conjecture — Kiltinen–Young extension
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Lemoine.lemoine_conjecture_extension: a kernel-checkable initial range, and the open rest

* `H1`: every odd `n > 8` is `p + 2q` with odd primes `p, q, r, s` and `2 + pq = 2^a + r`, `2p + q = 2^b + s`, for `n ≤ 1008`. A finite statement, proved in the Lean kernel by a checked witness table.
* `H2`: the same for every `n > 1008`. This is the open conjecture.
-/

namespace OMA.R_Lemoine_lemoine_conjecture_extension_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → Odd n → n ≤ 1008 →
    ∃ (p q r s a b : ℕ), Lemoine.OddPrime p ∧ Lemoine.OddPrime q ∧ Lemoine.OddPrime r ∧ Lemoine.OddPrime s ∧
    p + 2 * q = n ∧ 2 + p * q = 2 ^ a + r ∧ 2 * p + q = 2 ^ b + s

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → Odd n → 1008 < n →
    ∃ (p q r s a b : ℕ), Lemoine.OddPrime p ∧ Lemoine.OddPrime q ∧ Lemoine.OddPrime r ∧ Lemoine.OddPrime s ∧
    p + 2 * q = n ∧ 2 + p * q = 2 ^ a + r ∧ 2 * p + q = 2 ^ b + s

theorem main : H1 → H2 → type_of% @Lemoine.lemoine_conjecture_extension := by
  intro h1 h2 n hn odd
  by_cases h : n ≤ 1008
  · exact h1 n hn odd h
  · exact h2 n hn odd (by omega)

end OMA.R_Lemoine_lemoine_conjecture_extension_R1

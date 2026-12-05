import OMAStatements.S_oeis_a037059
import Mathlib

/-! # Reduction oeis-a037059.R1 - least prime with n 3's: candidate + uniqueness

The conjecture: for `n ≠ 1`, the smallest prime containing exactly `n` digits
`3` equals `⌊10^(n+1)/3⌋` with one digit `3` replaced by a `c ∈ {1,2,4,5,7,8}`.
The statement quantifies over every `p` that is the least prime with `n`
digits `3`; a least element of a set of naturals is unique, so the claim is
pinned on one concrete candidate. Split:

* `H1` : the conjectured candidate (the near-repunit with one digit swapped)
  IS the least prime with `n` digits `3` — the full content of the
  conjecture, now attached to an explicit number.
* `H2` : two least primes with `n` digits `3` coincide — provable: each
  minimality clause forbids strict inequality in both directions. -/

namespace OMA.R_oeis_a037059_R1

/-- The conjectured near-repunit is the least prime with `n` digits `3`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≠ 1 → ∃ k c q : ℕ, k ≤ n ∧ c ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) ∧
    (q : ℤ) = ((10 ^ (n + 1) / 3 : ℕ) : ℤ) + ((c : ℤ) - 3) * (10 : ℤ) ^ k ∧
    OMA.S_oeis_a037059.IsLeastPrimeWithDigits 3 n q

/-- The least prime with `n` digits `3` is unique. -/
def H2 : Prop :=
  ∀ n p q : ℕ, OMA.S_oeis_a037059.IsLeastPrimeWithDigits 3 n p →
    OMA.S_oeis_a037059.IsLeastPrimeWithDigits 3 n q → p = q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037059.main := by
  intro h1 h2 n p hn hp
  obtain ⟨k, c, q, hk, hc, hq, hqL⟩ := h1 n hn
  rw [h2 n p q hp hqL]
  exact ⟨k, c, hk, hc, hq⟩

end OMA.R_oeis_a037059_R1

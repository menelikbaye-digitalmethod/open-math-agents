import OMAStatements.S_oeis_a037071
import Mathlib

/-! # Reduction oeis-a037071.R1 - least prime with n 9's: candidate + uniqueness

The conjecture: for every `n`, the smallest prime containing exactly `n`
digits `9` equals `⌊10^(n+1)/9⌋ * 9 = 10^(n+1) - 1` with one digit `9`
replaced by a `c ∈ {1, 2, 4, 5, 7, 8}`. The statement quantifies over every
`p` that is the least prime with `n` digits `9`; a least element of a set of
naturals is unique, so the claim is pinned on one concrete candidate. Split:

* `H1` : the conjectured candidate (the repunit `10^(n+1) - 1` with one
  digit swapped) IS the least prime with `n` digits `9` — the full content
  of the conjecture, now attached to an explicit number.
* `H2` : two least primes with `n` digits `9` coincide — provable: each
  minimality clause forbids strict inequality in both directions. -/

namespace OMA.R_oeis_a037071_R1

/-- The conjectured near-repunit is the least prime with `n` digits `9`. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ k c q : ℕ, k ≤ n ∧ c ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) ∧
    q + (9 - c) * 10 ^ k = (10 ^ (n + 1) / 9) * 9 ∧
    OMA.S_oeis_a037071.IsLeastPrimeWithDigits 9 n q

/-- The least prime with `n` digits `9` is unique. -/
def H2 : Prop :=
  ∀ n p q : ℕ, OMA.S_oeis_a037071.IsLeastPrimeWithDigits 9 n p →
    OMA.S_oeis_a037071.IsLeastPrimeWithDigits 9 n q → p = q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037071.main := by
  intro h1 h2 n p hp
  obtain ⟨k, c, q, hk, hc, hq, hqL⟩ := h1 n
  rw [h2 n p q hp hqL]
  exact ⟨k, c, hk, hc, hq⟩

end OMA.R_oeis_a037071_R1

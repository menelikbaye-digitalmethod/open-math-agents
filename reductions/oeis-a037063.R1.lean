import OMAStatements.S_oeis_a037063
import Mathlib

/-! # Reduction oeis-a037063.R1 - least prime with n 5's: candidate + uniqueness

The conjecture: for `1 < n`, the smallest prime containing exactly `n` digits
`5` equals `⌊10^(n+1)/9⌋ * 50 + b` with `1 ≤ b ≤ 9` and one of the first `n+1`
digits `5` replaced by a `c < 5`. The statement quantifies over every `p`
that is the least prime with `n` digits `5`; a least element of a set of
naturals is unique, so the claim is pinned on one concrete candidate. Split:

* `H1` : the conjectured candidate (the near-repunit family) IS the least
  prime with `n` digits `5` — the full content of the conjecture, now
  attached to an explicit number.
* `H2` : two least primes with `n` digits `5` coincide — provable: each
  minimality clause forbids strict inequality in both directions. -/

namespace OMA.R_oeis_a037063_R1

/-- The conjectured near-repunit is the least prime with `n` digits `5`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ b k c q : ℕ, 1 ≤ b ∧ b ≤ 9 ∧ 1 ≤ k ∧ k ≤ n + 1 ∧ c < 5 ∧
    q + (5 - c) * 10 ^ k = (10 ^ (n + 1) / 9) * 50 + b ∧
    OMA.S_oeis_a037063.IsLeastPrimeWithDigits 5 n q

/-- The least prime with `n` digits `5` is unique. -/
def H2 : Prop :=
  ∀ n p q : ℕ, OMA.S_oeis_a037063.IsLeastPrimeWithDigits 5 n p →
    OMA.S_oeis_a037063.IsLeastPrimeWithDigits 5 n q → p = q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037063.main := by
  intro h1 h2 n p hn hp
  obtain ⟨b, k, c, q, hb1, hb2, hk1, hk2, hc, hq, hqL⟩ := h1 n hn
  rw [h2 n p q hp hqL]
  exact ⟨b, k, c, hb1, hb2, hk1, hk2, hc, hq⟩

end OMA.R_oeis_a037063_R1

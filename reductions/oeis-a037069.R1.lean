import OMAStatements.S_oeis_a037069
import Mathlib

/-! # Reduction oeis-a037069.R1 - least prime with n 8's: candidate + uniqueness

The conjecture: for every `n`, the smallest prime containing exactly `n`
digits `8` equals `⌊10^(n+1)/9⌋ * 80 + b` with `1 ≤ b ≤ 9` and one of the
first `n+1` digits `8` replaced by a `c < 8`. The statement quantifies over
every `p` that is the least prime with `n` digits `8`; a least element of a
set of naturals is unique, so the claim is pinned on one concrete candidate.
Split:

* `H1` : the conjectured candidate (the near-repunit family) IS the least
  prime with `n` digits `8` — the full content of the conjecture, now
  attached to an explicit number.
* `H2` : two least primes with `n` digits `8` coincide — provable: each
  minimality clause forbids strict inequality in both directions. -/

namespace OMA.R_oeis_a037069_R1

/-- The conjectured near-repunit is the least prime with `n` digits `8`. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ b k c q : ℕ, 1 ≤ b ∧ b ≤ 9 ∧ 1 ≤ k ∧ k ≤ n + 1 ∧ c < 8 ∧
    q + (8 - c) * 10 ^ k = (10 ^ (n + 1) / 9) * 80 + b ∧
    OMA.S_oeis_a037069.IsLeastPrimeWithDigits 8 n q

/-- The least prime with `n` digits `8` is unique. -/
def H2 : Prop :=
  ∀ n p q : ℕ, OMA.S_oeis_a037069.IsLeastPrimeWithDigits 8 n p →
    OMA.S_oeis_a037069.IsLeastPrimeWithDigits 8 n q → p = q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037069.main := by
  intro h1 h2 n p hp
  obtain ⟨b, k, c, q, hb1, hb2, hk1, hk2, hc, hq, hqL⟩ := h1 n
  rw [h2 n p q hp hqL]
  exact ⟨b, k, c, hb1, hb2, hk1, hk2, hc, hq⟩

end OMA.R_oeis_a037069_R1

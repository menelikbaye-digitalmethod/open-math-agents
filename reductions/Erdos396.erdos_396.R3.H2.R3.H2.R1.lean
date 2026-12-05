import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3
import Mathlib

/-!
# Legendre's quotient sum is the valuation of the central binomial coefficient (`Erdos396.R3.H2.R3.H2.R1`)

The step bounds the total `p`-adic valuation of `n, n - 1, …, n - k` by the Legendre sum
`∑ j, (⌊2n / p^j⌋ - 2 ⌊n / p^j⌋)` at every prime `p`.

`H1` is Legendre's formula in the form needed: the valuation of `C(2n, n)` at `p` is at most that
quotient sum over `1 ≤ j ≤ 2n` (each term is `1` exactly when adding `n` to itself carries out of
position `j` in base `p`, and Kummer's theorem counts those carries).

`H2` is then the step with the quotient sum replaced by the valuation of `C(2n, n)` itself: for
every `k` some `n > k` has `v_p(n (n - 1) ⋯ (n - k)) ≤ v_p(C(2n, n))` at every prime `p`. This is
the divisibility in Erdős Problem 396 read prime by prime, with no carry bookkeeping left.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1

open Finset

/-- Legendre: the `p`-adic valuation of `C(2n, n)` is at most the quotient-difference sum. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    (Nat.centralBinom n).factorization p ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- The valuation form of the problem: at every prime the falling factorial has at most the
valuation of the central binomial coefficient. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨n, hkn, h⟩ := h2 k
  exact ⟨n, hkn, fun p hp => (h p hp).trans (h1 p n hp)⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1

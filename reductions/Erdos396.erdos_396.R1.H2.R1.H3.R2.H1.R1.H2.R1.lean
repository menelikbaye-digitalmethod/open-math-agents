import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1
import Mathlib

/-!
# Kummer carry count for the aligned endpoint search (`Erdos396.R1.H2.R1.H3.R2.H1.R1.H2.R1`)

The step asks, for `k ≥ 17` (under the existence hypothesis), for an aligned `n ≥ k + 2` such
that for every prime `p > k + 2` dividing a factor `n - i` (`i < k + 2`),
`(n - i).factorization p ≤ n.centralBinom.factorization p`.

`H1` (Kummer, via `Nat.factorization_choose'`): the number of carry positions
`j ∈ [1, log_p (2 n)]` with `p ^ j ≤ 2 (n % p ^ j)` is at most
`n.centralBinom.factorization p` (in fact equal).

`H2` is the step with `n.centralBinom.factorization p` replaced by that carry count: the
large-prime condition stated through the base-`p` digits of `n`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1

open scoped BigOperators

/-- Kummer: the carry count of `n + n` in base `p` is at most the valuation of `centralBinom n`. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card ≤
      n.centralBinom.factorization p

/-- The aligned endpoint search with the large-prime condition stated as a carry count. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ n : ℕ, k + 2 ≤ n ∧ ((k + 2).factorial *
        ∏ p ∈ (Finset.Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime, p) ∣ n + 1 ∧
      ∀ i < k + 2, ∀ p : ℕ, p.Prime → k + 2 < p → p ∣ n - i →
        (n - i).factorization p ≤
          ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1.H2 := by
  intro h1 h2 k hk hw
  obtain ⟨n, hn, hdvd, h⟩ := h2 k hk hw
  exact ⟨n, hn, hdvd, fun i hi p hp hkp hpi => (h i hi p hp hkp hpi).trans (h1 p n hp)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1

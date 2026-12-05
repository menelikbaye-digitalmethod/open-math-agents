import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# Legendre terms as carry indicators (`R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R3`)

The step asks for `n` with `p ^ (k + 1) ∣ n + 1` at the primes `p ≤ k + 1`, and bounds `v_p(n - i)` by the
Legendre sum `∑_{1 ≤ j ≤ log_p (2 X)} (⌊2 X / p ^ j⌋ - 2 ⌊X / p ^ j⌋)`, with `X = n` at the primes
`k + 1 < p ≤ 2 k` and `X` the `p`-free part of `n - i` at the primes `p > 2 k`.

`H1` evaluates each Legendre term: `⌊2 n / p ^ j⌋ - 2 ⌊n / p ^ j⌋` is `1` when there is a carry
at position `j` (that is, `p ^ j ≤ 2 (n % p ^ j)`) and `0` otherwise.

`H2` is the step with each Legendre sum replaced by the number of carry positions in the same
range. By `H1` the two quantities are equal.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R3

open Finset

/-- Each Legendre term of the central binomial coefficient is the carry indicator at position `j`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, 0 < p →
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0

/-- The step with the Legendre sums replaced by counts of carry positions. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ((Icc 1 (Nat.log p (2 * ((n - i) / p ^ (n - i).factorization p)))).filter fun j => p ^ j ≤ 2 * (((n - i) / p ^ (n - i).factorization p) % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  have e : ∀ p X : ℕ, 0 < p →
      ∑ j ∈ Icc 1 (Nat.log p (2 * X)), ((2 * X) / p ^ j - 2 * (X / p ^ j)) =
      ((Icc 1 (Nat.log p (2 * X))).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
    intro p X hp
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl (fun j _ => h1 p X j hp)
  obtain ⟨n, hn, ha, hb, hc⟩ := h2 k hk
  refine ⟨n, hn, ha, fun p hp hkp hp2 i hi => ?_, fun p hp hkp i hi hd => ?_⟩
  · rw [e p n hp.pos]; exact hb p hp hkp hp2 i hi
  · rw [e p _ hp.pos]; exact hc p hp hkp i hi hd

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R3

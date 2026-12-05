import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R2.H2
-- Credit: @tsik2011-dev

/-!
# Linear 2-Adic Valuation Budget for High-Jump Shift Chains

Along any strictly decreasing high-jump chain `f 0 > f 1 > ... > f L` in `S` with
`32 ∣ 1 + f i` (`i < L`), the `L` chain primes contribute `2 ^ (5 * L)` to `∏ p ∈ S, (1 + p)`,
each of the remaining `S.card - L` odd primes in `S` contributes at least `2`, and each odd prime
factor of `c` contributes at least `2` to `u = ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)`.
Comparing 2-adic valuations across `u * ∏ p ∈ S, (1 + p) = (2 * b) * ∏ p ∈ S, p` yields the
linear binary-exponent lower bound `4 * L + S.card + c.primeFactors.card ≤ a + 1`.

1. `H1`: Unconditional 2-adic valuation budget `4 * L + S.card + c.primeFactors.card ≤ a + 1`.
2. `H2`: High-jump chain length bound strengthened with the linear 2-adic budget.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1

open scoped BigOperators

/-- Linear 2-adic valuation budget forced by `L` strictly decreasing `32`-shift steps in `S`. -/
def H1 : Prop :=
  ∀ (c a L : ℕ) (S : Finset ℕ) (f : ℕ → ℕ),
    Odd c → 5 ≤ a →
    (∀ p ∈ S, p.Prime ∧ 3 ≤ p) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    (∀ i ≤ L, f i ∈ S) →
    (∀ i < L, 32 ∣ 1 + f i) →
    (∀ i < L, f (i + 1) < f i) →
    4 * L + S.card + c.primeFactors.card ≤ a + 1

/-- High-jump chain length impossibility equipped with both exponential decay and linear 2-adic budget. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      31 ^ L * f L ≤ f 0 → (∀ i < L, f (i + 1) < f i) →
      4 * L + S.card + c.primeFactors.card ≤ a + 1 → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨L, hL⟩ := h2 c hc hpow
  refine ⟨L, fun a S ha hS4 hSsub hpS hbal f hf hstep hdec hmono => ?_⟩
  have hp3 : ∀ p ∈ S, p.Prime ∧ 3 ≤ p :=
    fun p hp => ⟨(hpS p hp).1, (Finset.mem_Icc.mp (hSsub hp)).1⟩
  have hbudget : 4 * L + S.card + c.primeFactors.card ≤ a + 1 :=
    h1 c a L S f hc ha hp3 hbal hf (fun i hi => (hstep i hi).1) hmono
  exact hL a S ha hS4 hSsub hpS hbal f hf hstep hdec hmono hbudget

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1

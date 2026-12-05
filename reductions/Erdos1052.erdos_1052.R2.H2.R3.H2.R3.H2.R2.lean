import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3

/-!
# Exponential Descent Reduction for High-Jump Shift Chains (`R2.H2.R3.H2.R3.H2.R2`)

Along any high-jump shift chain `f 0, f 1, ..., f L` in `S ⊆ Icc 3 u` where
`32 ∣ 1 + f i` and `ordCompl[2] (1 + f i) = f (i + 1)` for every `i < L`,
factoring out the 2-part of `1 + f i` gives `32 * f (i + 1) ≤ 1 + f i`, hence
`31 * f (i + 1) ≤ f i` since `f (i + 1) ≥ 1`. Inducting along the chain forces
exponential decay `31 ^ L * f L ≤ f 0` and strict monotonicity `f (i + 1) < f i`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3.H2` into:
1. `H1`: exponential descent `31 ^ L * f L ≤ f 0` and strict descent `∀ i < L, f (i + 1) < f i`.
2. `H2`: chain-length impossibility strengthened with `31 ^ L * f L ≤ f 0` and strict monotonicity.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2

/-- Exponential decay `31 ^ L * f L ≤ f 0` and strict descent for high-jump chains. -/
def H1 : Prop :=
  ∀ (L : ℕ) (f : ℕ → ℕ), (∀ i ≤ L, 3 ≤ f i) →
    (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
    31 ^ L * f L ≤ f 0 ∧ ∀ i < L, f (i + 1) < f i

/-- Uniform high-jump chain length impossibility strengthened with exponential descent. -/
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
      31 ^ L * f L ≤ f 0 → (∀ i < L, f (i + 1) < f i) → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨L, hL⟩ := h2 c hc hpow
  refine ⟨L, fun a S ha hS4 hSsub hpS hbal f hf hstep => ?_⟩
  have hf3 : ∀ i ≤ L, 3 ≤ f i := fun i hi => (Finset.mem_Icc.mp (hSsub (hf i hi))).1
  obtain ⟨hdec, hmono⟩ := h1 L f hf3 hstep
  exact hL a S ha hS4 hSsub hpS hbal f hf hstep hdec hmono

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2

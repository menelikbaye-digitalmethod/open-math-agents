import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3

/-!
# Dyadic Jump-Ratio and Odd-Target Reduction for High-Jump Chain Heads (`R2.H2.R3.H2.R3.H1.R3`)

For any high-jump chain head `q ∈ S` with `r = ordCompl[2] (1 + q) ∈ S` and `32 ∣ 1 + q`,
factoring `1 + q = 2 ^ ((1 + q).factorization 2) * r` gives `5 ≤ (1 + q).factorization 2`,
`Odd r`, `32 * r ≤ 1 + q`, and `31 * r ≤ q`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3.H1` into:
1. `H1`: exact dyadic jump-ratio invariants (`5 ≤ v_2(1+q)`, `Odd r`, `32 * r ≤ 1 + q`, `31 * r ≤ q`).
2. `H2`: uniform chain-head count bound intersected with these dyadic jump-ratio invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3

/-- Dyadic jump-ratio and odd-target invariants for high-jump transitions `32 ∣ 1 + q`. -/
def H1 : Prop :=
  ∀ q : ℕ, 3 ≤ ordCompl[2] (1 + q) → 32 ∣ 1 + q →
    let r := ordCompl[2] (1 + q)
    5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 32 * r ≤ 1 + q ∧ 31 * r ≤ q

/-- Uniform chain-head count bound refined with dyadic jump-ratio invariants. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧
        (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 32 * r ≤ 1 + q ∧ 31 * r ≤ q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3.H1 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h2 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  have hsub :
      S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧
        ¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ⊆
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧
        (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 32 * r ≤ 1 + q ∧ 31 * r ≤ q) := by
    intro q hq
    obtain ⟨hqS, hrS, h32, hhead⟩ := Finset.mem_filter.mp hq
    have hr3 := (Finset.mem_Icc.mp (hSsub hrS)).1
    obtain ⟨hv5, hodd, h32r, h31r⟩ := h1 q hr3 h32
    exact Finset.mem_filter.mpr ⟨hqS, hrS, h32, hhead, hv5, hodd, h32r, h31r⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hS4 hSsub hpS hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3

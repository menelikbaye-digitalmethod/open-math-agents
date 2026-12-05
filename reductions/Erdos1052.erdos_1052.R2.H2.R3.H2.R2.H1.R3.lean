import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2

/-!
# Dyadic Jump-Ratio and Odd-Target Reduction for High-Jump Exits (`R2.H2.R3.H2.R2.H1.R3`)

For every high-jump exit `q ∈ E` (`d q ∈ S`, `32 ∣ 1 + q`, `d q ∉ E`), factoring
`1 + q = 2 ^ ((1 + q).factorization 2) * d q` gives `5 ≤ (1 + q).factorization 2`,
`Odd (d q)`, `32 * d q ≤ 1 + q`, and `31 * d q ≤ q`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.H1` into:
1. `H1`: exact dyadic jump-ratio invariants (`5 ≤ v_2(1+q)`, `Odd r`, `32 * r ≤ 1 + q`, `31 * r ≤ q`).
2. `H2`: uniform exit-count bound intersected with these dyadic jump-ratio invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3

/-- Dyadic jump-ratio and odd-target invariants for high-jump transitions `32 ∣ 1 + q`. -/
def H1 : Prop :=
  ∀ q : ℕ, 3 ≤ ordCompl[2] (1 + q) → 32 ∣ 1 + q →
    let r := ordCompl[2] (1 + q)
    5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 32 * r ≤ 1 + q ∧ 31 * r ≤ q

/-- Uniform exit-count bound refined with dyadic jump-ratio invariants. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1+q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1+q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (E.filter (fun q => d q ∉ E ∧
        5 ≤ (1 + q).factorization 2 ∧ Odd (d q) ∧ 32 * d q ≤ 1 + q ∧ 31 * d q ≤ q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.H1 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h2 c hc hpow
  refine ⟨K, ?_⟩
  intro a S b u d E ha hS4 hSsub hpS hbal
  have hsub :
      E.filter (fun q => d q ∉ E) ⊆
      E.filter (fun q => d q ∉ E ∧
        5 ≤ (1 + q).factorization 2 ∧ Odd (d q) ∧ 32 * d q ≤ 1 + q ∧ 31 * d q ≤ q) := by
    intro q hq
    obtain ⟨hqE, hnotE⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, hdS, h32⟩ := Finset.mem_filter.mp hqE
    have hd3 := (Finset.mem_Icc.mp (hSsub hdS)).1
    obtain ⟨hv5, hodd, h32r, h31r⟩ := h1 q hd3 h32
    exact Finset.mem_filter.mpr ⟨hqE, hnotE, hv5, hodd, h32r, h31r⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hS4 hSsub hpS hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3

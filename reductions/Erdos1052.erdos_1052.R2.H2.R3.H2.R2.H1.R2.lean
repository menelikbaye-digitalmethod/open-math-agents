import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2

/-!
# Mod-3 Parity Lock and Lower-Bound Reduction for High-Jump Exits (`R2.H2.R3.H2.R2.H1.R2`)

For every high-jump exit `q ∈ E` (`d q ∈ S`, `32 ∣ 1 + q`, `d q ∉ E`), since `q` is prime
and `3 ≤ d q`, we have `95 ≤ q`, `q % 3 ≠ 0`, `q % 5 ≠ 0`, and whenever `d q % 3 = 1`,
`(1 + q).factorization 2` must be odd and `q % 3 = 1`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.H1` into:
1. `H1`: local lower bound and mod-3/mod-5 parity lock for prime high-jump transitions.
2. `H2`: uniform exit-count bound intersected with these local modular invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2

/-- Local lower bound and mod-3/mod-5 parity lock for prime high-jump transitions. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime →
    let r := ordCompl[2] (1 + q)
    3 ≤ r → 32 ∣ 1 + q →
    95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
      (r % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1)

/-- Uniform exit-count bound refined with local modular invariants. -/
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
        95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
        (d q % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.H1 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h2 c hc hpow
  refine ⟨K, ?_⟩
  intro a S b u d E ha hS4 hSsub hpS hbal
  have hsub :
      E.filter (fun q => d q ∉ E) ⊆
      E.filter (fun q => d q ∉ E ∧
        95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
        (d q % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1)) := by
    intro q hq
    obtain ⟨hqE, hnotE⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, hdS, h32⟩ := Finset.mem_filter.mp hqE
    have hqprime := (hpS q hqS).1
    have hd3 := (Finset.mem_Icc.mp (hSsub hdS)).1
    obtain ⟨h95, hq3, hq5, hlock⟩ := h1 q hqprime hd3 h32
    exact Finset.mem_filter.mpr ⟨hqE, hnotE, h95, hq3, hq5, hlock⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hS4 hSsub hpS hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2

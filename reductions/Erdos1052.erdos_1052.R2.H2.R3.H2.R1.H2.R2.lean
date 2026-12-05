import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1

/-!
# Sharp `128 ∣ 1 + q` and `1663 ≤ q` Threshold Reduction for `R2.H2.R3.H2.R1.H2.R2`

In the `v % 4 = 3` high-jump branch, `32 ∣ 1 + q` implies `5 ≤ v`, so `v % 4 = 3` forces
`7 ≤ v` and hence `128 ∣ 1 + q`. Moreover, any prime `r` with `r % 3 = 1` and
`r % 5 ∈ {1, 3}` satisfies `13 ≤ r`, which yields `1663 ≤ q`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.H2` into:
1. `H1`: sharp local thresholds `7 ≤ v`, `128 ∣ 1 + q`, `13 ≤ r`, and `1663 ≤ q`.
2. `H2`: uniform count bound intersected with these sharpened threshold invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2

/-- Sharp valuation and size lower bounds for `v % 4 = 3` high jumps. -/
def H1 : Prop :=
  ∀ q : ℕ,
    let r := ordCompl[2] (1 + q)
    r.Prime → 32 ∣ 1 + q → (1 + q).factorization 2 % 4 = 3 →
    r % 3 = 1 → (r % 5 = 1 ∨ r % 5 = 3) →
    7 ≤ (1 + q).factorization 2 ∧ 128 ∣ 1 + q ∧ 13 ≤ r ∧ 1663 ≤ q

/-- Uniform count bound refined with the sharpened `128 ∣ 1 + q`, `13 ≤ r`, and `1663 ≤ q` bounds. -/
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
        r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        7 ≤ (1 + q).factorization 2 ∧ 13 ≤ r ∧ 1663 ≤ q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h2 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  have hsub :
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3)) ⊆
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        7 ≤ (1 + q).factorization 2 ∧ 13 ≤ r ∧ 1663 ≤ q) := by
    intro q hq
    obtain ⟨hqS, hrS, h32, hv4, hr3, hq3, hr5⟩ := Finset.mem_filter.mp hq
    obtain ⟨hv7, h128, hr13, hq1663⟩ := h1 q (hpS _ hrS).1 h32 hv4 hr3 hr5
    exact Finset.mem_filter.mpr ⟨hqS, hrS, h128, hv4, hr3, hq3, hr5, hv7, hr13, hq1663⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hS4 hSsub hpS hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1

/-!
# Mod-7 Residue Exclusion and Lower-Bound Reduction for `R2.H2.R3.H2.R1.H1.R3`

For every prime `q` with prime odd part `r = ordCompl[2] (1 + q)`, `32 ∣ 1 + q`, `r % 3 = 1`,
and `r % 5 ∈ {1, 2}`, the smallest admissible prime `r` is `7`, forcing `q ≥ 32 * 7 - 1 = 223`.
Since `q` is prime and `q > 7`, we have `q % 7 ≠ 0`; because `2 ^ 3 ≡ 1 [MOD 7]`, writing
`1 + q = 2 ^ v * r` yields the exact mod-7 exclusion `(2 ^ (v % 3) * r) % 7 ≠ 1`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.H1` into:
1. `H1`: sharp lower bounds `7 ≤ r`, `223 ≤ q` and mod-7 exclusion `(2 ^ (v % 3) * r) % 7 ≠ 1`.
2. `H2`: uniform count bound intersected with these mod-7 and threshold invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3

/-- Sharp threshold (`7 ≤ r`, `223 ≤ q`) and mod-7 exclusion for `v % 4 = 1` high jumps. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime →
    let r := ordCompl[2] (1 + q)
    r.Prime → 32 ∣ 1 + q → r % 3 = 1 → (r % 5 = 1 ∨ r % 5 = 2) →
    7 ≤ r ∧ 223 ≤ q ∧ (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1

/-- Uniform count bound refined with the sharp lower bounds and mod-7 exclusion. -/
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
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2) ∧
        7 ≤ r ∧ 223 ≤ q ∧ (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h2 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  have hsub :
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2)) ⊆
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2) ∧
        7 ≤ r ∧ 223 ≤ q ∧ (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1) := by
    intro q hq
    obtain ⟨hqS, hrS, h32, hv4, hr3, hq3, hr5⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr7, hq223, hmod7⟩ := h1 q (hpS q hqS).1 (hpS _ hrS).1 h32 hr3 hr5
    exact Finset.mem_filter.mpr ⟨hqS, hrS, h32, hv4, hr3, hq3, hr5, hr7, hq223, hmod7⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hS4 hSsub hpS hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3

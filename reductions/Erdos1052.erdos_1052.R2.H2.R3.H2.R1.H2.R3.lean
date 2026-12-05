import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1

/-!
# Simultaneous Mod-7 and Mod-17 Residue Exclusion for `R2.H2.R3.H2.R1.H2.R3`

In the `v % 4 = 3` high-jump branch, every prime `q` satisfies `1663 ≤ q`, so `q % 7 ≠ 0`
and `q % 17 ≠ 0`. Using the multiplicative orders `2 ^ 3 ≡ 1 [MOD 7]` and `2 ^ 8 ≡ 1 [MOD 17]`,
factoring `1 + q = 2 ^ v * r` yields simultaneous modular exclusions modulo `7` and `17`:
`(2 ^ (v % 3) * r) % 7 ≠ 1` and `(2 ^ (v % 8) * r) % 17 ≠ 1`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.H2` into:
1. `H1`: simultaneous mod-7 and mod-17 residue exclusions for `v % 4 = 3` high jumps.
2. `H2`: uniform count bound intersected with these simultaneous modular exclusions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3

/-- Simultaneous mod-7 and mod-17 residue exclusions for `v % 4 = 3` high-jump primes. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime →
    let r := ordCompl[2] (1 + q)
    r.Prime → 32 ∣ 1 + q → (1 + q).factorization 2 % 4 = 3 →
    r % 3 = 1 → (r % 5 = 1 ∨ r % 5 = 3) →
    (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1

/-- Uniform count bound refined with simultaneous mod-7 and mod-17 exclusions. -/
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
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1)).card ≤ K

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
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1) := by
    intro q hq
    obtain ⟨hqS, hrS, h32, hv4, hr3, hq3, hr5⟩ := Finset.mem_filter.mp hq
    obtain ⟨hm7, hm17⟩ := h1 q (hpS q hqS).1 (hpS _ hrS).1 h32 hv4 hr3 hr5
    exact Finset.mem_filter.mpr ⟨hqS, hrS, h32, hv4, hr3, hq3, hr5, hm7, hm17⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hS4 hSsub hpS hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3

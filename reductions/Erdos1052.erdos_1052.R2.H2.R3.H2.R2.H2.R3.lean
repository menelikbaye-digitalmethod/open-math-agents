import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2

/-!
# Mod-31 Nonzero-Shift Residue Exclusion for Internal High Jumps (`R2.H2.R3.H2.R2.H2.R3`)

For every internal high jump `q ∈ E` (`d q ∈ E`) whose exponent `v = (1 + q).factorization 2`
is not divisible by `5`, double-step descent forces `2883 ≤ q`, so the prime `q` exceeds `31`
(`q % 31 ≠ 0`). Because `2 ^ 5 = 32 ≡ 1 [MOD 31]`, writing `1 + q = 2 ^ v * d q` yields
`1 ≤ v % 5 ∧ v % 5 ≤ 4` and the exact mod-31 exclusion `(2 ^ (v % 5) * d q) % 31 ≠ 1`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.H2` into:
1. `H1`: mod-31 shift range `1 ≤ v % 5 ≤ 4` and residue exclusion `(2 ^ (v % 5) * d q) % 31 ≠ 1`.
2. `H2`: uniform internal-jump count bound intersected with this mod-31 exclusion.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3

/-- Mod-31 nonzero-shift residue exclusion for internal high jumps with `¬ 5 ∣ v_2(1 + q)`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime →
    let d := fun x : ℕ => ordCompl[2] (1 + x)
    3 ≤ d (d q) → 32 ∣ 1 + q → 32 ∣ 1 + d q → ¬ 5 ∣ (1 + q).factorization 2 →
    1 ≤ (1 + q).factorization 2 % 5 ∧ (1 + q).factorization 2 % 5 ≤ 4 ∧
      (2 ^ ((1 + q).factorization 2 % 5) * d q) % 31 ≠ 1

/-- Uniform internal-jump count bound refined with mod-31 residue exclusion. -/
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
      (E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2 ∧
        1 ≤ (1 + q).factorization 2 % 5 ∧ (1 + q).factorization 2 % 5 ≤ 4 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * d q) % 31 ≠ 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h2 c hc hpow
  refine ⟨K, ?_⟩
  intro a S b u d E ha hS4 hSsub hpS hbal
  have hsub :
      E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2) ⊆
      E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2 ∧
        1 ≤ (1 + q).factorization 2 % 5 ∧ (1 + q).factorization 2 % 5 ≤ 4 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * d q) % 31 ≠ 1) := by
    intro q hq
    obtain ⟨hqE, hdE, hnd5⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, _, h32q⟩ := Finset.mem_filter.mp hqE
    obtain ⟨_, hddS, h32d⟩ := Finset.mem_filter.mp hdE
    have hdd3 := (Finset.mem_Icc.mp (hSsub hddS)).1
    obtain ⟨hlo, hhi, hmod31⟩ := h1 q (hpS q hqS).1 hdd3 h32q h32d hnd5
    exact Finset.mem_filter.mpr ⟨hqE, hdE, hnd5, hlo, hhi, hmod31⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hS4 hSsub hpS hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3

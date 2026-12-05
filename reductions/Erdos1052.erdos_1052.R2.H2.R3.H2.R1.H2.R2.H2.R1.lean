import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2
import Mathlib

/-!
H1 is our general modular obstruction for prime q and a smaller modulus
m with a supplied period 2^t=1 modulo m. H2 retains the count with two
additional exclusions: modulo 19 with period 18 and modulo 23 with period
11. The parent threshold q>=1663 makes both moduli smaller than q.
Applying H1 twice proves that neither restriction removes an eligible prime.
The general lemma proof is reused from our distinct mod-11/mod-13 branch.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ q m t : ℕ, q.Prime → 1 < m → m < q → Nat.ModEq m (2 ^ t) 1 →
    (2 ^ ((1 + q).factorization 2 % t) * ordCompl[2] (1 + q)) % m ≠ 1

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
        7 ≤ (1 + q).factorization 2 ∧ 13 ≤ r ∧ 1663 ≤ q ∧
        (2 ^ ((1 + q).factorization 2 % 18) * r) % 19 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 11) * r) % 23 ≠ 1)).card ≤ K

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2.H2 := by
  intro hmod hcore c hc hpower
  obtain ⟨K, hK⟩ := hcore c hc hpower
  refine ⟨K, fun a S ha hsize hinter hsupport hbalance => ?_⟩
  have hsub :
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        7 ≤ (1 + q).factorization 2 ∧ 13 ≤ r ∧ 1663 ≤ q) ⊆
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        7 ≤ (1 + q).factorization 2 ∧ 13 ≤ r ∧ 1663 ≤ q ∧
        (2 ^ ((1 + q).factorization 2 % 18) * r) % 19 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 11) * r) % 23 ≠ 1) := by
    intro q hq
    obtain ⟨hqS, hrS, h128, hv4, hr3, hq3, hr5, hv7, hr13, hq1663⟩ := Finset.mem_filter.mp hq
    have h19 := hmod q 19 18 (hsupport q hqS).1 (by omega) (by omega) (by decide)
    have h23 := hmod q 23 11 (hsupport q hqS).1 (by omega) (by omega) (by decide)
    exact Finset.mem_filter.mpr
      ⟨hqS, hrS, h128, hv4, hr3, hq3, hr5, hv7, hr13, hq1663, h19, h23⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hsize hinter hsupport hbalance)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R1

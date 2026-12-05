import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3
import Mathlib

/-!
H1 is the mod-11 obstruction for high-jump primes: if 32 divides 1+q,
then q exceeds 11 and cannot be divisible by 11. Writing 1+q=2^v*r
and using 2^10=1 modulo 11 excludes (2^(v mod 10)*r) mod 11 = 1.
H2 retains the count bound with this extra residue restriction. H1
shows that intersecting with the restriction loses no eligible prime.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 32 ∣ 1 + q →
    (2 ^ ((1 + q).factorization 2 % 10) * ordCompl[2] (1 + q)) % 11 ≠ 1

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
        (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1)).card ≤ K

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3.H2 := by
  intro h11 hcore c hc hpower
  obtain ⟨K, hK⟩ := hcore c hc hpower
  refine ⟨K, fun a S ha hsize hinter hsupport hbalance => ?_⟩
  have hsub :
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1) ⊆
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1) := by
    intro q hq
    obtain ⟨hqS, hrS, h32, hv4, hr3, hq3, hr5, hm7, hm17⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr
      ⟨hqS, hrS, h32, hv4, hr3, hq3, hr5, hm7, hm17, h11 q (hsupport q hqS).1 h32⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hsize hinter hsupport hbalance)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3_H2_R1

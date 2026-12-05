import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3
import Mathlib

/-!
H1 is a general residue obstruction. For prime q and 1<m<q, any power
period 2^t=1 modulo m lets us reduce the exponent in 1+q=2^v*r modulo t.
The resulting product cannot be 1 modulo m, since that would force m
to divide q. H2 retains the count with the exclusions at (m,t)=(11,10)
and (13,12). Both periods are verified and q>=223 makes both applicable.
H1 proves that imposing the two extra restrictions loses no eligible prime.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R1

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
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2) ∧
        7 ≤ r ∧ 223 ≤ q ∧ (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 12) * r) % 13 ≠ 1)).card ≤ K

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3.H2 := by
  intro hmod hcore c hc hpower
  obtain ⟨K, hK⟩ := hcore c hc hpower
  refine ⟨K, fun a S ha hsize hinter hsupport hbalance => ?_⟩
  have hsub :
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2) ∧
        7 ≤ r ∧ 223 ≤ q ∧ (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1) ⊆
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2) ∧
        7 ≤ r ∧ 223 ≤ q ∧ (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 12) * r) % 13 ≠ 1) := by
    intro q hq
    obtain ⟨hqS, hrS, h32, hv4, hr3, hq3, hr5, hr7, hq223, hm7⟩ := Finset.mem_filter.mp hq
    have h11 := hmod q 11 10 (hsupport q hqS).1 (by omega) (by omega) (by decide)
    have h13 := hmod q 13 12 (hsupport q hqS).1 (by omega) (by omega) (by decide)
    exact Finset.mem_filter.mpr
      ⟨hqS, hrS, h32, hv4, hr3, hq3, hr5, hr7, hq223, hm7, h11, h13⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hsize hinter hsupport hbalance)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R1

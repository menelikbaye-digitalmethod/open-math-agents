import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3
import Mathlib

/-!
H1 is the general modular obstruction for a prime q and a smaller modulus
with a supplied period of 2. H2 retains the high-jump exit-count bound with
additional exclusions modulo 17 and 31. The existing jump-ratio bound and
the fact that the odd target belongs to S make both moduli smaller than q.
Main applies H1 with periods eight and five; neither exclusion removes an
eligible prime. The general lemma proof is reused with credit.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R1

def H1 : Prop :=
  ∀ q m t : ℕ, q.Prime → 1 < m → m < q → Nat.ModEq m (2 ^ t) 1 →
    (2 ^ ((1 + q).factorization 2 % t) * ordCompl[2] (1 + q)) % m ≠ 1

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
        5 ≤ (1 + q).factorization 2 ∧ Odd (d q) ∧ 32 * d q ≤ 1 + q ∧ 31 * d q ≤ q ∧
        (2 ^ ((1 + q).factorization 2 % 8) * d q) % 17 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * d q) % 31 ≠ 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3.H2 := by
  intro hmod hcore c hc hpower
  obtain ⟨K, hK⟩ := hcore c hc hpower
  refine ⟨K, ?_⟩
  intro a S b u d E ha hsize hinter hsupport hbalance
  have hsub :
      E.filter (fun q => d q ∉ E ∧
        5 ≤ (1 + q).factorization 2 ∧ Odd (d q) ∧ 32 * d q ≤ 1 + q ∧ 31 * d q ≤ q) ⊆
      E.filter (fun q => d q ∉ E ∧
        5 ≤ (1 + q).factorization 2 ∧ Odd (d q) ∧ 32 * d q ≤ 1 + q ∧ 31 * d q ≤ q ∧
        (2 ^ ((1 + q).factorization 2 % 8) * d q) % 17 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * d q) % 31 ≠ 1) := by
    intro q hq
    obtain ⟨hqE, hnotE, hv5, hodd, h32r, h31r⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, hdS, h32⟩ := Finset.mem_filter.mp hqE
    have hd3 : 3 ≤ d q := (Finset.mem_Icc.mp (hinter hdS)).1
    have h17 := hmod q 17 8 (hsupport q hqS).1 (by omega) (by omega) (by decide)
    have h31 := hmod q 31 5 (hsupport q hqS).1 (by omega) (by omega) (by decide)
    exact Finset.mem_filter.mpr ⟨hqE, hnotE, hv5, hodd, h32r, h31r, h17, h31⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hsize hinter hsupport hbalance)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R1

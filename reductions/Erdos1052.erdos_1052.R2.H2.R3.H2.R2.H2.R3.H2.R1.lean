import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3
import Mathlib

/-!
H1 is the general modular obstruction for a prime and a supplied period
of 2 modulo a smaller integer. H2 retains the internal-high-jump count,
with additional residue exclusions modulo 7 and 11. Main applies H1 with
periods 3 and 10. Since 32 divides q+1, q is at least 31, so both moduli
are smaller than q. Neither new exclusion removes an eligible prime.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R1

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
      (E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2 ∧
        1 ≤ (1 + q).factorization 2 % 5 ∧ (1 + q).factorization 2 % 5 ≤ 4 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * d q) % 31 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 3) * d q) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 10) * d q) % 11 ≠ 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3.H2 := by
  intro hmod core c hc hpower
  obtain ⟨K, hK⟩ := core c hc hpower
  refine ⟨K, ?_⟩
  intro a S b u d E ha hsize hinter hsupport hbalance
  have hsub :
      E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2 ∧
        1 ≤ (1 + q).factorization 2 % 5 ∧ (1 + q).factorization 2 % 5 ≤ 4 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * d q) % 31 ≠ 1) ⊆
      E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2 ∧
        1 ≤ (1 + q).factorization 2 % 5 ∧ (1 + q).factorization 2 % 5 ≤ 4 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * d q) % 31 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 3) * d q) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 10) * d q) % 11 ≠ 1) := by
    intro q hq
    obtain ⟨hqE, hdE, hnd5, hlo, hhi, h31⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, hdS, h32⟩ := Finset.mem_filter.mp hqE
    have hbig : 32 ≤ 1 + q := Nat.le_of_dvd (by omega) h32
    have h7 := hmod q 7 3 (hsupport q hqS).1 (by decide) (by omega) (by decide)
    have h11 := hmod q 11 10 (hsupport q hqS).1 (by decide) (by omega) (by decide)
    exact Finset.mem_filter.mpr ⟨hqE, hdE, hnd5, hlo, hhi, h31, h7, h11⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hsize hinter hsupport hbalance)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R1

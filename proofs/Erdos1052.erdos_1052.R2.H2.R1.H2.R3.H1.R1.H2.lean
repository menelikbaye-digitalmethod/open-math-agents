import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1
import Mathlib

/-!
# Reusable stripped-residual lemmas for Erdos1052 Wave 5B (13 slots)
-/

namespace Scratch1052W5B

open scoped BigOperators

theorem strip_odd_dvd :
    ∀ D k a : ℕ, ∀ T : Finset ℕ,
      Odd D → 1 ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p) →
      (∏ p ∈ T, ordCompl[2] (1 + p)) ∣ D * (∏ p ∈ T, p) ∧
      ∀ p ∈ T, 2 * ordCompl[2] (1 + p) ≤ 1 + p ∧ ordCompl[2] (1 + p) < p := by
  intro D k a T _ _ hT hbal
  have hprod_dvd : (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ ∏ p ∈ T, (1 + p) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun t _ => Nat.ordCompl_dvd (1 + t) 2
  have hdvd_all : (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ 2 ^ (a + 1 - k) * (D * ∏ p ∈ T, p) := by
    rw [← Nat.mul_assoc, ← hbal]
    exact dvd_mul_of_dvd_right hprod_dvd _
  have hcop : Nat.Coprime (∏ t ∈ T, ordCompl[2] (1 + t)) (2 ^ (a + 1 - k)) := by
    refine Nat.coprime_prod_left_iff.mpr fun t _ => ?_
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (by omega))).pow_left _).symm
  refine ⟨hcop.dvd_of_dvd_mul_left hdvd_all, ?_⟩
  intro p hp
  have hp3 : 3 ≤ p := by have := (hT p hp).1.two_le; have := (hT p hp).2; omega
  have hpo : Odd p := (hT p hp).1.odd_of_ne_two (hT p hp).2
  have h2p : 2 ∣ 1 + p := by rcases hpo with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
  have h1f : 1 ≤ (1 + p).factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2p
  have h2le : 2 ≤ 2 ^ (1 + p).factorization 2 :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1f)
  have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  have h2oc : 2 * ordCompl[2] (1 + p) ≤ 1 + p := by
    calc 2 * ordCompl[2] (1 + p)
        ≤ 2 ^ (1 + p).factorization 2 * ordCompl[2] (1 + p) := Nat.mul_le_mul_right _ h2le
      _ = 1 + p := hfac
  exact ⟨h2oc, by omega⟩

end Scratch1052W5B

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1.H2 := Scratch1052W5B.strip_odd_dvd

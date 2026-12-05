import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R2
import Mathlib

/-!
# Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R2.H2

Shortened from the previously accepted proof by removing declarations it does not use.
-/

namespace Scratch1052W5A

open scoped BigOperators

theorem bal_odd_part_dvd :
    ∀ c : ℕ, Odd c → ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (∏ t ∈ S, ordCompl[2] (1 + t)) ∣ c * ∏ s ∈ S, s ∧
      ∀ t ∈ S, 2 * ordCompl[2] (1 + t) ≤ 1 + t ∧ ordCompl[2] (1 + t) < t := by
  intro c hc a S b u _ hsub hS hbal
  have hprod_dvd : (∏ t ∈ S, ordCompl[2] (1 + t)) ∣ ∏ q ∈ S, (1 + q) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun t _ => Nat.ordCompl_dvd (1 + t) 2
  have hdvd_all : (∏ t ∈ S, ordCompl[2] (1 + t)) ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have hrhs : (2 * b) * ∏ s ∈ S, s = 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
      dsimp only [b]; rw [pow_succ]; ring
    rw [← hrhs, ← hbal]
    exact dvd_mul_of_dvd_right hprod_dvd u
  have hcop : Nat.Coprime (∏ t ∈ S, ordCompl[2] (1 + t)) (2 ^ (a + 1)) := by
    refine Nat.coprime_prod_left_iff.mpr fun t _ => ?_
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (by omega))).pow_left _).symm
  refine ⟨hcop.dvd_of_dvd_mul_left hdvd_all, ?_⟩
  intro t ht
  have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hsub ht)).1
  have htodd : Odd t := (hS t ht).1.odd_of_ne_two (by omega)
  have h2t : 2 ∣ 1 + t := by rcases htodd with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have h1fac : 1 ≤ (1 + t).factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2t
  have h2le : 2 ≤ 2 ^ (1 + t).factorization 2 :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1fac)
  have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
  have h2oc : 2 * ordCompl[2] (1 + t) ≤ 1 + t := by
    calc 2 * ordCompl[2] (1 + t)
        ≤ 2 ^ (1 + t).factorization 2 * ordCompl[2] (1 + t) := Nat.mul_le_mul_right _ h2le
      _ = 1 + t := hfac
  exact ⟨h2oc, by omega⟩

end Scratch1052W5A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R2.H2 := Scratch1052W5A.bal_odd_part_dvd

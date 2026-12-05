import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3
import Mathlib

/-!
# Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R3.H2

Shortened from the previously accepted proof by removing declarations it does not use.
-/

namespace Scratch1052R3H2

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

theorem r3_h2 :
    ∀ c : ℕ, Odd c → ∀ Y : ℕ, c ≤ Y → ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
      ∀ T : Finset ℕ, T ⊆ S →
        (∀ t ∈ T, ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
        (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ ∏ s ∈ S.filter (fun s => Y < s), s := by
  intro c hc Y hY a S b u _ hS hbal T hTS hTrough
  have hprod_dvd : (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ ∏ q ∈ S, (1 + q) :=
    dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ fun t _ => Nat.ordCompl_dvd (1 + t) 2)
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q) hTS)
  have hdvd_all : (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ 2 * b * (∏ q ∈ S, q) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right hprod_dvd u
  have hsplit : (∏ s ∈ S.filter (fun s => ¬ Y < s), s) * (∏ s ∈ S.filter (fun s => Y < s), s) =
      ∏ q ∈ S, q := by
    have := Finset.prod_filter_mul_prod_filter_not S (fun s => Y < s) (fun s => s)
    rw [mul_comm] at this
    exact this
  rw [← hsplit, ← Nat.mul_assoc] at hdvd_all
  have hcop_single : ∀ t ∈ T, ∀ m : ℕ, (∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p ≤ Y) →
      Nat.Coprime (ordCompl[2] (1 + t)) m := by
    intro t ht m hm
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    let p := (Nat.gcd (ordCompl[2] (1 + t)) m).minFac
    have hpP : p.Prime := Nat.minFac_prime hg
    have hp_oc : p ∣ ordCompl[2] (1 + t) := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hp_m : p ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hp_1t : p ∣ 1 + t := dvd_trans hp_oc (Nat.ordCompl_dvd (1 + t) 2)
    have hnot2 : ¬ 2 ∣ ordCompl[2] (1 + t) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have hp_ne2 : p ≠ 2 := fun h => hnot2 (h ▸ hp_oc)
    have hp3 : 3 ≤ p := by have := hpP.two_le; omega
    have hpY : p ≤ Y := (hm p hpP hp_m).resolve_left hp_ne2
    exact hTrough t ht ⟨p, Finset.mem_Icc.mpr ⟨hp3, hpY⟩, hpP, hp_1t⟩
  have hcop_left : Nat.Coprime (∏ t ∈ T, ordCompl[2] (1 + t))
      (2 * b * ∏ s ∈ S.filter (fun s => ¬ Y < s), s) := by
    refine Nat.coprime_prod_left_iff.mpr fun t ht => hcop_single t ht _ ?_
    intro p hpP hpdvd
    rcases hpP.dvd_mul.mp hpdvd with h2b | hSsmall
    · rcases hpP.dvd_mul.mp h2b with h2 | hb
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpP Nat.prime_two).mp h2)
      · rcases hpP.dvd_mul.mp hb with h2a | hpc
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpP Nat.prime_two).mp (hpP.dvd_of_dvd_pow h2a))
        · exact Or.inr (le_trans (Nat.le_of_dvd hc.pos hpc) hY)
    · obtain ⟨s, hs, hps⟩ := (hpP.prime.dvd_finsetProd_iff _).mp hSsmall
      obtain ⟨hsS, hsle⟩ := Finset.mem_filter.mp hs
      have hEq : p = s := (Nat.prime_dvd_prime_iff_eq hpP (hS s hsS).1).mp hps
      exact Or.inr (by omega)
  exact hcop_left.dvd_of_dvd_mul_left hdvd_all

end Scratch1052R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3.H2 := Scratch1052R3H2.r3_h2

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1
import Mathlib
-- Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R1.H1: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace Scratch1052R3H2

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

private lemma odd_prime_factor_of_ordCompl_ne_one {t Y : ℕ}
    (hoc : ordCompl[2] (1 + t) ≠ 1)
    (hrough : ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) :
    let v := (ordCompl[2] (1 + t)).minFac
    v.Prime ∧ 3 ≤ v ∧ Y < v ∧ v ∣ ordCompl[2] (1 + t) ∧ v ∣ 1 + t := by
  intro v
  have hvP : v.Prime := Nat.minFac_prime hoc
  have hv_oc : v ∣ ordCompl[2] (1 + t) := Nat.minFac_dvd _
  have hv_1t : v ∣ 1 + t := dvd_trans hv_oc (Nat.ordCompl_dvd (1 + t) 2)
  have hnot2 : ¬ 2 ∣ ordCompl[2] (1 + t) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hv_ne2 : v ≠ 2 := fun h => hnot2 (h ▸ hv_oc)
  have hv3 : 3 ≤ v := by have := hvP.two_le; omega
  have hvY : Y < v := by
    by_contra hle
    push Not at hle
    exact hrough ⟨v, Finset.mem_Icc.mpr ⟨hv3, hle⟩, hvP, hv_1t⟩
  exact ⟨hvP, hv3, hvY, hv_oc, hv_1t⟩

private lemma prime_dvd_support_of_gt {c a q p : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hq : q ∈ S) (hp : p.Prime) (hgt : max 2 c < p)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ x ∈ (2 ^ a * c).primeFactors, (1 + x ^ (2 ^ a * c).factorization x)) *
      (∏ s ∈ S, (1 + s)) = 2 * (2 ^ a * c) * (∏ s ∈ S, s))
    (hdvd : p ∣ 1 + q) : p ∈ S := by
  have hprod : p ∣ ∏ s ∈ S, (1 + s) := dvd_trans hdvd (Finset.dvd_prod_of_mem _ hq)
  have hlhs : p ∣ 2 * (2 ^ a * c) * (∏ s ∈ S, s) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right hprod _
  have hp2 : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by decide) h; omega
  have hp2a : ¬ p ∣ 2 ^ a := fun h => hp2 (hp.dvd_of_dvd_pow h)
  have hpc : ¬ p ∣ c := fun h => by
    have := Nat.le_of_dvd hc.pos h; omega
  have hp2ac : ¬ p ∣ 2 ^ a * c := fun h => by
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hp2a h1
    · exact hpc h2
  have hp2b : ¬ p ∣ 2 * (2 ^ a * c) := fun h => by
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hp2 h1
    · exact hp2ac h2
  have hSprod : p ∣ ∏ s ∈ S, s := (hp.dvd_mul.mp hlhs).resolve_left hp2b
  obtain ⟨s, hs, hps⟩ := (hp.prime.dvd_finsetProd_iff _).mp hSprod
  have hEq : p = s := (Nat.prime_dvd_prime_iff_eq hp (hS s hs).1).mp hps
  rwa [hEq]

theorem r1_h1 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ Y : ℕ, c ≤ Y → ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
        ∀ t ∈ S, ordCompl[2] (1 + t) ≠ 1 →
          (¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
          ∃ v ∈ S, Y < v ∧ v ∣ 1 + t ∧ 2 * v ≤ 1 + t := by
  intro c hc _ Y hY a S b u _ hsub hS hbal t ht hoc hrough
  obtain ⟨hvP, hv3, hvY, _, hv1t⟩ := odd_prime_factor_of_ordCompl_ne_one hoc hrough
  have hvS : (ordCompl[2] (1 + t)).minFac ∈ S :=
    prime_dvd_support_of_gt hc ht hvP (by omega) hS hbal hv1t
  have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hsub ht)).1
  have htodd : Odd t := (hS t ht).1.odd_of_ne_two (by omega)
  have h2t : 2 ∣ 1 + t := by rcases htodd with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime 2 (ordCompl[2] (1 + t)).minFac :=
    (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hvP).mp h; omega
  have h2v : 2 * (ordCompl[2] (1 + t)).minFac ∣ 1 + t := hcop.mul_dvd_of_dvd_of_dvd h2t hv1t
  exact ⟨_, hvS, hvY, hv1t, Nat.le_of_dvd (by omega) h2v⟩

end Scratch1052R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1.H1 := Scratch1052R3H2.r1_h1

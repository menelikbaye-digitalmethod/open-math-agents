import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3
import Mathlib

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

theorem r3_h1 :
    ∀ c : ℕ, ∀ Y : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      ∀ t ∈ S, ordCompl[2] (1 + t) ≠ 1 →
        (¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
        1 ≤ (1 + t).factorization 2 ∧ Y < ordCompl[2] (1 + t) ∧
          Odd (ordCompl[2] (1 + t)) ∧
          2 ^ (1 + t).factorization 2 * ordCompl[2] (1 + t) = 1 + t := by
  intro c Y a S b u hsub hS t ht hoc hrough
  obtain ⟨_, _, hvY, hv_oc, _⟩ := odd_prime_factor_of_ordCompl_ne_one hoc hrough
  have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hsub ht)).1
  have htodd : Odd t := (hS t ht).1.odd_of_ne_two (by omega)
  have h2t : 2 ∣ 1 + t := by rcases htodd with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have h1fac : 1 ≤ (1 + t).factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2t
  have hpos : 0 < ordCompl[2] (1 + t) := Nat.ordCompl_pos 2 (by omega)
  have hle : (ordCompl[2] (1 + t)).minFac ≤ ordCompl[2] (1 + t) := Nat.le_of_dvd hpos hv_oc
  have hnot2 : ¬ 2 ∣ ordCompl[2] (1 + t) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hodd : Odd (ordCompl[2] (1 + t)) := Nat.odd_iff.mpr (by omega)
  exact ⟨h1fac, lt_of_lt_of_le hvY hle, hodd, Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2⟩

end Scratch1052R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3.H1 := Scratch1052R3H2.r3_h1

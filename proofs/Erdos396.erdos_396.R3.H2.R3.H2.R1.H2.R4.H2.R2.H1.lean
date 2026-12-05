import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R2
import Mathlib

open Finset

namespace OMAR3VsubAux

theorem facsum (p K : ℕ) [Fact p.Prime] :
    padicValNat p K.factorial = ∑ i ∈ range K, padicValNat p (i + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero K), ih, sum_range_succ]
    ring

theorem vsub (p N j : ℕ) [Fact p.Prime] (hj0 : j ≠ 0) (hjN : j < N)
    (h : padicValNat p j < padicValNat p N) : padicValNat p (N - j) = padicValNat p j := by
  have hN0 : N ≠ 0 := by omega
  have hNj : N - j ≠ 0 := by omega
  have hj : p ^ padicValNat p j ∣ j := pow_padicValNat_dvd
  have hj' : ¬ p ^ (padicValNat p j + 1) ∣ j := pow_succ_padicValNat_not_dvd hj0
  have hN : p ^ (padicValNat p j + 1) ∣ N := (padicValNat_dvd_iff_le hN0).mpr h
  have hd : p ^ padicValNat p j ∣ N - j :=
    Nat.dvd_sub ((pow_dvd_pow p (Nat.le_succ _)).trans hN) hj
  have hnd : ¬ p ^ (padicValNat p j + 1) ∣ N - j := by
    intro hc
    have := Nat.dvd_sub hN hc
    rw [show N - (N - j) = j by omega] at this
    exact hj' this
  apply le_antisymm
  · by_contra hc
    push_neg at hc
    exact hnd ((padicValNat_dvd_iff_le hNj).mpr hc)
  · exact (padicValNat_dvd_iff_le hNj).mp hd

end OMAR3VsubAux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R2.H1 := by
  intro K n p hp hpK hKn hdiv
  haveI := Fact.mk hp
  have hN0 : n + 1 ≠ 0 := by omega
  have hfac := OMAR3VsubAux.facsum p K
  have hvN : padicValNat p K.factorial ≤ padicValNat p (n + 1) :=
    (padicValNat_dvd_iff_le hN0).mp (pow_padicValNat_dvd.trans hdiv)
  have hterm : ∀ i ∈ range K, padicValNat p (i + 1) < padicValNat p (n + 1) →
      padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi h
    rw [mem_range] at hi
    rw [show n - i = n + 1 - (i + 1) by omega]
    exact OMAR3VsubAux.vsub p (n + 1) (i + 1) (by omega) (by omega) h
  rw [Nat.factorization_def _ hp, hfac]
  have hp1 := hp.one_lt
  split_ifs with hK
  · have hpN : p ∣ n + 1 := (Nat.dvd_factorial hp.pos hpK).trans hdiv
    have hpos : 1 ≤ padicValNat p (n + 1) := one_le_padicValNat_of_dvd (by omega) hpN
    have ha : p - 1 ∈ range K := by rw [mem_range]; omega
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
    have hrest : ∑ x ∈ (range K).erase (p - 1), padicValNat p (n - x) =
        ∑ x ∈ (range K).erase (p - 1), padicValNat p (x + 1) := by
      apply sum_congr rfl
      intro i hi
      rw [mem_erase] at hi
      have hi2 := hi.2
      rw [mem_range] at hi2
      have h0 : padicValNat p (i + 1) = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        intro hd
        obtain ⟨c, hc⟩ := hd
        rcases c with _ | _ | c
        · omega
        · omega
        · nlinarith
      apply hterm i hi.2
      omega
    rw [hrest, Nat.factorization_def _ hp]
    have hc := Nat.div_mul_cancel hpN
    have hc2 : 2 ≤ (n + 1) / p := by
      by_contra hcc
      have : (n + 1) / p ≤ 1 := by omega
      nlinarith
    generalize (n + 1) / p = c at hc hc2 ⊢
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have e1 : n - (p - 1) = p * c' := by
      have : (c' + 1) * p = p * c' + p := by ring
      omega
    rw [e1, Nat.add_sub_cancel, padicValNat.mul (by omega) (by omega), padicValNat.self hp1,
      show p - 1 + 1 = p by omega, padicValNat.self hp1]
    omega
  · rw [add_zero]
    apply sum_congr rfl
    intro i hi
    apply hterm i hi
    have hlt : padicValNat p (i + 1) < padicValNat p K.factorial := by
      rw [hfac]
      rw [mem_range] at hi
      by_cases hip : i = p - 1
      · subst hip
        have h2 : 1 ≤ padicValNat p (2 * p - 1 + 1) := by
          rw [show 2 * p - 1 + 1 = 2 * p by omega]
          exact one_le_padicValNat_of_dvd (by omega) (dvd_mul_left p 2)
        calc padicValNat p (p - 1 + 1) < padicValNat p (p - 1 + 1) + padicValNat p (2 * p - 1 + 1) := by omega
          _ = ∑ x ∈ {p - 1, 2 * p - 1}, padicValNat p (x + 1) := by rw [sum_pair (show p - 1 ≠ 2 * p - 1 by omega)]
          _ ≤ ∑ x ∈ range K, padicValNat p (x + 1) := by
            apply sum_le_sum_of_subset
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rw [mem_range]; omega
      · have h2 : padicValNat p (p - 1 + 1) = 1 := by
          rw [show p - 1 + 1 = p by omega]; exact padicValNat.self hp1
        calc padicValNat p (i + 1) < padicValNat p (i + 1) + padicValNat p (p - 1 + 1) := by omega
          _ = ∑ x ∈ {i, p - 1}, padicValNat p (x + 1) := by rw [sum_pair hip]
          _ ≤ ∑ x ∈ range K, padicValNat p (x + 1) := by
            apply sum_le_sum_of_subset
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rw [mem_range]; omega
    omega

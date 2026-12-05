import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1
import Mathlib

namespace E396P52826H1
open Finset

lemma centralBinom_step_val {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (m + 1).factorization p + (m + 1).centralBinom.factorization p =
      (2 * m + 1).factorization p + m.centralBinom.factorization p := by
  have hcb : (m + 1) * (m + 1).centralBinom = 2 * (2 * m + 1) * m.centralBinom := by
    linarith [Nat.succ_mul_centralBinom_succ m]
  have h1 : m + 1 ≠ 0 := by omega
  have h2 : (m + 1).centralBinom ≠ 0 := Nat.centralBinom_ne_zero _
  have h3 : 2 * (2 * m + 1) ≠ 0 := by omega
  have h4 : m.centralBinom ≠ 0 := Nat.centralBinom_ne_zero _
  have hf := congrArg (fun x => x.factorization p) hcb
  rw [Nat.factorization_mul h1 h2, Nat.factorization_mul h3 h4,
    Nat.factorization_mul (by decide : 2 ≠ 0) (by omega : 2 * m + 1 ≠ 0),
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp2, zero_add] at hf
  exact hf

lemma not_dvd_other {a L p i j : ℕ} (h2L : 2 * L < p) (hi : i < L) (hj : j < L)
    (hij : i ≠ j) (hdvd : p ∣ a + i + 1) : ¬ p ∣ a + j + 1 := by
  intro hdj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hsub : p ∣ (a + j + 1) - (a + i + 1) := Nat.dvd_sub hdj hdvd
    have hpos : 0 < (a + j + 1) - (a + i + 1) := by omega
    have hle := Nat.le_of_dvd hpos hsub
    omega
  · have hsub : p ∣ (a + i + 1) - (a + j + 1) := Nat.dvd_sub hdvd hdj
    have hpos : 0 < (a + i + 1) - (a + j + 1) := by omega
    have hle := Nat.le_of_dvd hpos hsub
    omega

lemma not_dvd_odd_step {a L p i j : ℕ} (h2L : 2 * L < p) (hi : i < L) (hj : j < L)
    (hdvd : p ∣ a + i + 1) : ¬ p ∣ 2 * (a + j) + 1 := by
  intro hdj
  have h2i : p ∣ 2 * (a + i + 1) := dvd_mul_of_dvd_right hdvd 2
  by_cases hle : i < j
  · have hsub : p ∣ (2 * (a + j) + 1) - 2 * (a + i + 1) := Nat.dvd_sub hdj h2i
    have hpos : 0 < (2 * (a + j) + 1) - 2 * (a + i + 1) := by omega
    have hle_p := Nat.le_of_dvd hpos hsub
    omega
  · have hsub : p ∣ 2 * (a + i + 1) - (2 * (a + j) + 1) := Nat.dvd_sub h2i hdj
    have hpos : 0 < 2 * (a + i + 1) - (2 * (a + j) + 1) := by omega
    have hle_p := Nat.le_of_dvd hpos hsub
    omega

lemma prefix_centralBinom_eq {a L p i₀ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h2L : 2 * L < p)
    (hi₀ : i₀ < L) (hdvd : p ∣ a + i₀ + 1) :
    ∀ k ≤ i₀, (a + k).centralBinom.factorization p = a.centralBinom.factorization p := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < L := by omega
    have hk_ne : i₀ ≠ k := by omega
    have hf1 : (a + k + 1).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_other h2L hi₀ hk_lt hk_ne hdvd)
    have hf2 : (2 * (a + k) + 1).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_odd_step h2L hi₀ hk_lt hdvd)
    have hstep := centralBinom_step_val (m := a + k) hp hp2
    rw [hf1, hf2, zero_add, zero_add] at hstep
    exact hstep.trans (ih (by omega))

end E396P52826H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1.H1 := by
  classical
  intro a L p e hp h2L
  by_cases hex : ∃ i ∈ Finset.range L, p ∣ a + i + 1
  · obtain ⟨i₀, hi₀_mem, hdvd⟩ := hex
    have hi₀ : i₀ < L := Finset.mem_range.mp hi₀_mem
    have hp2 : p ≠ 2 := by omega
    have hzero : ∀ j ∈ Finset.range L, j ≠ i₀ → (a + j + 1).factorization p = 0 := fun j hj hne =>
      Nat.factorization_eq_zero_of_not_dvd
        (E396P52826H1.not_dvd_other h2L hi₀ (Finset.mem_range.mp hj) hne.symm hdvd)
    have hpre := E396P52826H1.prefix_centralBinom_eq hp hp2 h2L hi₀ hdvd i₀ le_rfl
    have hstep := E396P52826H1.centralBinom_step_val (m := a + i₀) hp hp2
    have hodd0 : (2 * (a + i₀) + 1).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (E396P52826H1.not_dvd_odd_step h2L hi₀ hi₀ hdvd)
    rw [hodd0, zero_add, hpre] at hstep
    have hsum : ∑ i ∈ Finset.range L, (e i + 1) * (a + i + 1).factorization p =
        (e i₀ + 1) * (a + i₀ + 1).factorization p := by
      refine Finset.sum_eq_single i₀ ?_ (fun hnot => absurd hi₀_mem hnot)
      intro j hj hne
      rw [hzero j hj hne, mul_zero]
    rw [hsum]
    constructor
    · intro hall
      have h0 := hall i₀ hi₀_mem
      rw [← hstep, Nat.add_mul, one_mul]
      omega
    · intro hle j hj
      by_cases hji : j = i₀
      · subst hji
        rw [← hstep, Nat.add_mul, one_mul] at hle
        omega
      · rw [hzero j hj hji, mul_zero]
        exact Nat.zero_le _
  · push Not at hex
    have hzero : ∀ i ∈ Finset.range L, (a + i + 1).factorization p = 0 := fun i hi =>
      Nat.factorization_eq_zero_of_not_dvd (hex i hi)
    have hsum0 : ∑ i ∈ Finset.range L, (e i + 1) * (a + i + 1).factorization p = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hzero i hi, mul_zero]
    rw [hsum0]
    constructor
    · intro _
      exact Nat.zero_le _
    · intro _ i hi
      rw [hzero i hi, mul_zero]
      exact Nat.zero_le _

import OMAReductions.R_oeis_a391282_R1
import Mathlib

-- READY step oeis-a391282.R1.H1 | PR 111959 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a391282

open OMA.S_oeis_a391282

lemma pf_rad (m : ℕ) : (rad m).primeFactors = m.primeFactors := by
  unfold rad; exact Nat.primeFactors_prod_primeFactors m

lemma rad_of_pf {a b : ℕ} (h : a.primeFactors = b.primeFactors) : rad a = rad b := by
  unfold rad; rw [h]

lemma rad_mul_rad {m e : ℕ} (hm : m ≠ 0) (he : e ∣ m) : rad (e * rad m) = rad m := by
  have he0 : e ≠ 0 := by rintro rfl; exact hm (Nat.eq_zero_of_zero_dvd he)
  have hr0 : rad m ≠ 0 := (OMA.R_oeis_a391282_R1.rad_pos m).ne'
  apply rad_of_pf
  rw [Nat.primeFactors_mul he0 hr0, pf_rad]
  exact Finset.union_eq_right.2 (Nat.primeFactors_mono he hm)

theorem H1 : OMA.R_oeis_a391282_R1.H1 := by
  intro m hm
  have hr : 0 < rad m := OMA.R_oeis_a391282_R1.rad_pos m
  have hk : rad (m * rad m) = rad m := rad_mul_rad hm dvd_rfl
  unfold eSemiproperSigma
  rw [hk, Finset.sum_mul]
  symm
  refine Finset.sum_nbij' (fun e => e * rad m) (fun d => d / rad m) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors] at he ⊢
    obtain ⟨⟨hem, -⟩, hg⟩ := he
    refine ⟨⟨Nat.mul_dvd_mul_right hem _, Nat.mul_ne_zero hm hr.ne'⟩, rad_mul_rad hm hem, ?_⟩
    rw [Nat.mul_div_cancel _ hr, Nat.mul_div_mul_right _ _ hr]
    exact hg
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdk, -⟩, hrd, hg⟩ := hd
    have h1 : rad m ∣ d := by rw [← hrd]; exact Nat.prod_primeFactors_dvd d
    obtain ⟨e, rfl⟩ := h1
    have hed : rad m * e / rad m = e := Nat.mul_div_cancel_left e hr
    rw [hed]
    rw [hed] at hg
    have hem : e ∣ m := by
      rw [mul_comm m] at hdk
      exact (Nat.mul_dvd_mul_iff_left hr).1 hdk
    refine ⟨⟨hem, hm⟩, ?_⟩
    have : m * rad m / (rad m * e) = m / e := by
      rw [mul_comm (rad m) e, Nat.mul_div_mul_right _ _ hr]
    rw [this] at hg; exact hg
  · intro e _
    exact Nat.mul_div_cancel _ hr
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨-, hrd, -⟩ := hd
    have h1 : rad m ∣ d := by rw [← hrd]; exact Nat.prod_primeFactors_dvd d
    exact Nat.div_mul_cancel h1
  · intro e _
    rfl

end LB5a391282

theorem OMA.solution : OMA.R_oeis_a391282_R1.H1 := LB5a391282.H1

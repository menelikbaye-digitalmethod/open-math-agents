import OMAStatements.S_mo_393417
import Mathlib

namespace MO393417
open OMA.S_mo_393417

noncomputable def a : ℤ → ℂ := fun n => if n = 0 ∨ n = 1 then 1 else 0

lemma a_zero_of (n : ℤ) (hn : n ∉ ({0, 1} : Finset ℤ)) : a n = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  simp [a, hn.1, hn.2]

lemma series_a : series a 0 = 2 := by
  unfold series
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) (fun n hn => by rw [a_zero_of n hn, zero_mul]),
    Finset.sum_pair (by norm_num)]
  simp [a]; norm_num

lemma fracLap_a (s : ℝ) (hs : 0 < s) : fracLap s a 0 = 1 := by
  unfold fracLap
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) (fun n hn => by rw [a_zero_of n hn, mul_zero, zero_mul])]
  have h0 : (|((0 : ℤ) : ℝ)| ^ (2 * s) : ℝ) = 0 := by
    simp [Real.zero_rpow (by positivity : (2 * s) ≠ 0)]
  have h1 : (|((1 : ℤ) : ℝ)| ^ (2 * s) : ℝ) = 1 := by simp
  rw [Finset.sum_pair (by norm_num), h0, h1]
  simp [a]

theorem disproof : ¬ (type_of% @OMA.S_mo_393417.main) := by
  intro h
  have hsum : Summable (fun n : ℤ => (1 + |(n : ℝ)| ^ (2 * (1 / 2 : ℝ))) * ‖a n‖) := by
    apply summable_of_ne_finset_zero (s := ({0, 1} : Finset ℤ))
    intro n hn; rw [a_zero_of n hn]; simp
  have := h (1 / 2) (by norm_num) (by norm_num) a hsum 0
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [series_a, fracLap_a _ (by norm_num), fracLap_a _ (by norm_num)] at this
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  rw [h2] at this
  norm_num at this

end MO393417

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393417.main) := MO393417.disproof

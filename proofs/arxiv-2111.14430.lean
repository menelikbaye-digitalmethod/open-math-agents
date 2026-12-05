import OMAStatements.S_arxiv_2111_14430
import Mathlib

-- Proposition 2.4 (5) and Proposition 4.3 (ii), (iv) of arXiv:2111.14430. The key step is the
-- reindexing sum_i w_i (x * x)_i = sum_{a,b} x_a x_b w_(a+b), used with w = 1 and w = y / (x * x).

namespace OMA.Proof_arxiv_2111_14430

open Finset OMA.S_arxiv_2111_14430

theorem key (m : ℕ) (x w : ℕ → ℝ) :
    ∑ i ∈ range (2 * m + 1), w i * autoconv m x i =
      ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1), x a * x b * w (a + b) := by
  unfold autoconv
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  rw [mem_range] at ha hb
  rw [if_pos (by rw [mem_range]; omega)]
  ring

theorem conv_pos (m : ℕ) (x : ℕ → ℝ) (hx : ∀ j ≤ m, 0 < x j) (i : ℕ) (hi : i ≤ 2 * m) :
    0 < autoconv m x i := by
  unfold autoconv
  have hnn : ∀ a ∈ range (m + 1), ∀ b ∈ range (m + 1),
      0 ≤ (if a + b = i then x a * x b else 0) := by
    intro a ha b hb
    rw [mem_range] at ha hb
    split_ifs
    · exact (mul_pos (hx a (by omega)) (hx b (by omega))).le
    · exact le_rfl
  have ha : min i m ∈ range (m + 1) := by rw [mem_range]; omega
  have hb : i - min i m ∈ range (m + 1) := by rw [mem_range]; omega
  refine lt_of_lt_of_le ?_ (single_le_sum (fun a ha' => sum_nonneg (hnn a ha')) ha)
  refine lt_of_lt_of_le ?_ (single_le_sum (hnn _ ha) hb)
  rw [if_pos (by omega)]
  rw [mem_range] at ha hb
  exact mul_pos (hx _ (by omega)) (hx _ (by omega))

theorem mass (m : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ range (2 * m + 1), autoconv m x i = (∑ j ∈ range (m + 1), x j) ^ 2 := by
  have h := key m x (fun _ => 1)
  simp only [one_mul, mul_one] at h
  rw [h, sq, sum_mul_sum]

end OMA.Proof_arxiv_2111_14430

open Finset OMA.S_arxiv_2111_14430 OMA.Proof_arxiv_2111_14430 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_14430.main := by
  intro m x y
  refine ⟨mass m x, fun hx hy => ?_⟩
  have hcp := conv_pos m x hx
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    unfold update
    refine mul_nonneg (mul_nonneg (hx j hj).le (by positivity)) (sum_nonneg fun l hl => ?_)
    rw [mem_range] at hl
    exact div_nonneg (mul_nonneg (hx l (by omega)).le (hy _ (by omega)))
      (hcp _ (by omega)).le
  · have h := key m x (fun i => y i / autoconv m x i)
    have h2 : ∑ i ∈ range (2 * m + 1), y i / autoconv m x i * autoconv m x i =
        ∑ i ∈ range (2 * m + 1), y i := by
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      exact div_mul_cancel₀ _ (hcp i (by omega)).ne'
    rw [h2] at h
    have h3 : ∑ j ∈ range (m + 1), update m y x j =
        (1 / Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) *
          ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1),
            x a * x b * (y (a + b) / autoconv m x (a + b)) := by
      unfold update
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun l hl => ?_
      rw [add_comm j l]
      ring
    rw [h3, ← h, one_div, inv_mul_eq_div, Real.div_sqrt]
  · intro hyc j hj
    have hpos : 0 < ∑ j ∈ range (m + 1), x j :=
      sum_pos (fun j hj => hx j (by rw [mem_range] at hj; omega)) ⟨0, by simp⟩
    have hc : Real.sqrt (∑ i ∈ range (2 * m + 1), y i) = ∑ j ∈ range (m + 1), x j := by
      rw [sum_congr rfl fun i hi => hyc i (by rw [mem_range] at hi; omega), mass,
        Real.sqrt_sq hpos.le]
    have hs : ∑ l ∈ range (m + 1), x l * y (l + j) / autoconv m x (l + j) =
        ∑ l ∈ range (m + 1), x l := by
      refine sum_congr rfl fun l hl => ?_
      rw [mem_range] at hl
      rw [hyc (l + j) (by omega)]
      exact mul_div_cancel_right₀ _ (hcp _ (by omega)).ne'
    unfold update
    rw [hs, hc]
    field_simp

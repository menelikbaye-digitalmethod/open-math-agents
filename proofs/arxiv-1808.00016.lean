import OMAStatements.S_arxiv_1808_00016
import Mathlib

-- Problem arxiv-1808.00016: for a real n x n matrix A with nonnegative entries and det A = 0, and any
-- permutation s, the product of the entries A i (s i) is at most 1/4 of the product of the row sums, and at most
-- 1/4 of the product of the column sums.
-- Upstream: statements/arxiv-1808.00016.lean (declaration OMA.S_arxiv_1808_00016.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof (rows; the column statement is the row statement for the transpose and the inverse permutation).
-- If some A i (s i) is 0 the left side is 0. Otherwise take w != 0 with A w = 0, with a positive entry (replace
-- w by -w if needed). Let j1 maximise w and j2 minimise w, and let i1, i2 be the rows with s i1 = j1, s i2 = j2.
-- Write a = A i (s i) and r = (row sum of row i). Row i1 of A w = 0, using w j >= w j2 off the entry j1, gives
--     a1 * w j1 <= (r1 - a1) * (- w j2),
-- and row i2, using w j <= w j1 off the entry j2, gives
--     a2 * (- w j2) <= (r2 - a2) * w j1.
-- The first forces - w j2 > 0. Multiplying and cancelling w j1 * (- w j2) > 0: a1 a2 <= (r1 - a1)(r2 - a2), that is
-- a1 r2 + a2 r1 <= r1 r2, and then 4 a1 a2 r1 r2 <= (a1 r2 + a2 r1)^2 <= (r1 r2)^2 gives 4 a1 a2 <= r1 r2.
-- The rows i1, i2 are different (w j1 > 0 > w j2), and a i <= r i for every other row, so the product of the
-- a i is at most (r1 r2 / 4) times the product of the other r i.

open Finset

private theorem four_le (a1 a2 r1 r2 M m : ℝ) (ha1 : 0 < a1) (ha2 : 0 < a2) (hr1 : a1 ≤ r1) (hr2 : a2 ≤ r2)
    (hM : 0 < M) (h1 : a1 * M ≤ (r1 - a1) * m) (h2 : a2 * m ≤ (r2 - a2) * M) :
    4 * (a1 * a2) ≤ r1 * r2 := by
  have hm : 0 < m := by
    by_contra hm
    push_neg at hm
    have h3 : (r1 - a1) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hm
    have h4 : 0 < a1 * M := mul_pos ha1 hM
    linarith
  have hprod : (a1 * M) * (a2 * m) ≤ ((r1 - a1) * m) * ((r2 - a2) * M) :=
    mul_le_mul h1 h2 (mul_nonneg ha2.le hm.le) (mul_nonneg (by linarith) hm.le)
  have hkey : a1 * a2 ≤ (r1 - a1) * (r2 - a2) := by
    have hMm : 0 < M * m := mul_pos hM hm
    have h : (a1 * a2) * (M * m) ≤ ((r1 - a1) * (r2 - a2)) * (M * m) := by
      calc (a1 * a2) * (M * m) = (a1 * M) * (a2 * m) := by ring
        _ ≤ ((r1 - a1) * m) * ((r2 - a2) * M) := hprod
        _ = ((r1 - a1) * (r2 - a2)) * (M * m) := by ring
    exact le_of_mul_le_mul_right h hMm
  have hs_le : a1 * r2 + a2 * r1 ≤ r1 * r2 := by
    have e : (r1 - a1) * (r2 - a2) = r1 * r2 - a1 * r2 - a2 * r1 + a1 * a2 := by ring
    linarith
  have hr1p : 0 < r1 := lt_of_lt_of_le ha1 hr1
  have hr2p : 0 < r2 := lt_of_lt_of_le ha2 hr2
  have hR : 0 < r1 * r2 := mul_pos hr1p hr2p
  have hs_nn : 0 ≤ a1 * r2 + a2 * r1 :=
    add_nonneg (mul_nonneg ha1.le hr2p.le) (mul_nonneg ha2.le hr1p.le)
  have h4 : 4 * (a1 * a2) * (r1 * r2) ≤ (a1 * r2 + a2 * r1) ^ 2 := by
    nlinarith [sq_nonneg (a1 * r2 - a2 * r1)]
  have h5 : (a1 * r2 + a2 * r1) ^ 2 ≤ (r1 * r2) ^ 2 := by
    nlinarith [mul_nonneg hs_nn (sub_nonneg.mpr hs_le), mul_nonneg hR.le (sub_nonneg.mpr hs_le)]
  have h6 : 4 * (a1 * a2) * (r1 * r2) ≤ (r1 * r2) * (r1 * r2) := by
    have h7 := h4.trans h5
    nlinarith [h7]
  exact le_of_mul_le_mul_right h6 hR

private theorem row_bound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (hA : ∀ i j, 0 ≤ A i j) (hdet : A.det = 0) :
    (∏ i, A i (σ i)) ≤ (1 / 4 : ℝ) * ∏ i, ∑ j, A i j := by
  have hr0 : ∀ i, 0 ≤ ∑ j, A i j := fun i => Finset.sum_nonneg (fun j _ => hA i j)
  have hle : ∀ i, A i (σ i) ≤ ∑ j, A i j := fun i =>
    Finset.single_le_sum (f := fun j => A i j) (fun j _ => hA i j) (Finset.mem_univ (σ i))
  by_cases hz : ∃ i, A i (σ i) = 0
  · obtain ⟨i, hi⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
    exact mul_nonneg (by norm_num) (Finset.prod_nonneg (fun i _ => hr0 i))
  · push_neg at hz
    have hpos : ∀ i, 0 < A i (σ i) := fun i => lt_of_le_of_ne (hA i (σ i)) (Ne.symm (hz i))
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨w, hw, j0, hj0⟩ : ∃ w : Fin n → ℝ, A.mulVec w = 0 ∧ ∃ j, 0 < w j := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
      rcases lt_or_gt_of_ne hj with h | h
      · refine ⟨-v, ?_, j, ?_⟩
        · rw [Matrix.mulVec_neg, hv, neg_zero]
        · simpa using h
      · exact ⟨v, hv, j, by simpa using h⟩
    have hrow : ∀ i, ∑ j, A i j * w j = 0 := fun i => by
      have h := congrFun hw i
      simpa [Matrix.mulVec, dotProduct] using h
    haveI : Nonempty (Fin n) := ⟨j0⟩
    obtain ⟨j1, hmax⟩ := Finite.exists_max w
    obtain ⟨j2, hmin⟩ := Finite.exists_min w
    have hM : 0 < w j1 := lt_of_lt_of_le hj0 (hmax j0)
    obtain ⟨i1, hs1⟩ : ∃ i, σ i = j1 := ⟨σ.symm j1, σ.apply_symm_apply j1⟩
    obtain ⟨i2, hs2⟩ : ∃ i, σ i = j2 := ⟨σ.symm j2, σ.apply_symm_apply j2⟩
    have h1 : A i1 (σ i1) * w j1 ≤ ((∑ j, A i1 j) - A i1 (σ i1)) * (-(w j2)) := by
      have hs := Finset.single_le_sum (f := fun j => A i1 j * w j - A i1 j * w j2)
        (fun j _ => by nlinarith [mul_nonneg (hA i1 j) (sub_nonneg.mpr (hmin j))]) (Finset.mem_univ j1)
      have he : ∑ j, (A i1 j * w j - A i1 j * w j2) = -((∑ j, A i1 j) * w j2) := by
        rw [Finset.sum_sub_distrib, hrow i1, ← Finset.sum_mul]; ring
      rw [he] at hs
      rw [hs1]
      nlinarith [hs]
    have h2 : A i2 (σ i2) * (-(w j2)) ≤ ((∑ j, A i2 j) - A i2 (σ i2)) * w j1 := by
      have hs := Finset.single_le_sum (f := fun j => A i2 j * w j1 - A i2 j * w j)
        (fun j _ => by nlinarith [mul_nonneg (hA i2 j) (sub_nonneg.mpr (hmax j))]) (Finset.mem_univ j2)
      have he : ∑ j, (A i2 j * w j1 - A i2 j * w j) = (∑ j, A i2 j) * w j1 := by
        rw [Finset.sum_sub_distrib, hrow i2, ← Finset.sum_mul]; ring
      rw [he] at hs
      rw [hs2]
      nlinarith [hs]
    have h4 := four_le (A i1 (σ i1)) (A i2 (σ i2)) (∑ j, A i1 j) (∑ j, A i2 j) (w j1) (-(w j2))
      (hpos i1) (hpos i2) (hle i1) (hle i2) hM h1 h2
    have hne : i1 ≠ i2 := by
      intro h
      have hj : j1 = j2 := by rw [← hs1, ← hs2, h]
      rw [← hj] at h1
      have h5 : 0 < A i1 (σ i1) * w j1 := mul_pos (hpos i1) hM
      have h6 : ((∑ j, A i1 j) - A i1 (σ i1)) * (-(w j1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hle i1)) (by linarith)
      linarith
    have e1 : ∏ i, A i (σ i) =
        A i1 (σ i1) * (A i2 (σ i2) * ∏ i ∈ (Finset.univ.erase i1).erase i2, A i (σ i)) := by
      calc ∏ i, A i (σ i) = A i1 (σ i1) * ∏ i ∈ Finset.univ.erase i1, A i (σ i) :=
            (Finset.mul_prod_erase Finset.univ (fun i => A i (σ i)) (Finset.mem_univ i1)).symm
        _ = A i1 (σ i1) * (A i2 (σ i2) * ∏ i ∈ (Finset.univ.erase i1).erase i2, A i (σ i)) := by
            congr 1
            exact (Finset.mul_prod_erase (Finset.univ.erase i1) (fun i => A i (σ i))
              (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i2⟩)).symm
    have e2 : ∏ i, ∑ j, A i j =
        (∑ j, A i1 j) * ((∑ j, A i2 j) * ∏ i ∈ (Finset.univ.erase i1).erase i2, ∑ j, A i j) := by
      calc ∏ i, ∑ j, A i j = (∑ j, A i1 j) * ∏ i ∈ Finset.univ.erase i1, ∑ j, A i j :=
            (Finset.mul_prod_erase Finset.univ (fun i => ∑ j, A i j) (Finset.mem_univ i1)).symm
        _ = (∑ j, A i1 j) * ((∑ j, A i2 j) * ∏ i ∈ (Finset.univ.erase i1).erase i2, ∑ j, A i j) := by
            congr 1
            exact (Finset.mul_prod_erase (Finset.univ.erase i1) (fun i => ∑ j, A i j)
              (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i2⟩)).symm
    have hrest : ∏ i ∈ (Finset.univ.erase i1).erase i2, A i (σ i) ≤
        ∏ i ∈ (Finset.univ.erase i1).erase i2, ∑ j, A i j :=
      Finset.prod_le_prod (fun i _ => (hpos i).le) (fun i _ => hle i)
    have hrest0 : 0 ≤ ∏ i ∈ (Finset.univ.erase i1).erase i2, A i (σ i) :=
      Finset.prod_nonneg (fun i _ => (hpos i).le)
    have h8 : A i1 (σ i1) * A i2 (σ i2) * ∏ i ∈ (Finset.univ.erase i1).erase i2, A i (σ i) ≤
        ((∑ j, A i1 j) * (∑ j, A i2 j) / 4) * ∏ i ∈ (Finset.univ.erase i1).erase i2, ∑ j, A i j :=
      mul_le_mul (by linarith) hrest hrest0
        (by have h9 := mul_nonneg (hr0 i1) (hr0 i2); linarith)
    rw [e1, e2]
    calc A i1 (σ i1) * (A i2 (σ i2) * ∏ i ∈ (Finset.univ.erase i1).erase i2, A i (σ i))
        = A i1 (σ i1) * A i2 (σ i2) * ∏ i ∈ (Finset.univ.erase i1).erase i2, A i (σ i) := by ring
      _ ≤ ((∑ j, A i1 j) * (∑ j, A i2 j) / 4) *
            ∏ i ∈ (Finset.univ.erase i1).erase i2, ∑ j, A i j := h8
      _ = (1 / 4 : ℝ) * ((∑ j, A i1 j) *
            ((∑ j, A i2 j) * ∏ i ∈ (Finset.univ.erase i1).erase i2, ∑ j, A i j)) := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_00016.main := by
  intro n A σ hA hdet
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  refine le_min (row_bound n A σ hA hdet) ?_
  have h := row_bound n A.transpose σ.symm (fun i j => hA j i)
    (by rw [Matrix.det_transpose]; exact hdet)
  simp only [Matrix.transpose_apply] at h
  have e : ∏ i, A (σ.symm i) i = ∏ i, A i (σ i) := by
    have h2 := Equiv.prod_comp σ (fun i => A (σ.symm i) i)
    simp only [Equiv.symm_apply_apply] at h2
    exact h2.symm
  rw [e] at h
  exact h

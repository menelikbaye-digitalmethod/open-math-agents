import OMAStatements.S_mo_319173
import Mathlib

-- Disproof with K_3 and k = 1: the three blocks are 0, the star at vertex 0 and the edge {1, 2},
-- with top eigenpairs (0, (1,0,0)), (sqrt 2, (sqrt 2/2, 1/2, 1/2)) and (1, (0, sqrt 2/2, sqrt 2/2)).
-- Their combination is (1, sqrt 2, sqrt 2), which is not parallel to e = (1,1,1)/sqrt 3.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_319173
open OMA.S_mo_319173 Matrix

/-- The adjacency matrix of the complete graph on three vertices. -/
abbrev K3 : Matrix (Fin 3) (Fin 3) ℝ := (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ

lemma mulVec_three (P : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 3 → ℝ) (i : Fin 3) :
    (P *ᵥ w) i = P i 0 * w 0 + P i 1 * w 1 + P i 2 * w 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma vec_eq_zero (w : Fin 3 → ℝ) (h0 : w 0 = 0) (h1 : w 1 = 0) (h2 : w 2 = 0) : w = 0 := by
  funext i; fin_cases i <;> simp [h0, h1, h2]

lemma eqs {P : Matrix (Fin 3) (Fin 3) ℝ} {μ : ℝ} {w : Fin 3 → ℝ} (h : P *ᵥ w = μ • w) :
    P 0 0 * w 0 + P 0 1 * w 1 + P 0 2 * w 2 = μ * w 0 ∧
    P 1 0 * w 0 + P 1 1 * w 1 + P 1 2 * w 2 = μ * w 1 ∧
    P 2 0 * w 0 + P 2 1 * w 1 + P 2 2 * w 2 = μ * w 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun h 0; rw [mulVec_three] at this; simpa using this
  · have := congrFun h 1; rw [mulVec_three] at this; simpa using this
  · have := congrFun h 2; rw [mulVec_three] at this; simpa using this

lemma s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

/-- Top eigenvector of `K3`: eigenvalue 2, vector `(1,1,1)/sqrt 3`. -/
lemma topM : IsTopEigvec K3 2 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    rw [mulVec_three]
    fin_cases i <;> simp [K3, SimpleGraph.adjMatrix_apply] <;> ring
  · intro i; fin_cases i <;> simp
  · simp [Fin.sum_univ_three, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    norm_num
  · intro μ w hw h
    obtain ⟨e0, e1, e2⟩ := eqs h
    simp [K3, SimpleGraph.adjMatrix_apply] at e0 e1 e2
    by_contra hμ
    rw [not_le] at hμ
    have hS : w 0 + w 1 + w 2 = 0 := by
      have : (μ - 2) * (w 0 + w 1 + w 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact h'
    have hpos : 0 < μ + 1 := by linarith
    have w0 : w 0 = 0 := by
      have : (μ + 1) * w 0 = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h' <;> [linarith; exact h']
    have w1 : w 1 = 0 := by
      have : (μ + 1) * w 1 = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h' <;> [linarith; exact h']
    have w2 : w 2 = 0 := by
      have : (μ + 1) * w 2 = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h' <;> [linarith; exact h']
    exact hw (vec_eq_zero w w0 w1 w2)

/-- With `k = 1` the block `[A 0; 0 0]` is zero: eigenvalue 0, vector `(1,0,0)`. -/
lemma topA : IsTopEigvec (blockA 1 K3) 0 ![1, 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    rw [mulVec_three]
    fin_cases i <;> simp [K3, blockA, SimpleGraph.adjMatrix_apply]
  · intro i; fin_cases i <;> simp
  · simp [Fin.sum_univ_three]
  · intro μ w hw h
    obtain ⟨e0, e1, e2⟩ := eqs h
    simp [K3, blockA, SimpleGraph.adjMatrix_apply] at e0 e1 e2
    by_contra hμ
    rw [not_le] at hμ
    have hμ0 : μ ≠ 0 := ne_of_gt hμ
    have w0 : w 0 = 0 := by
      rcases e0 with h' | h' <;> [exact absurd h' hμ0; exact h']
    have w1 : w 1 = 0 := by
      rcases e1 with h' | h' <;> [exact absurd h' hμ0; exact h']
    have w2 : w 2 = 0 := by
      rcases e2 with h' | h' <;> [exact absurd h' hμ0; exact h']
    exact hw (vec_eq_zero w w0 w1 w2)

/-- The block `[0 B; B^T 0]` is the star with centre 0: eigenvalue `sqrt 2`,
vector `(sqrt 2 / 2, 1/2, 1/2)`. -/
lemma topB : IsTopEigvec (blockB 1 K3) (Real.sqrt 2) ![Real.sqrt 2 / 2, 1 / 2, 1 / 2] := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    rw [mulVec_three]
    fin_cases i <;> simp [K3, blockB, SimpleGraph.adjMatrix_apply] <;> nlinarith [s2]
  · intro i; fin_cases i <;> simp <;> positivity
  · simp [Fin.sum_univ_three, div_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    norm_num
  · intro μ w hw h
    obtain ⟨e0, e1, e2⟩ := eqs h
    simp [K3, blockB, SimpleGraph.adjMatrix_apply] at e0 e1 e2
    by_contra hμ
    rw [not_le] at hμ
    have hμp : 0 < μ := lt_trans h2 hμ
    have hsq : 2 < μ * μ := by nlinarith [s2]
    have w0 : w 0 = 0 := by
      have : (μ * μ - 2) * w 0 = 0 := by
        have : μ * (w 1 + w 2) = μ * μ * w 0 := by rw [e0]; ring
        nlinarith
      rcases mul_eq_zero.mp this with h' | h' <;> [linarith; exact h']
    have w1 : w 1 = 0 := by
      have : μ * w 1 = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h' <;> [linarith; exact h']
    have w2 : w 2 = 0 := by
      have : μ * w 2 = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h' <;> [linarith; exact h']
    exact hw (vec_eq_zero w w0 w1 w2)

/-- The block `[0 0; 0 C]` is one edge on the vertices 1, 2: eigenvalue 1,
vector `(0, sqrt 2 / 2, sqrt 2 / 2)`. -/
lemma topC : IsTopEigvec (blockC 1 K3) 1 ![0, Real.sqrt 2 / 2, Real.sqrt 2 / 2] := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    rw [mulVec_three]
    fin_cases i <;> simp [K3, blockC, SimpleGraph.adjMatrix_apply]
  · intro i; fin_cases i <;> simp <;> positivity
  · simp [Fin.sum_univ_three, div_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    norm_num
  · intro μ w hw h
    obtain ⟨e0, e1, e2⟩ := eqs h
    simp [K3, blockC, SimpleGraph.adjMatrix_apply] at e0 e1 e2
    by_contra hμ
    rw [not_le] at hμ
    have hμp : 0 < μ := by linarith
    have w1 : w 1 = 0 := by
      have : (μ * μ - 1) * w 1 = 0 := by
        have : μ * w 2 = μ * μ * w 1 := by rw [e1]; ring
        nlinarith
      rcases mul_eq_zero.mp this with h' | h' <;> [nlinarith; exact h']
    have w2 : w 2 = 0 := by
      have : μ * w 2 = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h' <;> [linarith; exact h']
    have w0 : w 0 = 0 := by
      rcases e0 with h' | h' <;> [linarith; exact h']
    exact hw (vec_eq_zero w w0 w1 w2)

theorem solution : ¬ (type_of% @OMA.S_mo_319173.main) := by
  intro h
  obtain ⟨t, ht⟩ := h 3 1 (by norm_num) (by norm_num) 2 0 (Real.sqrt 2) 1 _ _ _ _ topM topA
    (by intro i hi; fin_cases i <;> simp_all) topB topC
    (by intro i hi; fin_cases i <;> simp_all)
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  have hx : Real.sqrt 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 * (1 / 2) + Real.sqrt 2 / 2 := by
    linarith
  nlinarith [s2]

end OMA.P_mo_319173

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319173.main) := OMA.P_mo_319173.solution

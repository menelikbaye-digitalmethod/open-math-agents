import OMAStatements.S_mo_250356
import Mathlib

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open OMA.S_mo_250356

noncomputable local instance : CStarAlgebra Qubit where

private noncomputable def omaG : Qubit →ₗ[ℂ] Qubit where
  toFun x := xᵀ + (x.trace / 2) • (1 : Qubit)
  map_add' x y := by
    rw [Matrix.transpose_add, Matrix.trace_add, add_div, add_smul]
    abel
  map_smul' c x := by simp [mul_div_assoc, smul_smul]

lemma omaG_def (x : Qubit) : omaG x = xᵀ + (x.trace / 2) • (1 : Qubit) := rfl

lemma omaG_star (x : Qubit) : omaG (star x) = star (omaG x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [omaG_def, Matrix.trace_fin_two]

lemma omaG_pos (x : Qubit) (h : x.PosSemidef) : (omaG x).PosSemidef := by
  show (xᵀ + (x.trace / 2) • (1 : Qubit)).PosSemidef
  refine h.transpose.add (Matrix.PosSemidef.one.smul ?_)
  have ht := Complex.nonneg_iff.1 h.trace_nonneg
  rw [Complex.nonneg_iff, Complex.div_ofNat_re, Complex.div_ofNat_im, ← ht.2]
  exact ⟨by linarith [ht.1], by norm_num⟩

lemma oma_up (P : Qubit) (h : IsSelfAdjoint P) : P ≤ ‖P‖ • (1 : Qubit) := by
  have h1 := h.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at h1
  exact h1

lemma oma_mono {r s : ℝ} (h : r ≤ s) : r • (1 : Qubit) ≤ s • (1 : Qubit) := by
  rw [Matrix.le_iff, ← sub_smul, ← algebraMap_smul ℂ (s - r)]
  exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (sub_nonneg.2 h))

lemma oma_adj (P : Qubit) (h : P.PosSemidef) : (P.trace • (1 : Qubit) - P).PosSemidef := by
  have e : P.trace • (1 : Qubit) - P
      = (!![0, 1; -1, 0] : Qubit) * Pᵀ * (!![0, 1; -1, 0] : Qubit)ᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.trace_fin_two]
  rw [e]
  exact h.transpose.mul_mul_conjTranspose_same _

lemma oma_key (b : Qubit) : ∃ t : ℝ, (star b * b).trace = (t : ℂ) ∧ ‖b‖ * ‖b‖ ≤ t := by
  have h : (star b * b).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self b
  have ht := Complex.nonneg_iff.1 h.trace_nonneg
  have e : (star b * b).trace = ((star b * b).trace.re : ℂ) :=
    Complex.ext (by simp) (by simpa using ht.2.symm)
  refine ⟨_, e, ?_⟩
  rw [← CStarRing.norm_star_mul_self,
    CStarAlgebra.norm_le_iff_le_algebraMap _ ht.1 (Matrix.nonneg_iff_posSemidef.2 h),
    Algebra.algebraMap_eq_smul_one, Matrix.le_iff,
    ← algebraMap_smul ℂ (star b * b).trace.re, Complex.coe_algebraMap, ← e]
  exact oma_adj _ h

lemma oma_low (b : Qubit) : (‖b‖ * ‖b‖ / 2) • (1 : Qubit) ≤ omaG (star b * b) := by
  obtain ⟨t, e, ht⟩ := oma_key b
  rw [Matrix.le_iff, ← algebraMap_smul ℂ (‖b‖ * ‖b‖ / 2), Complex.coe_algebraMap]
  have h : omaG (star b * b) - ((‖b‖ * ‖b‖ / 2 : ℝ) : ℂ) • (1 : Qubit)
      = (star b * b)ᵀ + ((t / 2 - ‖b‖ * ‖b‖ / 2 : ℝ) : ℂ) • (1 : Qubit) := by
    rw [omaG_def, e]
    push_cast
    module
  rw [h]
  exact (Matrix.posSemidef_conjTranspose_mul_self b).transpose.add
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith)))

lemma oma_cs1 (a b : Qubit) (M : ℝ)
    (hM : 2 * ‖LinearMap.toContinuousLinearMap omaG‖ ^ 2 * (‖a‖ * ‖a‖) ≤ M) :
    omaG (star b * a) * omaG (star a * b) ≤ M • omaG (star b * b) := by
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  have hX : ‖omaG (star a * b)‖ ≤ ‖LinearMap.toContinuousLinearMap omaG‖ * (‖a‖ * ‖b‖) := by
    refine ((LinearMap.toContinuousLinearMap omaG).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa using norm_mul_le (star a) b
  have hs : star (omaG (star a * b)) = omaG (star b * a) := by
    rw [← omaG_star, star_mul, star_star]
  have h1 : omaG (star b * a) * omaG (star a * b)
      ≤ (‖omaG (star a * b)‖ * ‖omaG (star a * b)‖) • (1 : Qubit) := by
    rw [← hs, ← CStarRing.norm_star_mul_self]
    exact oma_up _ (IsSelfAdjoint.star_mul_self _)
  have h2 : ‖omaG (star a * b)‖ * ‖omaG (star a * b)‖ ≤ M * (‖b‖ * ‖b‖ / 2) := by
    refine (mul_self_le_mul_self (norm_nonneg _) hX).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hM (by positivity))
    ring
  refine h1.trans ((oma_mono h2).trans ?_)
  rw [mul_smul, Matrix.le_iff, ← smul_sub, ← algebraMap_smul ℂ M]
  exact (Matrix.le_iff.1 (oma_low b)).smul (Complex.zero_le_real.2 hM0)

lemma oma_cs2 (a b : Qubit) (K M : ℝ) (hK : 0 ≤ K) (hM : K * (‖a‖ * ‖a‖) ≤ M) :
    ((K : ℂ) • (star b * a)) * ((K : ℂ) • (star a * b)) ≤ M • ((K : ℂ) • (star b * b)) := by
  have hS : (bᴴ * (((‖a‖ * ‖a‖ : ℝ) : ℂ) • (1 : Qubit) - a * star a) * b).PosSemidef := by
    have h := Matrix.le_iff.1 (oma_up _ (IsSelfAdjoint.mul_star_self a))
    rw [CStarRing.norm_self_mul_star, ← algebraMap_smul ℂ (‖a‖ * ‖a‖),
      Complex.coe_algebraMap] at h
    exact h.conjTranspose_mul_mul_same b
  have e : (M : ℂ) • ((K : ℂ) • (star b * b))
        - ((K : ℂ) • (star b * a)) * ((K : ℂ) • (star a * b))
      = ((K * (M - K * (‖a‖ * ‖a‖)) : ℝ) : ℂ) • (star b * b)
        + ((K * K : ℝ) : ℂ)
          • (bᴴ * (((‖a‖ * ‖a‖ : ℝ) : ℂ) • (1 : Qubit) - a * star a) * b) := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, mul_one, mul_assoc, smul_smul]
    push_cast
    module
  rw [Matrix.le_iff, ← algebraMap_smul ℂ M, Complex.coe_algebraMap, e]
  exact ((Matrix.posSemidef_conjTranspose_mul_self b).smul
    (Complex.zero_le_real.2 (mul_nonneg hK (sub_nonneg.2 hM)))).add
    (hS.smul (Complex.zero_le_real.2 (mul_nonneg hK hK)))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250356.main) := by
  intro H
  have hK : (0 : ℝ) ≤ 2 * ‖LinearMap.toContinuousLinearMap omaG‖ ^ 2 := by positivity
  have h2 := H (omaG.prod
    (((2 * ‖LinearMap.toContinuousLinearMap omaG‖ ^ 2 : ℝ) : ℂ) • LinearMap.id)) ?_ ?_
  · have psd : (Matrix.fromBlocks (!![1, 0; 0, 0] : Qubit) !![0, 1; 0, 0]
        !![0, 0; 1, 0] !![0, 0; 0, 1]).PosSemidef := by
      have e : Matrix.fromBlocks (!![1, 0; 0, 0] : Qubit) !![0, 1; 0, 0]
          !![0, 0; 1, 0] !![0, 0; 0, 1]
          = Matrix.vecMulVec (Sum.elim ![(1 : ℂ), 0] ![0, 1])
              (star (Sum.elim ![(1 : ℂ), 0] ![0, 1])) := by
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
      rw [e]
      exact Matrix.posSemidef_vecMulVec_self_star _
    have hv : (Matrix.fromBlocks (omaG !![1, 0; 0, 0]) (omaG !![0, 1; 0, 0])
        (omaG !![0, 0; 1, 0]) (omaG !![0, 0; 0, 1])).PosSemidef := (h2 _ _ _ _ psd).1
    have hq := hv.dotProduct_mulVec_nonneg (Sum.elim ![(0 : ℂ), 1] ![-1, 0])
    norm_num [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, omaG_def,
      Matrix.trace_fin_two, Complex.le_def] at hq
  · intro a ha
    have ha' := Matrix.nonneg_iff_posSemidef.1 ha
    exact ⟨Matrix.nonneg_iff_posSemidef.2 (omaG_pos a ha'),
      Matrix.nonneg_iff_posSemidef.2 (ha'.smul (Complex.zero_le_real.2 hK))⟩
  · intro a b
    have hM : 2 * ‖LinearMap.toContinuousLinearMap omaG‖ ^ 2 * (‖a‖ * ‖a‖)
        ≤ ‖(omaG.prod (((2 * ‖LinearMap.toContinuousLinearMap omaG‖ ^ 2 : ℝ) : ℂ)
          • LinearMap.id)) (star a * a)‖ := by
      refine le_trans (le_of_eq ?_) (norm_snd_le _)
      change _ = ‖((2 * ‖LinearMap.toContinuousLinearMap omaG‖ ^ 2 : ℝ) : ℂ) • (star a * a)‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hK, CStarRing.norm_star_mul_self]
    exact ⟨oma_cs1 a b _ hM, oma_cs2 a b _ _ hK hM⟩

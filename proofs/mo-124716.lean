import OMAStatements.S_mo_124716
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.Linarith

/-! Source: https://mathoverflow.net/questions/124716.
The minimum coordinate of the Cramer solution cannot pass through zero. -/

open Matrix Finset Set
open scoped BigOperators Matrix

theorem OMA.solution : type_of% @OMA.S_mo_124716.main := by
  classical
  intro n a P k _ ⟨i, hi⟩ hP hstoch _ _ hk
  let A := Matrix.diagonal a + k • P
  let B (t : ℝ) := Matrix.scalar (Fin n) t - A
  by_contra noRoot
  have hdet (t : ℝ) (ht : 0 < t) : (B t).det ≠ 0 := by
    intro hz
    exact noRoot ⟨t, ht, (Matrix.eval_charpoly A t).trans hz⟩
  let one : Fin n → ℝ := fun _ => 1
  let x (t : ℝ) : Fin n → ℝ := (B t).det⁻¹ • Matrix.cramer (B t) one
  have hsolve (t : ℝ) (ht : 0 < t) : B t *ᵥ x t = one := by
    dsimp only [x]
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ (hdet t ht), one_smul]
  have row (t : ℝ) (ht : 0 < t) (j : Fin n) :
      t * x t j - (a j * x t j + k * ∑ l, P j l * x t l) = 1 := by
    have e := congrFun (hsolve t ht) j
    simp only [B, A, one, Matrix.scalar_apply, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_diagonal] at e
    simpa only [Matrix.mulVec, dotProduct] using e
  have lower (t b : ℝ) (hb : ∀ j, b ≤ x t j) (j : Fin n) :
      b ≤ ∑ l, P j l * x t l := by
    calc
      b = ∑ l, P j l * b := by rw [← Finset.sum_mul, hstoch, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hb l) (hP j l).1
  have hB : Continuous B := by
    unfold B
    simp only [Matrix.scalar_apply]
    exact (continuous_pi fun _ => continuous_id).matrix_diagonal.sub continuous_const
  have hx : ContinuousOn x (Ioi 0) :=
    (hB.matrix_det.continuousOn.inv₀ hdet).smul (hB.matrix_cramer continuous_const).continuousOn
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ _⟩
  let μ (t : ℝ) := univ.inf' hne (x t)
  have hμ : ContinuousOn μ (Ioi 0) := by
    exact ContinuousOn.finset_inf'_apply hne fun j _ => (continuous_apply j).comp_continuousOn' hx
  have μle (t : ℝ) (j : Fin n) : μ t ≤ x t j := Finset.inf'_le _ (mem_univ j)
  have attained (t : ℝ) : ∃ j, μ t = x t j := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hne (x t)
    exact ⟨j, hj⟩
  let T := 1 + k + ∑ j, |a j|
  have large (j : Fin n) : a j + k < T := by
    have h := Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg (a j)) (mem_univ j)
    dsimp only [T]
    linarith [le_abs_self (a j)]
  have hT : 0 < T := by linarith [large i]
  have hlow : μ (a i) < 0 := by
    by_contra! h
    have hs := lower (a i) 0 (fun j => h.trans (μle (a i) j)) i
    nlinarith only [row (a i) hi i, mul_nonneg hk.le hs]
  have hhigh : 0 < μ T := by
    by_contra! h
    obtain ⟨j, hj⟩ := attained T
    have hs := lower T (x T j) (fun l => hj ▸ μle T l) j
    have ht : 0 ≤ T - a j - k := by linarith [large j]
    rw [hj] at h
    nlinarith only [row T hT j, mul_nonpos_of_nonneg_of_nonpos ht h,
      mul_le_mul_of_nonneg_left hs hk.le]
  have horder : a i ≤ T := by linarith [large i]
  have hcont : ContinuousOn μ (Icc (a i) T) := hμ.mono fun _ ht => hi.trans_le ht.1
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc horder hcont
    (show (0 : ℝ) ∈ Icc (μ (a i)) (μ T) from ⟨hlow.le, hhigh.le⟩)
  obtain ⟨j, hj⟩ := attained t
  have hs := lower t 0 (fun l => hz ▸ μle t l) j
  have he := row t (hi.trans_le ht.1) j
  rw [hj.symm.trans hz, mul_zero, mul_zero, zero_add] at he
  linarith only [he, mul_nonneg hk.le hs]

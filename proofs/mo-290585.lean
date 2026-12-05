import OMAStatements.S_mo_290585
import Mathlib

open Matrix Filter Topology OMA.S_mo_290585

theorem OMA.solution : type_of% @OMA.S_mo_290585.main := by
  classical
  intro n k d U W C
  have symm_test (A : Matrix (Fin n) (Fin n) ℝ) :
      (A + Aᴴ).PosSemidef ↔ ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right (Matrix.isHermitian_add_transpose_self A)]
    simp only [star_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.add_mulVec, dotProduct_add,
      Matrix.dotProduct_transpose_mulVec]
    apply forall_congr'; intro x; constructor <;> intro h <;> linarith
  simp_rw [symm_test]
  constructor
  · intro h p x
    let e (j : Fin (k+1)) (i : Fin (d j)) : ℝ := if i = p j then 1 else 0
    let f (t : ℝ) := ∑ q : Path d, (∏ j, (e j (q j) + t)) *
      (x ⬝ᵥ ((pathMatrix U W C q) *ᵥ x))
    have hc : Continuous f := by unfold f; fun_prop
    have hn : 0 ≤ f 0 := by
      apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)))
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply h (fun j i ↦ e j i + t) _ x
      intro j i
      have he : 0 ≤ e j i := by dsimp [e]; split <;> norm_num
      exact add_pos_of_nonneg_of_pos he ht
    simpa [f, e, Fintype.prod_ite_zero, ← funext_iff] using hn
  · intro h D hD x
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg
      (Finset.prod_nonneg fun j _ ↦ (hD j (p j)).le) (h p x)

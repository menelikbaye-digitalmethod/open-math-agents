import OMAStatements.S_mo_158415
import Mathlib

open scoped BigOperators RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_158415.main := by
  intro L W ι _ _ _ _ _ _ _ B hB hInv b ρ hρ
  let H : Module.End ℝ W := ∑ i, (ρ (b i)).comp (ρ (b i))
  change H.IsSymmetric ∧ _ ∧ _
  have hskew (x : L) (u v : W) : ⟪ρ x u, v⟫ = -⟪u, ρ x v⟫ := by
    rw [hρ x u v, real_inner_comm u (ρ x v)]
  have hform (w : W) : ⟪H w, w⟫ = -(∑ i, ‖ρ (b i) w‖ ^ 2) := by
    simp only [H, LinearMap.sum_apply, LinearMap.comp_apply, sum_inner]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hskew, real_inner_self_eq_norm_sq]
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    simp only [H, LinearMap.sum_apply, LinearMap.comp_apply, sum_inner, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hskew (b i) (ρ (b i) u) v, hskew (b i) u (ρ (b i) v), neg_neg]
  · intro μ w hw hμ
    change H w = μ • w at hμ
    have hvalue := hform w
    rw [hμ, real_inner_smul_left, real_inner_self_eq_norm_sq] at hvalue
    have hnorm : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) 2
    have hratio := (eq_div_iff hnorm.ne').mpr hvalue
    refine ⟨hratio, ?_⟩
    rw [hratio]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => sq_nonneg ‖ρ (b i) w‖)) hnorm.le
  · intro w
    change H w = 0 ↔ _
    constructor
    · intro hw x
      have hvalue := hform w
      rw [hw, inner_zero_left] at hvalue
      have hsum : (∑ i, ‖ρ (b i) w‖ ^ 2) = 0 := neg_eq_zero.mp hvalue.symm
      have hbasis (i : ι) : ρ (b i) w = 0 := by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖ρ (b j) w‖)).mp hsum i (Finset.mem_univ i)
        exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hi)
      calc
        ρ x w = ρ (∑ i, b.repr x i • b i) w := by rw [b.sum_repr]
        _ = 0 := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
            hbasis, smul_zero, Finset.sum_const_zero]
    · intro hw
      simp only [H, LinearMap.sum_apply, LinearMap.comp_apply, hw, map_zero,
        Finset.sum_const_zero]

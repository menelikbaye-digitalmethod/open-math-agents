import Mathlib

/-!
# MathOverflow 20351

Let `E` be a real Banach space and let `K` be the closed unit ball of its dual space `E*`,
endowed with the weak-star topology. Let `j : E →L[ℝ] C(K, ℝ)` be the canonical evaluation
embedding. If `π : E →L[ℝ] C(K, ℝ)` is a surjective bounded linear map, then `1 < ‖π - j‖`.
-/

namespace OMA.S_mo_20351

/-- The closed unit ball of the dual of `E`, equipped with the weak-star topology. -/
abbrev dualUnitBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  { f : WeakDual ℝ E // f ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1 }

/-- By the Banach-Alaoglu theorem, `dualUnitBall E` is compact. -/
instance compactSpace_dualUnitBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CompactSpace (dualUnitBall E) :=
  isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1)

/-- The canonical evaluation embedding `j : E →L[ℝ] C(dualUnitBall E, ℝ)`. -/
noncomputable def canonicalEmbedding (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] C(dualUnitBall E, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun f => f.1 x, (WeakDual.eval_continuous x).comp continuous_subtype_val⟩
      map_add' := fun x y => by ext f; exact map_add f.1 x y
      map_smul' := fun c x => by ext f; exact map_smul f.1 c x }
    1
    (fun x => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun f => ?_
      have hf : ‖WeakDual.toStrongDual f.1‖ ≤ 1 := by
        have h := f.2
        rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at h
        exact h
      calc ‖(f.1 x : ℝ)‖ = ‖WeakDual.toStrongDual f.1 x‖ := rfl
        _ ≤ ‖WeakDual.toStrongDual f.1‖ * ‖x‖ := (WeakDual.toStrongDual f.1).le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg x)
        _ = ‖x‖ := one_mul _)

/--
MathOverflow 20351: For every real Banach space `E`, if `π : E →L[ℝ] C(K, ℝ)` is surjective
(where `K` is the weak-star compact dual unit ball of `E` and `j` is the canonical evaluation
embedding), then `1 < ‖π - j‖`.
-/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (π : E →L[ℝ] C(dualUnitBall E, ℝ)),
      Function.Surjective π → 1 < ‖π - canonicalEmbedding E‖ := by
  sorry

end OMA.S_mo_20351

import OMAStatements.S_mo_369276
import Mathlib
open OMA.S_mo_369276
private theorem posmap {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B) (hs : ∀ x, e (square A x) = square B (e x)) (x : selfAdjoint A) (hx : 0 ≤ x.val) : 0 ≤ (e x).val := by
  let y : selfAdjoint A := ⟨CFC.sqrt x.val, (CFC.sqrt_nonneg _).isSelfAdjoint⟩
  have hy : square A y = x := Subtype.ext (CFC.sq_sqrt x.val hx)
  rw [← hy, hs]
  change 0 ≤ (e y).val ^ 2
  simpa only [pow_two, (e y).property.star_eq] using star_mul_self_nonneg (e y).val
private noncomputable def pull {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B) (h1 : e 1 = 1) (hs : ∀ x, e (square A x) = square B (e x)) (f : States B) : States A := ⟨fun x => f.val (e x), ⟨fun x y => by simp [f.property.1.map_add], fun c x => by simp [f.property.1.map_smul]⟩, by simpa [h1] using f.property.2.1, fun x hx => f.property.2.2 _ (posmap e hs x hx)⟩
private theorem contPull {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B) (h1 hs) : Continuous (pull e h1 hs) := by
  have hc : Continuous (fun f : States B => f.val) := continuous_subtype_val
  apply Continuous.subtype_mk
  apply continuous_pi
  intro x
  exact (continuous_apply (A := fun _ : selfAdjoint B => ℝ) (e x)).comp hc
theorem OMA.solution : type_of% @OMA.S_mo_369276.main := by
  intro A _ _ _ B _ _ _ e h1 hs
  have h1' : e.symm 1 = 1 := e.symm_apply_eq.mpr h1.symm
  have hs' : ∀ x, e.symm (square B x) = square A (e.symm x) := fun x => e.symm_apply_eq.mpr (by simp [hs])
  refine ⟨{ toFun := pull e h1 hs, invFun := pull e.symm h1' hs', left_inv := ?_, right_inv := ?_, continuous_toFun := contPull _ _ _, continuous_invFun := contPull _ _ _ }, fun _ _ => rfl⟩
  · intro f; apply Subtype.ext; funext x; simp [pull]
  · intro f; apply Subtype.ext; funext x; simp [pull]

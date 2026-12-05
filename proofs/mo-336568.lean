import OMAStatements.S_mo_336568
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_336568.main := by
  dsimp only
  let R := Polynomial ℤ
  let I : Ideal R := Ideal.span {C 2, X}
  change Module.Finite R I ∧ Module.IsTorsionFree R I ∧ Module.rank R I = 1 ∧ ¬ Module.Projective R I
  let a : I := ⟨C 2, Ideal.subset_span (by simp)⟩
  let b : I := ⟨X, Ideal.subset_span (by simp)⟩
  let f : (R × R) →ₗ[R] I := (LinearMap.id.smulRight a).coprod (LinearMap.id.smulRight b)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨u,v,h⟩ := Ideal.mem_span_pair.mp x.property
    exact ⟨(u,v), Subtype.ext h⟩
  refine ⟨Module.Finite.of_surjective f hf, inferInstance, ?_, ?_⟩
  · apply le_antisymm
    · simpa using I.subtype.rank_le_of_injective Subtype.val_injective
    · have hinj : Function.Injective (LinearMap.id.smulRight b : R →ₗ[R] I) := by
        intro u v h
        have h' : u * (X : R) = v * X := congrArg Subtype.val h
        exact mul_right_cancel₀ X_ne_zero h'
      simpa using (LinearMap.id.smulRight b : R →ₗ[R] I).rank_le_of_injective hinj
  · intro hp
    obtain ⟨g,hg⟩ := Module.projective_lifting_property f (LinearMap.id : I →ₗ[R] I) hf
    have hrel : (X : R) • a = (C 2 : R) • b := by
      apply Subtype.ext
      exact mul_comm (X : R) (C 2)
    have hpair : (X : R) • g a = (C 2 : R) • g b := by
      simpa only [map_smul] using congrArg g hrel
    have hcomp : (X : R) * (g a).2 = C 2 * (g b).2 := congrArg Prod.snd hpair
    have hzero := congrArg (constantCoeff : R →+* ℤ) hcomp
    simp [map_mul] at hzero
    have hb : (g b).1 * C 2 + (g b).2 * X = X := congrArg Subtype.val (LinearMap.congr_fun hg b)
    have hc := congrArg (fun z : R => coeff z 1) hb
    change coeff ((g b).1 * C 2 + (g b).2 * X) (0 + 1) = coeff (X : R) 1 at hc
    rw [coeff_add, coeff_mul_C, coeff_mul_X, coeff_X_one, hzero, add_zero] at hc
    have he : coeff (g b).1 1 * (2 : ℤ) = 1 := hc
    omega

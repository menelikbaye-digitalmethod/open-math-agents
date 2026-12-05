import OMAStatements.S_mo_443355
import Mathlib
open OMA.S_mo_443355

theorem OMA.solution : type_of% @OMA.S_mo_443355.main := by
  refine ⟨inferInstance, ?_, ?_⟩
  · let l : A →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ
    refine ⟨l, fun a b => congrArg l (mul_comm a b), ?_⟩
    intro a ha
    apply Prod.ext
    · simpa [l] using ha (1,0)
    · simpa [l] using ha (0,1)
  · intro B _ _ _ h
    obtain ⟨e⟩ := h
    haveI : Subsingleton H := by
      have hz (f : H) : f.val = 0 := by
        apply LinearMap.ext
        intro x
        simpa using f.property (1,0) x
      exact ⟨fun f g => Subtype.ext ((hz f).trans (hz g).symm)⟩
    have ht (z : TensorProduct ℚ H H) : z = 0 := by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul x y => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
      | add x y hx hy => simp [hx, hy]
    have h' : (LinearMap.id : T →ₗ[B] T) = 0 := e.injective ((ht _).trans (ht _).symm)
    obtain ⟨x,hx⟩ := exists_ne (0 : T)
    exact hx (LinearMap.congr_fun h' x)

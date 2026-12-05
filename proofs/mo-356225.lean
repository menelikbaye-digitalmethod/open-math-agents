-- Credit: @zhibuzhibu
import OMAStatements.S_mo_356225

namespace OMA.Work

open OMA.S_mo_356225

theorem trivial_augmentation_ideal :
    augIdeal Unit = (⊥ : Submodule (MonoidAlgebra ℤ Unit)ᵐᵒᵖ
      (MonoidAlgebra ℤ Unit)) := by
  apply le_antisymm
  · intro x hx
    change x = 0
    have expansion : x = MonoidAlgebra.single () (x.coeff ()) := by
      apply MonoidAlgebra.coeff_injective
      apply Finsupp.ext
      intro u
      cases u
      simp
    have vanishes : augHom Unit x = 0 := hx
    rw [expansion] at vanishes
    have coefficient_zero : x.coeff () = 0 := by
      simpa [augHom] using vanishes
    rw [expansion, coefficient_zero, MonoidAlgebra.single_zero]
  · exact bot_le

theorem bottom_right_flat (R : Type) [Ring R] :
    IsFlatRightModule R (⊥ : Submodule Rᵐᵒᵖ R) := by
  intro k m r relation
  refine ⟨0, Fin.elim0, Fin.elim0, ?_, ?_⟩
  · intro i
    exact Subsingleton.elim _ _
  · intro j
    exact Fin.elim0 j

theorem top_right_flat (R : Type) [Ring R] :
    IsFlatRightModule R (⊤ : Submodule Rᵐᵒᵖ R) := by
  intro k m r relation
  refine ⟨1, (fun _ => ⟨1, by simp⟩),
    (fun _ i => (m i : R)), ?_, ?_⟩
  · intro i
    apply Subtype.ext
    simp only [Fin.sum_univ_one]
    change (m i : R) = (1 : R) * (m i : R)
    exact (one_mul _).symm
  · intro j
    have underlying := congrArg
      (fun z : (⊤ : Submodule Rᵐᵒᵖ R) => (z : R)) relation
    simpa only [Submodule.coe_sum, Submodule.coe_smul,
      Submodule.coe_zero, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op] using underlying

theorem top_right_fg (R : Type) [Ring R] :
    (⊤ : Submodule Rᵐᵒᵖ R).FG := by
  classical
  refine ⟨{1}, le_antisymm le_top ?_⟩
  intro x hx
  have generator : (1 : R) ∈
      Submodule.span Rᵐᵒᵖ (({1} : Finset R) : Set R) :=
    Submodule.subset_span (by simp)
  have multiple := (Submodule.span Rᵐᵒᵖ
    (({1} : Finset R) : Set R)).smul_mem (MulOpposite.op x) generator
  change (1 : R) * x ∈ _ at multiple
  simpa only [one_mul] using multiple

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_356225.main := by
  classical
  open OMA.S_mo_356225 in
    intro universal
    have flat_augmentation :
        IsFlatRightModule (MonoidAlgebra ℤ Unit) (augIdeal Unit) := by
      rw [OMA.Work.trivial_augmentation_ideal]
      exact OMA.Work.bottom_right_flat _
    have finite_augmentation : (augIdeal Unit).FG := by
      rw [OMA.Work.trivial_augmentation_ideal]
      exact Submodule.fg_bot
    obtain ⟨L, _, _, ⟨equivalence⟩⟩ :=
      universal Unit (⊤ : Submodule (MonoidAlgebra ℤ Unit)ᵐᵒᵖ
        (MonoidAlgebra ℤ Unit)) flat_augmentation finite_augmentation
        (OMA.Work.top_right_flat _) (OMA.Work.top_right_fg _)
    have image_zero : ∀ z : augIdeal Unit, z = 0 := by
      intro z
      apply Subtype.ext
      exact OMA.Work.trivial_augmentation_ideal.le z.property
    let unitVector : (⊤ : Submodule (MonoidAlgebra ℤ Unit)ᵐᵒᵖ
      (MonoidAlgebra ℤ Unit)) := ⟨1, by simp⟩
    have collapse : (unitVector, (0 : L)) = (0, (0 : L)) :=
      equivalence.injective ((image_zero _).trans (image_zero _).symm)
    have impossible : (1 : MonoidAlgebra ℤ Unit) = 0 :=
      congrArg (fun z => (z.1 : MonoidAlgebra ℤ Unit)) collapse
    exact one_ne_zero impossible

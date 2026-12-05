import OMAStatements.S_arxiv_2110_14600
import Mathlib

open OMA.S_arxiv_2110_14600

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14600.main := by
  intro V _ σ _
  have hmk : ∀ i, (Quotient.mk (orbitSetoid σ) (σ i)) = Quotient.mk (orbitSetoid σ) i :=
    fun i => (Quotient.sound (Relation.EqvGen.rel i (σ i) rfl)).symm
  let e : (Quotient (orbitSetoid σ) → ℤ) ≃+ invariantWeights σ :=
    { toFun := fun v => ⟨fun i => v (Quotient.mk (orbitSetoid σ) i), fun i => by
        simp only
        rw [hmk]⟩
      invFun := fun w => Quotient.lift w.1 (fun a b h => by
        induction h with
        | rel x y hxy =>
          subst hxy
          exact (w.2 x).symm
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
      left_inv := fun v => by
        funext q
        induction q using Quotient.ind
        rfl
      right_inv := fun w => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨e, fun _ _ => rfl⟩

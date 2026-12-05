import OMAStatements.S_mo_269603
import Mathlib
open OMA.S_mo_269603

private theorem obstruction {X : Type} [Countable X] [Infinite X] (P Q : Submodule F (X → F)) (hp : ∀ a ∈ P, (Function.support a).Finite) (hq : Q = ⊤) : IsEmpty (P ≃ₗ[F] (Q →ₗ[F] F)) := by
  classical
  subst Q
  have inj : Function.Injective (fun a : P => Finsupp.ofSupportFinite a.val (hp _ a.property)) := by
    intro a b h; exact Subtype.ext (congrArg (fun g : X →₀ F => (g : X → F)) h)
  have : Countable P := inj.countable
  let ι := (Finsupp.lcoeFun : (X →₀ F) →ₗ[F] (X → F)).codRestrict (⊤ : Submodule F (X → F)) (by simp)
  have hi : Function.Injective ι := by intro a b h; exact Finsupp.ext fun x => congrFun (congrArg Subtype.val h) x
  let e := LinearEquiv.ofInjective ι hi
  have sur : Function.Surjective (fun g : (⊤ : Submodule F (X → F)) →ₗ[F] F => fun x => g (ι (Finsupp.single x 1))) := by
    intro v
    obtain ⟨g,hg⟩ := ((Finsupp.linearCombination F v).comp e.symm.toLinearMap).exists_extend
    refine ⟨g,funext fun x => ?_⟩
    have h := LinearMap.congr_fun hg (e (Finsupp.single x 1))
    change g (ι (Finsupp.single x 1)) = _ at h
    simpa using h
  constructor
  intro equiv
  have h := Cardinal.mk_le_aleph0_iff.mpr (sur.comp equiv.surjective).countable
  rw [Cardinal.mk_arrow] at h
  have hF : Cardinal.mk F = 2 := by simp [F,Cardinal.mk_fintype]
  simp only [Cardinal.lift_id,hF] at h
  exact (Cardinal.cantor (Cardinal.mk X)).not_ge (h.trans (Cardinal.aleph0_le_mk X))

theorem OMA.solution : type_of% @OMA.S_mo_269603.main := by
  classical
  constructor
  · refine ⟨ℕ,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,obstruction _ _ ?_ ?_⟩
    · rintro a ⟨K,hK,ha⟩; exact hK.finite_of_discrete.subset ha
    · apply top_unique; intro a _ x
      exact ⟨{x},by simp,(Set.finite_singleton x).subset Set.inter_subset_left⟩
  · let X := OnePoint ℕ
    refine ⟨X,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,obstruction _ _ ?_ ?_⟩
    · intro a ha
      choose U hU hfin using ha
      obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hU x)
      refine (t.finite_toSet.biUnion (fun x _ => hfin x)).subset ?_
      intro x hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
      obtain ⟨hit,hi⟩ := Set.mem_iUnion.mp hi
      exact Set.mem_iUnion₂.mpr ⟨i,hit,hi,hx⟩
    · apply top_unique; intro a _; exact ⟨Set.univ,isCompact_univ,Set.subset_univ _⟩

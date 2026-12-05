import OMAStatements.S_mo_432533

namespace OMA.S_mo_432533
open Set Set.powersetCard

private theorem centralLower (n d : ℕ) (hd : 1 ≤ d) (hnd : d < n) : n ≤ n.choose d := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      by_cases h : d = 0
      · subst d; simp
      · rw [Nat.choose_succ_succ]
        have hl := ih d (by omega) (by omega)
        have hr := Nat.choose_pos (n := n) (k := d.succ) (by omega)
        omega

private theorem plFamily (F : Type) [Field F] (n d : ℕ) :
    ∃ U : Fin (n.choose d) → Gr F n d, Function.Injective U ∧ Plucker U := by
  classical
  let b := Pi.basisFun F (Fin n)
  let v (s : powersetCard (Fin n) d) : Fin d → Fin n → F := b ∘ ofFinEmbEquiv.symm s
  have hv (s : powersetCard (Fin n) d) : LinearIndependent F (v s) :=
    b.linearIndependent.comp _ (ofFinEmbEquiv.symm s).injective
  let U (s : powersetCard (Fin n) d) : Gr F n d :=
    ⟨Submodule.span F (Set.range (v s)), by rw [finrank_span_eq_card (hv s), Fintype.card_fin]⟩
  have hspan (s : powersetCard (Fin n) d) : Set.range (v s) = b '' (s : Set (Fin n)) := by
    change Set.range (b ∘ ofFinEmbEquiv.symm s) = _
    rw [Set.range_comp]
    congr 1
    ext i
    exact mem_range_ofFinEmbEquiv_symm_iff_mem s i
  have hinj : Function.Injective U := by
    intro s t hst
    have hu : Submodule.span F (b '' (s : Set (Fin n))) = Submodule.span F (b '' (t : Set (Fin n))) := by
      rw [← hspan s, ← hspan t]
      exact congrArg Subtype.val hst
    have hl (s t : powersetCard (Fin n) d)
        (he : Submodule.span F (b '' (s : Set (Fin n))) = Submodule.span F (b '' (t : Set (Fin n))))
        (i : Fin n) (hi : i ∈ s) : i ∈ t := by
      by_contra hn
      apply b.linearIndependent.notMem_span_image hn
      rw [← he]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    apply Subtype.ext
    ext i
    exact ⟨hl s t hu i, hl t s hu.symm i⟩
  let E : powersetCard (Fin n) d ≃ Fin (n.choose d) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card]
    simp)
  refine ⟨U ∘ E.symm, hinj.comp E.symm.injective, v ∘ E.symm, ?_, ?_⟩
  · intro i
    exact ⟨hv _, rfl⟩
  · exact (exteriorPower.ιMulti_family_linearIndependent_ofBasis F d b).comp _ E.symm.injective

end OMA.S_mo_432533

open OMA.S_mo_432533 in
theorem OMA.solution : type_of% @OMA.S_mo_432533.main := by
  classical
  intro F _ n d hd hnd
  refine ⟨plFamily F n d, ?_, ?_⟩
  · intro N U hU
    by_cases h : N = 0
    · omega
    · have hh : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero h⟩, Finset.mem_univ _⟩
      have hb := hU Finset.univ hh
      have hc : Module.finrank F (⨆ i ∈ (Finset.univ : Finset (Fin N)), (U i).val : Submodule F (Fin n → F)) ≤ n := by
        simpa using Submodule.finrank_le (⨆ i ∈ (Finset.univ : Finset (Fin N)), (U i).val : Submodule F (Fin n → F))
      simp at hb
      omega
  · have := centralLower n d (by omega) hnd
    omega

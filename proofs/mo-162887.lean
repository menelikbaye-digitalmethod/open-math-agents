import OMAStatements.S_mo_162887

open OMA.S_mo_162887 Module Submodule InnerProductSpace
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_162887.main := by
  classical
  intro N M A hA
  have coords (q : OrthonormalBasis (Fin N) ℂ (Space N)) (l : Fin N) (x : Space N) :
      x ∈ initialSpan q l ↔ ∀ i : Fin N, l < i → ⟪q i, x⟫_ℂ = 0 := by
    change x ∈ span ℂ (q.toBasis '' Set.Iic l) ↔ _
    rw [q.toBasis.mem_span_image]
    simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff,
      Set.mem_Iic, q.coe_toBasis_repr_apply, q.repr_apply_apply]
    constructor
    · intro h i hi
      by_contra hn
      exact (not_le_of_gt hi) (h i hn)
    · intro h i hi
      by_contra! hlt
      exact hi (h i hlt)
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q.toBasis, ?_⟩
    intro k j l hl
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    change A k (q a) ∈ initialSpan q l
    apply (coords q l _).mpr
    intro i hi
    apply hq k i a (Or.inr ?_)
    change a.val ≤ j.val at ha
    change l.val < i.val at hi
    omega
  · rintro ⟨b, hb⟩
    have hd : finrank ℂ (Space N) = Fintype.card (Fin N) := Module.finrank_eq_card_basis b
    let q := gramSchmidtOrthonormalBasis hd (b : Fin N → Space N)
    have hq : (q : Fin N → Space N) = gramSchmidtNormed ℂ b := by
      funext i
      apply gramSchmidtOrthonormalBasis_apply
      exact (gramSchmidtNormed_linearIndependent b.linearIndependent).ne_zero i
    have flags (j : Fin N) : initialSpan q j = initialSpan b j := by
      unfold initialSpan
      rw [hq, span_gramSchmidtNormed, span_gramSchmidt_Iic]
    have lower (k : Fin M) (i j : Fin N) (h : j.val + 1 < i.val) :
        ⟪q i, A k (q j)⟫_ℂ = 0 := by
      let l : Fin N := ⟨j.val + 1, lt_trans h i.isLt⟩
      apply (coords q l _).mp _ i h
      rw [flags l]
      apply hb k j l rfl
      rw [← flags j]
      exact Submodule.subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩
    refine ⟨q, ?_⟩
    intro k i j hij
    rcases hij with h | h
    · rw [← hA k, ← inner_conj_symm, lower k j i h, map_zero]
    · exact lower k i j h

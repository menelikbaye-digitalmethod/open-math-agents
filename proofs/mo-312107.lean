import OMAStatements.S_mo_312107

open OMA.S_mo_312107

private theorem avoidZeros {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset (V →ₗ[ℝ] ℝ)) (h : ∀ f ∈ s, ∃ x, f x ≠ 0) :
    ∃ x, ∀ f ∈ s, f x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert g s _ ih =>
    obtain ⟨x, hx⟩ := ih (fun f hf => h f (Finset.mem_insert_of_mem hf))
    obtain ⟨y, hy⟩ := h g (Finset.mem_insert_self g s)
    obtain ⟨t, ht⟩ := ((insert g s).image (fun f => -f x / f y)).exists_notMem
    refine ⟨x + t • y, fun f hf hzero => ?_⟩
    have hz : f x + t * f y = 0 := by simpa using hzero
    by_cases hfy : f y = 0
    · rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact hy hfy
      · exact hx f hf' (by simpa [hfy] using hz)
    · apply ht
      refine Finset.mem_image.mpr ⟨f, hf, ?_⟩
      symm
      exact (eq_div_iff hfy).2 (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_312107.main := by
  classical
  intro n _ parts _
  let W := withinBlockSpan parts
  let U := W.dualCoannihilator
  have hz (p : Placement n) (c : Fin 3) (i j : Fin n) :
      lineDifference c i j p = 0 ↔ lineValue c (p i) = lineValue c (p j) := by
    change lineValue c (p i) - lineValue c (p j) = 0 ↔ _
    exact sub_eq_zero
  have hmem (c : Fin 3) (i j : Fin n) (h : (parts c).r i j) :
      lineDifference c i j ∈ W := Submodule.subset_span ⟨c, i, j, h, rfl⟩
  constructor
  · rintro ⟨p, hp⟩ c i j hij hW
    have hle : W ≤ (Module.Dual.eval ℝ (Placement n) p).ker := by
      apply Submodule.span_le.mpr
      rintro f ⟨a, b, d, hab, rfl⟩
      exact (hz p a b d).2 ((hp a b d).1 hab)
    exact hij ((hp c i j).2 ((hz p c i j).1 (hle hW)))
  · intro h
    let triples := (Finset.univ : Finset (Fin 3 × Fin n × Fin n)).filter
      (fun a => ¬ (parts a.1).r a.2.1 a.2.2)
    let f (a : Fin 3 × Fin n × Fin n) : U →ₗ[ℝ] ℝ :=
      (lineDifference a.1 a.2.1 a.2.2).comp U.subtype
    have hall : ∀ l ∈ triples.image f, ∃ p, l p ≠ 0 := by
      intro l hl
      obtain ⟨⟨c, i, j⟩, ha, rfl⟩ := Finset.mem_image.mp hl
      have hn : ¬ (parts c).r i j := (Finset.mem_filter.mp ha).2
      by_contra! hnz
      apply h c i j hn
      change lineDifference c i j ∈ W
      rw [show W = U.dualAnnihilator from Subspace.dualCoannihilator_dualAnnihilator_eq.symm]
      exact (Submodule.mem_dualAnnihilator _).mpr (fun w hw => hnz ⟨w, hw⟩)
    obtain ⟨p, hp⟩ := avoidZeros (triples.image f) hall
    refine ⟨p.1, fun c i j => ?_⟩
    rw [← hz]
    constructor
    · intro hij
      exact (Submodule.mem_dualCoannihilator p.1).mp p.2 _ (hmem c i j hij)
    · intro he
      by_contra hn
      exact hp (f (c, i, j)) (Finset.mem_image.mpr
        ⟨(c, i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩) he

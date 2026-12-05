import OMAStatements.S_mo_229548
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_229548.main := by
  intro n c hc hc2
  refine ⟨(Finset.univ.powerset.image (fun s : Finset (Fin n) => (s.map Function.Embedding.inl : Finset (Fin n ⊕ Fin n)))) ∪
    (Finset.univ.powerset.image (fun s : Finset (Fin n) => (s.map Function.Embedding.inr : Finset (Fin n ⊕ Fin n)))), ?_, ?_⟩
  · intro A hA
    have hp := Finset.card_toLeft_add_card_toRight (u := A)
    have hpos : 0 < A.card := hA.card_pos
    have hpR : (0:ℝ) < A.card := by exact_mod_cast hpos
    rcases le_total A.toRight.card A.toLeft.card with h | h
    · refine ⟨A.toLeft.map Function.Embedding.inl, ?_, ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, Finset.mem_powerset.2 (Finset.subset_univ _), rfl⟩)
      · intro x hx
        simp only [Finset.mem_map, Finset.mem_toLeft, Function.Embedding.inl_apply] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact ha
      · rw [Finset.card_map]
        have : (A.card : ℝ) ≤ 2 * A.toLeft.card := by exact_mod_cast (by omega : A.card ≤ 2 * A.toLeft.card)
        nlinarith
    · refine ⟨A.toRight.map Function.Embedding.inr, ?_, ?_, ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, Finset.mem_powerset.2 (Finset.subset_univ _), rfl⟩)
      · intro x hx
        simp only [Finset.mem_map, Finset.mem_toRight, Function.Embedding.inr_apply] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact ha
      · rw [Finset.card_map]
        have : (A.card : ℝ) ≤ 2 * A.toRight.card := by exact_mod_cast (by omega : A.card ≤ 2 * A.toRight.card)
        nlinarith
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n)).powerset)  (f := fun s : Finset (Fin n) => (s.map Function.Embedding.inl : Finset (Fin n ⊕ Fin n)))
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n)).powerset)  (f := fun s : Finset (Fin n) => (s.map Function.Embedding.inr : Finset (Fin n ⊕ Fin n)))
    simp only [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at *
    rw [pow_succ]; omega

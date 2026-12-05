import OMAStatements.S_mo_279690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279690.main := by
  intro k
  refine ⟨k + 1, le_rfl,
    fun i j => decide ((i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ (j = i ∨ j = 0))), ?_⟩
  have hc : Fintype.card {j : Fin (k + 1) // j ≠ 0} = k := by
    simp [Fintype.card_subtype_compl]
  refine (Fintype.card_congr ?_).trans hc
  refine
    { toFun := fun σ => ⟨σ.1 0, ?_⟩
      invFun := fun j => ⟨Equiv.swap 0 j.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have := σ.2 0
    simpa using this
  · intro i
    have hj := j.2
    by_cases hi : i = 0
    · subst hi
      simpa using hj
    · by_cases hij : i = j.1
      · subst hij
        simp [hi]
      · rw [Equiv.swap_apply_of_ne_of_ne hi hij]
        simp [hi]
  · intro σ
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have hσ : ∀ i, (i = 0 ∧ σ.1 i ≠ 0) ∨ (i ≠ 0 ∧ (σ.1 i = i ∨ σ.1 i = 0)) := by
      intro i
      have := σ.2 i
      simpa using this
    have h0 : σ.1 0 ≠ 0 := by
      rcases hσ 0 with h | h
      · exact h.2
      · exact absurd rfl h.1
    have h1 : σ.1 (σ.1 0) = 0 := by
      rcases hσ (σ.1 0) with h | h
      · exact absurd h.1 h0
      · rcases h.2 with h2 | h2
        · exact absurd (σ.1.injective h2) h0
        · exact h2
    show Equiv.swap 0 (σ.1 0) i = σ.1 i
    by_cases hi : i = 0
    · subst hi
      simp
    · by_cases hij : i = σ.1 0
      · rw [hij, Equiv.swap_apply_right, h1]
      · rw [Equiv.swap_apply_of_ne_of_ne hi hij]
        rcases hσ i with h | h
        · exact absurd h.1 hi
        · rcases h.2 with h2 | h2
          · exact h2.symm
          · exact absurd (σ.1.injective (h2.trans h1.symm)) hij
  · intro j
    apply Subtype.ext
    simp

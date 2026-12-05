import OMAStatements.S_mo_380336
import Mathlib

namespace OMA.S_mo_380336

private theorem w_main :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Colorable 2 ∧ (∀ v, (L v).card = 2) ∧
      ¬ ∃ c : Fin 3 ⊕ Fin 3 → ℕ, (∀ v, c v ∈ L v) ∧
        ∀ u v, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v → c u ≠ c v := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun v => Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) v) ?_⟩
    intro u v huv
    rcases u with i | i <;> rcases v with j | j <;> simp [completeBipartiteGraph] at huv ⊢
  · intro v
    rcases v with i | i <;> fin_cases i <;> decide
  · rintro ⟨c, hc, hadj⟩
    have hl0 : c (Sum.inl 0) = 1 ∨ c (Sum.inl 0) = 2 := by
      have := hc (Sum.inl 0); simp [L] at this; exact this
    have hl1 : c (Sum.inl 1) = 1 ∨ c (Sum.inl 1) = 3 := by
      have := hc (Sum.inl 1); simp [L] at this; exact this
    have hl2 : c (Sum.inl 2) = 2 ∨ c (Sum.inl 2) = 3 := by
      have := hc (Sum.inl 2); simp [L] at this; exact this
    have hr0 : c (Sum.inr 0) = 1 ∨ c (Sum.inr 0) = 2 := by
      have := hc (Sum.inr 0); simp [L] at this; exact this
    have hr1 : c (Sum.inr 1) = 1 ∨ c (Sum.inr 1) = 3 := by
      have := hc (Sum.inr 1); simp [L] at this; exact this
    have hr2 : c (Sum.inr 2) = 2 ∨ c (Sum.inr 2) = 3 := by
      have := hc (Sum.inr 2); simp [L] at this; exact this
    have hne : ∀ i j : Fin 3, c (Sum.inl i) ≠ c (Sum.inr j) := fun i j =>
      hadj (Sum.inl i) (Sum.inr j) (Or.inl ⟨rfl, rfl⟩)
    rcases hl0 with h0 | h0 <;> rcases hl1 with h1 | h1 <;> rcases hl2 with h2 | h2
    · rcases hr0 with r | r
      · exact hne 0 0 (by omega)
      · exact hne 2 0 (by omega)
    · rcases hr1 with r | r
      · exact hne 0 1 (by omega)
      · exact hne 2 1 (by omega)
    · rcases hr1 with r | r
      · exact hne 0 1 (by omega)
      · exact hne 1 1 (by omega)
    · rcases hr1 with r | r
      · exact hne 0 1 (by omega)
      · exact hne 1 1 (by omega)
    · rcases hr0 with r | r
      · exact hne 1 0 (by omega)
      · exact hne 0 0 (by omega)
    · rcases hr0 with r | r
      · exact hne 1 0 (by omega)
      · exact hne 0 0 (by omega)
    · rcases hr2 with r | r
      · exact hne 0 2 (by omega)
      · exact hne 1 2 (by omega)
    · rcases hr2 with r | r
      · exact hne 0 2 (by omega)
      · exact hne 1 2 (by omega)

end OMA.S_mo_380336

theorem OMA.solution : type_of% @OMA.S_mo_380336.main := OMA.S_mo_380336.w_main

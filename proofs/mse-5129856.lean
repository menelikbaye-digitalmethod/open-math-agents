import OMAStatements.S_mse_5129856
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_5129856.main := by
  intro h
  unfold OMA.S_mse_5129856.count
  have key : (Finset.univ.filter (@OMA.S_mse_5129856.collides h)) =
      ((Finset.univ : Finset (Fin h → Bool)) ×ˢ ({(false,false),(true,true)} : Finset (Bool × Bool))) ∪
      (({fun _ => false} : Finset (Fin h → Bool)) ×ˢ ({(false,true),(true,false)} : Finset (Bool × Bool))) := by
    ext ⟨f, x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    unfold OMA.S_mse_5129856.collides OMA.S_mse_5129856.bit
    constructor
    · intro hc
      cases x <;> cases y <;> simp at hc ⊢
      · funext i
        exact hc i
      · funext i
        exact hc i
    · rintro (hxy | ⟨hf, hxy⟩)
      · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · subst hf
        simp
  rw [key, Finset.card_union_of_disjoint]
  · simp [Finset.card_product]
  · rw [Finset.disjoint_product]
    right
    decide

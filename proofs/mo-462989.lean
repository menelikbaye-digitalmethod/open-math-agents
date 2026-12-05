import OMAStatements.S_mo_462989
import Mathlib

def G : SimpleGraph ℤ where
  Adj i j := i ≠ j ∧ 0 ≤ i ∧ 0 ≤ j

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462989.main) := fun h => by
  obtain ⟨σ, h0, _⟩ := h ℤ G 0 (-1) ⟨⟨⟨fun x => ⟨x - 1, fun _ => x.2 (by omega)⟩, fun x => ⟨x + 1, fun _ => x.2 (by omega)⟩, fun x => by simp, fun x => by simp⟩, @fun a b => (by
    have : (a:ℤ) ≠ 0 := a.2; have : (b:ℤ) ≠ 0 := b.2; simp [G]; omega)⟩⟩
  have := (σ.map_rel_iff.2 (show G.Adj 0 1 by simp [G])).2.1
  omega

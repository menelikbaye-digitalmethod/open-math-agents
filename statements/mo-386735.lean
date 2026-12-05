import Mathlib

namespace OMA.S_mo_386735

abbrev Graph := SimpleGraph (Fin 40)

def stronglyRegular (G : Graph) : Prop := by
  classical
  exact ∃ k l m : ℕ, 0 < k ∧ k < 39 ∧ G.IsSRGWith 40 k l m

noncomputable def rows (G : Graph) (e : Equiv.Perm (Fin 40)) : List (List Bool) := by
  classical
  exact List.ofFn fun i => List.ofFn fun j => decide (G.Adj (e i) (e j))

theorem main : ∃ name : Graph → List (List Bool),
    (∀ G, stronglyRegular G → IsLeast (Set.range (rows G)) (name G)) ∧
    ∀ G H, stronglyRegular G → stronglyRegular H →
      (name G = name H ↔ Nonempty (G ≃g H)) := by
  sorry

end OMA.S_mo_386735

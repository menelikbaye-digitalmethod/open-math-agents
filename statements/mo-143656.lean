import Mathlib

/-!
# Six-colorability of a union of three layers of four-cliques

Source: https://mathoverflow.net/questions/143656.

Each layer labels the vertices by their cliques and has four vertices per
label. The ordered triple of labels distinguishes the vertices. Two
different vertices are adjacent exactly when they share a layer label.
-/

namespace OMA.S_mo_143656

theorem main :
    ∀ (k : ℕ) (layer : Fin 3 → Fin (4 * k) → Fin k),
      (∀ i a, Nat.card {v // layer i v = a} = 4) →
      Function.Injective (fun v i => layer i v) →
      ∃ color : Fin (4 * k) → Fin 6,
        ∀ i v w, v ≠ w → layer i v = layer i w → color v ≠ color w := by
  sorry

end OMA.S_mo_143656

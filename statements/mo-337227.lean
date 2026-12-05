import Mathlib

/-!
# Stabbing four-element subsets under dihedral permutations

Source: https://mathoverflow.net/questions/337227
Author: domotorp

The vertices are residues modulo n. Rotations act by s ↦ a + s and
reflections by s ↦ a - s. Each image of S must meet X. Multiplying the
strict size bound by two avoids rounding n / 2.
-/

namespace OMA.S_mo_337227

theorem main :
    ∀ n : ℕ, 0 < n → ∀ S : Finset (ZMod n), S.card = 4 →
      ∃ X : Finset (ZMod n), 2 * X.card < n ∧
        ∀ a : ZMod n,
          (∃ s ∈ S, a + s ∈ X) ∧ (∃ s ∈ S, a - s ∈ X) := by
  sorry

end OMA.S_mo_337227

import Mathlib

/-!
# Higher-order Lucas recurrences

Source: https://mathoverflow.net/questions/446284

The fundamental sequences are the integer solutions with unit coordinate vectors as their
initial values. At order three, the coefficients of the recurrence are `R, -Q, P` in
ascending order for the characteristic polynomial `X³ - P X² + Q X - R`.
The addition law expresses every translated solution in the same basis, with coefficients
given by its consecutive values at the translation index. It applies in particular to
pairs of fundamental sequences and to the cubic recurrence.
-/

namespace OMA.S_mo_446284

noncomputable def fundamental (E : LinearRecurrence ℤ) (i : Fin E.order) : ℕ → ℤ :=
  E.mkSol (Pi.single i 1)

theorem main : ∀ E : LinearRecurrence ℤ,
    (∀ i, E.IsSolution (fundamental E i)) ∧
    (∀ u : ℕ → ℤ, E.IsSolution u →
      (∃! c : Fin E.order → ℤ, ∀ n, u n = ∑ i, c i * fundamental E i n) ∧
      ∀ m n : ℕ, u (m + n) = ∑ i : Fin E.order, u (m + i) * fundamental E i n) := by
  sorry

end OMA.S_mo_446284

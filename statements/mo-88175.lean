import Mathlib

/-!
# Every positive integer is the class number of some number field

Source: https://mathoverflow.net/questions/88175
Credit: @MBMMurad

For an algebraic number α let g(α) = h(ℚ(α)) be the class number of the number field ℚ(α). The asker
asks whether g is surjective onto the positive integers, "equivalently, whether for a given positive
integer n does there exist a number field K = ℚ(α) such that h(K) = n?", and says the answer seems
almost surely yes. We state the positive answer. (The follow-up asking for an explicit construction
of α is not formalized.)

Conventions: every number field has the form ℚ(α) (primitive element theorem), so we quantify over
number fields `K : Type` with Mathlib's `NumberField.classNumber`, the order of the class group of
the ring of integers.
-/

namespace OMA.S_mo_88175

/-- For every `n ≥ 1` there is a number field with class number `n`. -/
theorem main : ∀ n : ℕ, 0 < n →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), NumberField.classNumber K = n := by
  sorry

end OMA.S_mo_88175

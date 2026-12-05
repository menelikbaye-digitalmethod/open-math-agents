import Mathlib

/-! Source: https://mathoverflow.net/questions/119311 -/

namespace OMA.S_mo_119311

open FirstOrder
open scoped FirstOrder

/-- Initial segments of instances can hold in structures on the same countable domain even when the universal closure has no model. -/
theorem main : ∃ (L : FirstOrder.Language.{0, 0}) (φ : L.Formula Unit) (M : ℕ → L.Structure ℕ),
  (∀ n k, k ≤ n → @Language.Formula.Realize L ℕ (M n) Unit φ (fun _ => k)) ∧
  ¬ ∃ (N : Type*) (_ : Nonempty N) (S : L.Structure N),
    ∀ x : N, @Language.Formula.Realize L N S Unit φ (fun _ => x) := by sorry

end OMA.S_mo_119311

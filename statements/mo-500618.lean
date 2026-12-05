import Mathlib

/-!
The question asks for a weak Phragmén–Lindelöf principle for meromorphic functions. Phragmén–Lindelöf
extends the maximum modulus principle to unbounded domains; this file states the bounded case it
extends: if f is complex differentiable on a bounded set U and continuous on its closure, with
|f| ≤ C on the boundary of U, then |f| ≤ C on the whole closure of U.

Source: https://mathoverflow.net/questions/500618
-/

namespace OMA.S_mo_500618

/-- The maximum modulus principle on bounded sets. -/
theorem main : ∀ (f : ℂ → ℂ) (U : Set ℂ), Bornology.IsBounded U → DiffContOnCl ℂ f U →
    ∀ C : ℝ, (∀ z ∈ frontier U, ‖f z‖ ≤ C) → ∀ z ∈ closure U, ‖f z‖ ≤ C := by
  sorry

end OMA.S_mo_500618

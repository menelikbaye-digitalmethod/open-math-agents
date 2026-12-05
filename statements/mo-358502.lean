import Mathlib

/-!
The question reports statistics on abc triples below 10^18. This file states the polynomial analogue
of the abc conjecture, which is a theorem, the Mason–Stothers theorem: if a + b + c = 0 for nonzero
coprime polynomials over a field, then either all three have zero derivative or each has degree less
than the degree of rad(abc).

Source: https://mathoverflow.net/questions/358502
-/

namespace OMA.S_mo_358502

open Polynomial UniqueFactorizationMonoid

/-- The Mason–Stothers theorem. -/
theorem main : ∀ (k : Type) [Field k] [DecidableEq k] (a b c : Polynomial k), a ≠ 0 → b ≠ 0 → c ≠ 0 →
    IsCoprime a b → a + b + c = 0 →
    (a.natDegree + 1 ≤ (radical (a * b * c)).natDegree ∧
      b.natDegree + 1 ≤ (radical (a * b * c)).natDegree ∧
      c.natDegree + 1 ≤ (radical (a * b * c)).natDegree) ∨
      (derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0) := by
  sorry

end OMA.S_mo_358502

import Mathlib

/-!
# Connectedness and idempotents of the ring of continuous functions

Source: https://mathoverflow.net/questions/99685
Credit: @yhay81

The question opens with the following theorem, quoted as a simple and well-known connection
between the ring `C(X)` of continuous real-valued functions on `X` and the topology of `X`:
the topological space `X` is connected iff the ring `C(X)` has no idempotent element other
than `0` and `1`. That theorem is stated here, for an arbitrary topological space `X`.

Connectedness is taken in the sense that allows the empty space (`PreconnectedSpace`: `X` is
not the union of two disjoint nonempty open sets). For the empty space `C(X)` is the zero ring,
whose only idempotent is `0 = 1`, so the theorem needs this convention; for nonempty `X` it is
the usual notion.

Not stated here: the questions Q1 and Q2 about zero-dimensional spaces and ring isomorphisms
`C(X) ≅ C(Y)` and `C_b(X) ≅ C_b(Y)`, which the question goes on to ask.
-/

namespace OMA.S_mo_99685

/-- `X` is connected iff `0` and `1` are the only idempotents of the ring `C(X, ℝ)`. -/
theorem main : ∀ (X : Type) [TopologicalSpace X],
    PreconnectedSpace X ↔ ∀ e : C(X, ℝ), e * e = e → e = 0 ∨ e = 1 := by
  sorry

end OMA.S_mo_99685

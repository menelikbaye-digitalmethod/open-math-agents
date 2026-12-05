import Mathlib

/-!
# MathOverflow 201945: On compactness in $C(X)$

Source: https://mathoverflow.net/questions/201945
Credit: @YevhenDiachenko0

The post first asks, open-endedly, what can be said about a Tychonoff space `X` in which every
relatively compact family in `C(X)` is equicontinuous, and then asks one precise yes/no question,
which is the claim stated here: for a Tychonoff space `X`, if `E` is an absolutely convex
(`a E + b E ⊆ E` whenever `|a| + |b| ≤ 1`) relatively compact subset of `C(X)` with the
compact-open topology, is `f_E(x) = sup_{f ∈ E} f(x)` continuous on `X`?

Conventions: scalar functions are real-valued; Tychonoff is Mathlib's `T35Space`; `C(X, ℝ)` carries
Mathlib's compact-open topology; relatively compact means the closure is compact; the supremum is
`sSup` of the set of values (pointwise bounded above when the closure of `E` is compact; for empty
`E` it is the junk value `0`).
-/

namespace OMA.S_mo_201945

theorem main : ∀ (X : Type) [TopologicalSpace X] [T35Space X] (E : Set C(X, ℝ)),
    (∀ a b : ℝ, |a| + |b| ≤ 1 → ∀ f ∈ E, ∀ g ∈ E, a • f + b • g ∈ E) →
    IsCompact (closure E) →
    Continuous (fun x : X => sSup ((fun f : C(X, ℝ) => f x) '' E)) := by
  sorry

end OMA.S_mo_201945

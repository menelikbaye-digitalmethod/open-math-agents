import Mathlib

/-!
# MathOverflow 501062: For what cardinality is the cofinite topology on a set symmetrizable?

Source: https://mathoverflow.net/questions/501062
Credit: @YevhenDiachenko0

A symmetric on a set `X` is a function `d : X × X → [0, ∞)` with `d x y = 0 ↔ x = y` and
`d x y = d y x`. A topological space is symmetrizable if some symmetric `d` satisfies: `U` is open
if and only if every `x ∈ U` has an `ε > 0` with `{y | d x y < ε} ⊆ U`.
The question asks for which cardinalities of `X` the cofinite topology on `X` is symmetrizable
(the post records that it is for finite sets and for cardinalities `ℵ₀`, `ℵ₁` and `𝔠`).
The statement below gives the answer: for every set `X`, of any cardinality (any universe).
`CofiniteTopology X` is Mathlib's copy of `X` carrying the cofinite topology (a set is open iff it
is empty or has finite complement); `d` takes real values and is required to be nonnegative.
-/

namespace OMA.S_mo_501062

theorem main : ∀ (X : Type*), ∃ d : CofiniteTopology X → CofiniteTopology X → ℝ,
    (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
    ∀ U : Set (CofiniteTopology X), IsOpen U ↔
      ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ {y | d x y < ε} ⊆ U := by
  sorry

end OMA.S_mo_501062

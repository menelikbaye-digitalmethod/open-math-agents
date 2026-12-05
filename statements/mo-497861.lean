import Mathlib

/-!
# MathOverflow 497861: Basic sequences in biduals of normed spaces

Source: https://mathoverflow.net/questions/497861
Credit: @YevhenDiachenko0

Let `X` be a Banach space (over `ℝ` or `ℂ`, i.e. an `RCLike` field) and `(x n)` a basic sequence in
`X` (a Schauder basis of its closed linear span). The question asks whether `(x n)`, regarded as a
sequence in the bidual `X**` via the canonical embedding, is always a weak*-basic sequence there.
`main` asserts this for all `X` and all basic sequences. Conventions: `IsBasicSeq` is the textbook
definition (every element of the closed linear span has a unique norm-convergent expansion
`∑ a i • x i`, partial sums over `i < n`). Weak*-basic is taken in the standard sense of a weak*
Schauder basis of the weak*-closed linear span: every element of the weak* closure of the span has
a unique weak*-convergent expansion; the weak* topology of `X** = (X*)*` is Mathlib's
`WeakDual 𝕜 (StrongDual 𝕜 X)`. The Johnson-Rosenthal formulation (biorthogonal `f i` in `X*` with
`F = w*-lim ∑ F (f i) • x i` for all `F` in the weak* closure of the span) implies this one
(evaluate an expansion at `f j` to get uniqueness), so a refutation of `main` refutes that
formulation as well. The canonical basis of `c₀` (the asker's example) satisfies `main`'s conclusion.
-/

namespace OMA.S_mo_497861

open Filter Topology

/-- `x` is a basic sequence: a Schauder basis of its closed linear span, i.e. every element of the
closed linear span has a unique norm-convergent expansion `∑ a i • x i`. -/
def IsBasicSeq (𝕜 : Type) [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : ℕ → X) : Prop :=
  ∀ y ∈ (Submodule.span 𝕜 (Set.range x)).topologicalClosure,
    ∃! a : ℕ → 𝕜, Tendsto (fun n => ∑ i ∈ Finset.range n, a i • x i) atTop (𝓝 y)

/-- `φ` is a weak*-basic sequence in the dual of `Y`: a weak* Schauder basis of its weak*-closed
linear span, i.e. every element of the weak* closure of the linear span has a unique
weak*-convergent expansion `∑ a i • φ i`. -/
def IsWeakStarBasicSeq (𝕜 : Type) [RCLike 𝕜] {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (φ : ℕ → WeakDual 𝕜 Y) : Prop :=
  ∀ F ∈ closure (Submodule.span 𝕜 (Set.range φ) : Set (WeakDual 𝕜 Y)),
    ∃! a : ℕ → 𝕜, Tendsto (fun n => ∑ i ∈ Finset.range n, a i • φ i) atTop (𝓝 F)

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (x : ℕ → X), IsBasicSeq 𝕜 x →
    IsWeakStarBasicSeq 𝕜
      (fun n => StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 X (x n))) := by
  sorry

end OMA.S_mo_497861

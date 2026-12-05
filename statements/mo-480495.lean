import Mathlib

/-!
# On the non-existence of a boundedly complete basic sequence

Source: https://mathoverflow.net/questions/480495 (C Stuart, CC BY-SA 4.0).
Credit: @jeremyfo

The source: is there a Banach space `X` with the property that neither `X` nor its dual `X'`
has a boundedly complete basic sequence?

`main` states that such a space exists, as the question is asked. A negative answer (in every
infinite-dimensional Banach space, the space or its dual has a boundedly complete basic
sequence) is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* `X` is infinite-dimensional. A finite-dimensional space has no basic sequence at all, so
  without this the question would be trivial. The comments of the source discuss it for
  infinite-dimensional spaces only.
* The scalar field is not named in the source. The real field is chosen here.
* A basic sequence is a sequence which is a Schauder basis of its closed linear span. The
  Schauder basis is Mathlib's `SchauderBasis`: every vector `y` of the closed span is the sum
  of the series `∑ f n y • x n`, norm convergent in the order of the indices, where the `f n`
  are continuous coordinate functionals biorthogonal to the `x n`. In a Banach space this
  agrees with the classical definition by unique expansions, because the coordinate
  functionals of a basis of a Banach space are automatically continuous.
* A basic sequence is boundedly complete if the series `∑ a n • x n` converges whenever its
  partial sums are bounded in norm.
* The dual `X'` is the Banach space of continuous linear functionals with the operator norm.
* The space is taken in `Type`. The properties involved are invariant under linear isometric
  isomorphism, so the universe does not matter.
-/

namespace OMA.S_mo_480495

universe u

/-- The `n`-th partial sum `∑ i < n, a i • x i`. -/
noncomputable def partialSum {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (a : ℕ → ℝ) (n : ℕ) : E :=
  ∑ i ∈ Finset.range n, a i • x i

/-- `x` is a basic sequence: it is (the sequence of vectors of) a Schauder basis of its closed
linear span. -/
def IsBasicSequence {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℕ → E) : Prop :=
  ∃ b : SchauderBasis ℝ (Submodule.span ℝ (Set.range x)).topologicalClosure,
    ∀ n : ℕ, ((b n : (Submodule.span ℝ (Set.range x)).topologicalClosure) : E) = x n

/-- `x` is boundedly complete: every series `∑ a n • x n` with bounded partial sums
converges. -/
def IsBoundedlyComplete {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℕ → E) :
    Prop :=
  ∀ a : ℕ → ℝ, (∃ C : ℝ, ∀ n : ℕ, ‖partialSum x a n‖ ≤ C) →
    ∃ y : E, Filter.Tendsto (partialSum x a) Filter.atTop (nhds y)

/-- `E` has a boundedly complete basic sequence. -/
def HasBoundedlyCompleteBasicSequence (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Prop :=
  ∃ x : ℕ → E, IsBasicSequence x ∧ IsBoundedlyComplete x

theorem main :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
      ¬ FiniteDimensional ℝ X ∧
      ¬ HasBoundedlyCompleteBasicSequence X ∧
      ¬ HasBoundedlyCompleteBasicSequence (StrongDual ℝ X) := by
  sorry

end OMA.S_mo_480495

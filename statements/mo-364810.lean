import Mathlib

/-!
# Image of function contains identity elements

Source: https://mathoverflow.net/questions/364810
Credit: @MBMMurad

The question: let `U` be the set of all nonempty subsets of `[0,1]` that are a union of finitely
many closed intervals (an "interval" that is a single point does not count), and let
`f : U × U → U` satisfy, for all `A, B ∈ U`:
(a) `f(A,B) ≠ [0,1]`;
(b) `f(A,B) ∩ A ≠ ∅` and `f(A,B) ∩ B ≠ ∅`;
(c) the length (Lebesgue measure) of `f(X,B) ∩ A` is maximized at `X = A`, and the length of
    `f(A,X) ∩ B` is maximized at `X = B`.
"Is it true that the image of f must be equal to the set {A | f(A,A) = A}?" The asker notes that
the original question (whether such an `f` exists at all) is unsolved, and that this claim was made
in a comment there without a known proof. No answer has been posted.

Formalization notes:
* `U` is the subtype of sets `S ⊆ [0,1]` that are nonempty unions of finitely many closed
  intervals `[a i, b i]` with `a i < b i`.
* In (c) the maximum need not be unique (the asker confirms this in the comments):
  `volume (f (X, B) ∩ A) ≤ volume (f (A, B) ∩ A)` for every `X ∈ U`, and symmetrically.
* `main` says that every `f` with (a), (b), (c) has image exactly `{A | f (A, A) = A}`; like the
  question, it holds vacuously if no such `f` exists.
-/

namespace OMA.S_mo_364810

open MeasureTheory

/-- `S` is a nonempty subset of `[0, 1]` that is a union of finitely many closed intervals, none of
them a single point. -/
def IsAdmissible (S : Set ℝ) : Prop :=
  S.Nonempty ∧ S ⊆ Set.Icc 0 1 ∧
    ∃ (n : ℕ) (a b : Fin n → ℝ), (∀ i, a i < b i) ∧ S = ⋃ i, Set.Icc (a i) (b i)

/-- The set `U` of the question. -/
abbrev U : Type := {S : Set ℝ // IsAdmissible S}

/-- Conditions (a), (b) and (c) of the question. -/
def Good (f : U × U → U) : Prop :=
  ∀ A B : U,
    (f (A, B)).1 ≠ Set.Icc 0 1 ∧
    ((f (A, B)).1 ∩ A.1).Nonempty ∧ ((f (A, B)).1 ∩ B.1).Nonempty ∧
    (∀ X : U, volume ((f (X, B)).1 ∩ A.1) ≤ volume ((f (A, B)).1 ∩ A.1)) ∧
    (∀ X : U, volume ((f (A, X)).1 ∩ B.1) ≤ volume ((f (A, B)).1 ∩ B.1))

/-- Every `f` with (a), (b) and (c) has image `{A | f (A, A) = A}`. -/
theorem main : ∀ f : U × U → U, Good f → Set.range f = {A | f (A, A) = A} := by
  sorry

end OMA.S_mo_364810

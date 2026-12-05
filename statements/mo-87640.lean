import Mathlib

/-!
# Does antidifferentiability of continuous functions imply Dedekind completeness?

Source: https://mathoverflow.net/questions/87640
Credit: @0jz

James Propp's question. Let `R` be an ordered field and `I = {x ∈ R | a < x < b}` for
some `a < b`. Define `R`-continuity and `R`-differentiability for functions `f : I → R`
by replacing every reference to the real numbers in the standard real-analysis
definitions by a reference to `R`. Say `R` has *The Property* if every `R`-continuous
`f : I → R` has an `R`-differentiable primitive `F : I → R` with `F' = f`.

The QUESTION: can a non-Archimedean ordered field have The Property?

Formalization notes:
* An ordered field is stated with Mathlib's current unbundled hierarchy as
  `[Field R] [LinearOrder R] [IsStrictOrderedRing R]`.
* `Interval R a b` is the open interval as a subtype; `ContinuousIn` is the literal
  `ε`-`δ` definition with `ε, δ` quantified over `R`, and `HasDerivIn` is the literal
  difference-quotient definition of the derivative with the tolerance in `R`.
* `Near u v` (for `0 < v`) spells `|u| < v` as `-v < u ∧ u < v`, avoiding any
  dependency on an absolute-value instance.
* `HasAntiderivProperty R` is The Property, for every open interval of `R`.
* `main` states the QUESTION as: not every ordered field is Archimedean or lacks The
  Property — i.e. some non-Archimedean ordered field has The Property.

Formalization: AI-generated (OpenCode, model GLM-5.3), submitted by @0jz.
-/

namespace OMA.S_mo_87640

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `Near u v` is `|u| < v` (for `0 < v`), spelled without an absolute value. -/
def Near (u v : R) : Prop := -v < u ∧ u < v

/-- The open interval `{x | a < x < b}` of the question, as a subtype of `R`. -/
abbrev Interval (a b : R) := {x : R // a < x ∧ x < b}

/-- `R`-continuity: the standard `ε`-`δ` definition with every reference to the real
numbers replaced by `R`. -/
def ContinuousIn {a b : R} (f : Interval a b → R) : Prop :=
  ∀ x : Interval a b, ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧
    ∀ y : Interval a b, Near ((y : R) - (x : R)) δ → Near (f y - f x) ε

/-- `R`-differentiability of `F` at `x` with derivative `f x`: the difference quotient
is `ε`-close to `f x` for all nearby `y ≠ x`, with `ε, δ` in `R`. -/
def HasDerivIn {a b : R} (F f : Interval a b → R) (x : Interval a b) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧
    ∀ y : Interval a b, y ≠ x → Near ((y : R) - (x : R)) δ →
      Near ((F y - F x) / ((y : R) - (x : R)) - f x) ε

/-- The Property of the question: every `R`-continuous function on an open interval
of `R` has an `R`-antiderivative there. -/
def HasAntiderivProperty (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    Prop :=
  ∀ a b : R, a < b → ∀ f : Interval a b → R, ContinuousIn f →
    ∃ F : Interval a b → R, ∀ x : Interval a b, HasDerivIn F f x

/-- The QUESTION of MathOverflow 87640: can a non-Archimedean ordered field have The
Property? (Stated as: it is not the case that every ordered field is Archimedean or
lacks The Property.) -/
theorem main :
    ¬ ∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R],
      Archimedean R ∨ ¬ HasAntiderivProperty R := by
  sorry

end OMA.S_mo_87640

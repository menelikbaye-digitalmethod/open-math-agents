import Mathlib

/-!
# Property (V₁) for Banach spaces

Source: https://mathoverflow.net/questions/391112 (Onur Oktay, CC BY-SA 4.0).
Credit: @jeremyfo

The source: Räbiger, in his doctoral thesis, defined property `(V₁)` as follows: a Banach
space `X` has property `(V₁)` if every unconditionally converging operator `T : X → c₀` is
weakly compact. It is worth to remember that a Banach space `X` has property `(V)` if and only
if every unconditionally converging operator `T : X → ℓ^∞` is weakly compact. Is there a
Banach space that has property `(V₁)` but not property `(V)`?

`main` states that such a space exists. A proof that property `(V₁)` implies property `(V)`
is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Banach spaces are over the real numbers, and operators are bounded linear maps.
* A series `∑ xₙ` in `X` is weakly unconditionally Cauchy when `∑ |f(xₙ)| < ∞` for every
  `f ∈ X*`. An operator is unconditionally converging when it sends weakly unconditionally
  Cauchy series to unconditionally convergent series (Mathlib's `Summable`, which is
  unconditional summability).
* An operator is weakly compact when the image of the closed unit ball is relatively weakly
  compact, that is, its weak closure is weakly compact (Mathlib's `WeakSpace`).
* `c₀` is Mathlib's `C₀(ℕ, ℝ)` and `ℓ^∞` is Mathlib's `lp` with exponent `∞`. Property `(V)`
  is taken in the form given by the source, with operators into `ℓ^∞`.

Status (not part of the statement): the source records this as a problem that still seems to
be open; no answer was posted.
-/

namespace OMA.S_mo_391112

open ZeroAtInfty

universe u

/-- `T` is an unconditionally converging operator: it sends weakly unconditionally Cauchy
series to unconditionally convergent series. -/
def IsUnconditionallyConverging {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) : Prop :=
  ∀ x : ℕ → X, (∀ f : X →L[ℝ] ℝ, Summable fun n => |f (x n)|) → Summable fun n => T (x n)

/-- `T` is a weakly compact operator: the image of the closed unit ball has weakly compact
weak closure. -/
def IsWeaklyCompactOperator {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) : Prop :=
  IsCompact (closure (toWeakSpace ℝ Y '' (T '' Metric.closedBall (0 : X) 1)))

/-- Property `(V₁)`: every unconditionally converging operator into `c₀` is weakly compact. -/
def HasPropertyV1 (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ T : X →L[ℝ] C₀(ℕ, ℝ), IsUnconditionallyConverging T → IsWeaklyCompactOperator T

/-- Property `(V)`, in the form of the source: every unconditionally converging operator into
`ℓ^∞` is weakly compact. -/
def HasPropertyV (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ T : X →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤,
    IsUnconditionallyConverging T → IsWeaklyCompactOperator T

theorem main :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
      HasPropertyV1 X ∧ ¬ HasPropertyV X := by
  sorry

end OMA.S_mo_391112

import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Basic

/-!
# Left-cancellable vs. two-sided cancellable elements in power semigroups

Source: https://mathoverflow.net/questions/195523/certain-conditions-on-cancellative-semigroups

For a semigroup `S`, let `P(S)` denote the power semigroup of `S`, consisting of all nonempty
subsets of `S` under elementwise multiplication `A * B = {a * b | a ∈ A, b ∈ B}`.

Consider two conditions on `S`:
- `(P1)` Every left-cancellable element of `P(S)` is a singleton.
- `(P2)` Every (two-sided) cancellable element of `P(S)` is a singleton.

MathOverflow 195523 asks whether `(P1)` and `(P2)` are equivalent (for general, left-cancellative,
or cancellative semigroups). Here we formalize the sharpest version: whether `(P1)` and `(P2)` are
equivalent for all cancellative semigroups `S`.
-/

namespace OMA.S_mo_195523

/-- Elementwise product `A * B = {a * b | a ∈ A, b ∈ B}` of subsets of a semigroup. -/
def setMul {S : Type*} [Mul S] (A B : Set S) : Set S :=
  {z | ∃ a ∈ A, ∃ b ∈ B, a * b = z}

/-- A nonempty subset `A` of `S` is left-cancellable in the power semigroup `P(S)`. -/
def IsLeftCancellableInPower {S : Type*} [Mul S] (A : Set S) : Prop :=
  A.Nonempty ∧ ∀ B C : Set S, B.Nonempty → C.Nonempty → setMul A B = setMul A C → B = C

/-- A nonempty subset `A` of `S` is right-cancellable in the power semigroup `P(S)`. -/
def IsRightCancellableInPower {S : Type*} [Mul S] (A : Set S) : Prop :=
  A.Nonempty ∧ ∀ B C : Set S, B.Nonempty → C.Nonempty → setMul B A = setMul C A → B = C

/-- A nonempty subset `A` of `S` is (two-sided) cancellable in the power semigroup `P(S)`. -/
def IsCancellableInPower {S : Type*} [Mul S] (A : Set S) : Prop :=
  IsLeftCancellableInPower A ∧ IsRightCancellableInPower A

/-- Condition `(P1)`: every left-cancellable element of `P(S)` is a singleton. -/
def P1 (S : Type*) [Mul S] : Prop :=
  ∀ A : Set S, IsLeftCancellableInPower A → ∃ x : S, A = {x}

/-- Condition `(P2)`: every cancellable element of `P(S)` is a singleton. -/
def P2 (S : Type*) [Mul S] : Prop :=
  ∀ A : Set S, IsCancellableInPower A → ∃ x : S, A = {x}

/-- MathOverflow 195523: Are conditions `(P1)` and `(P2)` equivalent for every cancellative
semigroup `S`? -/
theorem main :
    ∀ (S : Type) [Semigroup S] [IsCancelMul S], P1 S ↔ P2 S := by
  sorry

end OMA.S_mo_195523

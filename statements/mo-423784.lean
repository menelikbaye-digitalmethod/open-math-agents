import Mathlib

/-!
# Is every first-countable symmetrizable space perfect?

Source: https://mathoverflow.net/questions/423784
Credit: @0jz

Taras Banakh's question (June 2022). A *symmetric* on a set `X` is a function
`d : X × X → [0, ∞)` with `d x y = 0 ↔ x = y` and `d x y = d y x`. A topological space is
*symmetrizable* if some symmetric `d` generates the topology in the sense that `U` is open
iff every `x ∈ U` has some `d`-ball `B_d(x, ε)` inside `U`. It is *perfect* if every closed
set is a `Gδ` set. The question asks:

* Problem 1: is every first-countable symmetrizable space perfect?
* Problem 2: is every second-countable symmetrizable space perfect?

(`main` states both. The known Fact — every symmetrizable first-countable *Hausdorff* space
is perfect — is context, not part of `main`.)

Formalization notes:
* The question's definition of symmetrizable reads "for every `x ∈ X`" where, for the
  definition to be the intended one (and to match the Fact it proves), it must be
  "for every `x ∈ U`": with `x ∈ X` literally, only `U = X` would qualify, since every ball
  around `x` contains `x`. The formalization uses `∀ x ∈ U`, the standard definition.
* `Ball d x ε = {y | d x y < ε}`, exactly `B_d(x, ε)` of the question.
* Nonnegativity of `d` (its codomain is `[0, ∞)`) is included in `IsSymmetric`.
* `IsGδ` is Mathlib's notion of a `Gδ` set.

Formalization: AI-generated (OpenCode, model GLM-5.3), submitted by @0jz.
-/

namespace OMA.S_mo_423784

variable {X : Type*} [TopologicalSpace X]

/-- A symmetric on `X`: nonnegative, `d x y = 0 ↔ x = y`, and symmetric. -/
def IsSymmetric (d : X → X → ℝ) : Prop :=
  (∀ x y : X, 0 ≤ d x y) ∧ (∀ x y : X, d x y = 0 ↔ x = y) ∧ ∀ x y : X, d x y = d y x

/-- The open `d`-ball `B_d(x, ε)`. -/
def Ball (d : X → X → ℝ) (x : X) (ε : ℝ) : Set X := {y | d x y < ε}

/-- `X` is symmetrizable: some symmetric `d` generates the topology, i.e. `U` is open
iff every `x ∈ U` has a `d`-ball around it contained in `U`. -/
def Symmetrizable : Prop :=
  ∃ d : X → X → ℝ, IsSymmetric d ∧
    ∀ U : Set X, IsOpen U ↔ ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Ball d x ε ⊆ U

/-- Perfect, in the sense of the question: every closed set is a `Gδ` set. -/
def Perfect : Prop :=
  ∀ F : Set X, IsClosed F → IsGδ F

/-- The two problems of MathOverflow 423784: is every first-countable symmetrizable space
perfect, and is every second-countable symmetrizable space perfect? -/
theorem main :
    (∀ (X : Type) (t : TopologicalSpace X),
      @FirstCountableTopology X t → @Symmetrizable X t → @Perfect X t) ∧
      ∀ (X : Type) (t : TopologicalSpace X),
        @SecondCountableTopology X t → @Symmetrizable X t → @Perfect X t := by
  sorry

end OMA.S_mo_423784

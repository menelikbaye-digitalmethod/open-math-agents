import Mathlib

/-!
# Is every b-discrete space X with countable injective weight basically disconnected?

Source: https://mathoverflow.net/questions/296656 (Alexander Osipov, CC BY-SA).
Credit: @jeremyfo

The source: a space `X` is basically disconnected if every cozero-set has an open closure.
According to Tkachuk, `X` is b-discrete if every countable subset of `X` is closed and
C*-embedded in `X`. Is every b-discrete space `X` with countable injective weight basically
disconnected? In the comments the author confirms that countable injective weight means that
`X` admits a continuous one-to-one map into `ℝ^ω`.

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Spaces are Tychonoff (`T35Space`). The source does not repeat it, but it is the standing
  assumption of both references it works in (Gillman and Jerison, Rings of continuous
  functions, and Tkachuk's paper on the spaces `C_p(X)`).
* A cozero-set is the set where a continuous real function does not vanish.
* A subset `A` is C*-embedded in `X` if every bounded continuous real function on `A` (with
  the subspace topology) extends to a bounded continuous real function on `X`.
* `ℝ^ω` is the countable power `ℕ → ℝ` with the product topology.
-/

namespace OMA.S_mo_296656

universe u

open scoped BoundedContinuousFunction

/-- `X` is basically disconnected: the closure of every cozero-set is open. -/
def BasicallyDisconnected (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ f : C(X, ℝ), IsOpen (closure {x : X | f x ≠ 0})

/-- `A` is C*-embedded in `X`: every bounded continuous real function on `A` extends to a
bounded continuous real function on `X`. -/
def IsCStarEmbedded {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ g : A →ᵇ ℝ, ∃ G : X →ᵇ ℝ, ∀ a : A, G a = g a

/-- `X` is b-discrete: every countable subset of `X` is closed and C*-embedded in `X`. -/
def BDiscrete (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, A.Countable → IsClosed A ∧ IsCStarEmbedded A

/-- `X` has countable injective weight: there is a continuous injective map from `X` into the
countable power `ℝ^ω`. -/
def HasCountableInjectiveWeight (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ φ : X → (ℕ → ℝ), Continuous φ ∧ Function.Injective φ

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [T35Space X],
      BDiscrete X → HasCountableInjectiveWeight X → BasicallyDisconnected X := by
  sorry

end OMA.S_mo_296656

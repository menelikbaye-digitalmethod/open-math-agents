import Mathlib

/-!
# On projectively countable sets in the Hilbert cube

Source: https://mathoverflow.net/questions/330255 (Taras Banakh, CC BY-SA 4.0).
Credit: @jeremyfo

The source: a subset `A` of a topological space `X` is called projectively countable if for
any continuous map `f : X → ℝ` the image `f(A)` is countable. Problem. Is each projectively
countable set in the Hilbert cube `[0,1]^ω` countable?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* The Hilbert cube `[0,1]^ω` is the type `ℕ → unitInterval` with the product topology.

Status, from the source (not part of the statement): the author shows that the answer is
affirmative if the continuum is greater than `ω₁`. `main` is the statement itself, with no
set-theoretic assumption added.
-/

namespace OMA.S_mo_330255

universe u

/-- `A` is projectively countable in `X`: every continuous real function on `X` maps `A` onto
a countable set. -/
def ProjectivelyCountable {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ f : X → ℝ, Continuous f → (f '' A).Countable

theorem main :
    ∀ A : Set (ℕ → unitInterval), ProjectivelyCountable A → A.Countable := by
  sorry

end OMA.S_mo_330255

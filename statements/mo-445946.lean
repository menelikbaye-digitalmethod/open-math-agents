import Mathlib

/-!
# Equivalence of the definitions of exactness and mixing

Source: https://mathoverflow.net/questions/445946 (Mrcrg, 2 May 2023)
Credit: @sobrien032

> Reading some lecture notes that I have and searching the internet, it seems that for an
> expanding map the definitions of (topological) exactness and (topological) mixing are equivalent.

The edit specifies the additional hypothesis:

> But an additional assumption is required in the definition of expanding: for every $x\in X$
> the image of the ball $B(x,\delta_0)$ contains a neighborhood of the closure of
> $B(f(x),\delta_0)$.

`main` states the edited equivalence in both directions.

* `X` is an arbitrary compact metric space and `f : X → X` is continuous.
* The same positive real radius `δ₀` appears in the distance expansion inequality and in
  the added ball-image hypothesis. The factor `lam` is real and strictly greater than one.
  Expansion applies when the distance is at most `δ₀`. Both balls are open metric balls.
  Containing a neighborhood of the closure means the closure is contained in the interior
  of the image, since the interior is the largest open subset of the image.
* `TopologicallyMixing` tests every two nonempty open sets, with nonempty intersection of
  the forward image and the second set at every time from one natural-number threshold on.
  `TopologicallyExact` asks for one natural-number time at which the image of each
  nonempty open set is all of `X`. The iterate at time zero is the identity.
* The request for references and the textbook's suggested periodic-point argument are
  context for finding a proof. The edit supplies the hypotheses of the equivalence.
-/

namespace OMA.S_mo_445946

open Function Set

/-- Every pair of nonempty open sets meets under all sufficiently late forward images. -/
def TopologicallyMixing {X : Type*} [TopologicalSpace X] (f : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ((f^[n]) '' U ∩ V).Nonempty

/-- Every nonempty open set eventually maps onto the whole space. -/
def TopologicallyExact {X : Type*} [TopologicalSpace X] (f : X → X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n₀ : ℕ, (f^[n₀]) '' U = univ

/-- Mixing and exactness are equivalent under the expansion and ball-image hypotheses. -/
theorem main : ∀ (X : Type*) [MetricSpace X] [CompactSpace X] (f : X → X),
    Continuous f →
    (∃ lam δ₀ : ℝ, 1 < lam ∧ 0 < δ₀ ∧
      (∀ x y : X, dist x y ≤ δ₀ → lam * dist x y ≤ dist (f x) (f y)) ∧
      (∀ x : X, closure (Metric.ball (f x) δ₀) ⊆ interior (f '' Metric.ball x δ₀))) →
    (TopologicallyMixing f ↔ TopologicallyExact f) := by
  sorry

end OMA.S_mo_445946

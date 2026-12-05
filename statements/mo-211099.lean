import Mathlib

/-!
# Any minimal WAP dynamical system is distal

Source: https://mathoverflow.net/questions/211099 (Andy, CC BY-SA 3.0).
Credit: @jeremyfo

The source: I'm trying to show that any minimal WAP dynamical system `(X, G)` is almost
periodic. By Ellis's joint continuity theorem, it suffices to show that any minimal WAP system
is distal. From the author's comment: a system is WAP iff every member of the enveloping
semigroup `E(X)` is continuous. A system is distal iff there are no non-trivial proximal
pairs; `(x, y)` is non-trivial proximal iff `x ≠ y` and there is some `p ∈ E(X)` with
`xp = yp`.

`main` states the claim of the title: every minimal WAP dynamical system is distal.

Reading choices, where the source leaves something implicit:
* A dynamical system `(X, G)` is a compact Hausdorff space `X` with a group `G` acting on it
  by homeomorphisms. The enveloping semigroup `E(X)` is the closure of the set of the maps
  `x ↦ g • x` in `X^X` with the topology of pointwise convergence. The source writes maps on
  the right; here they are applied on the left, which does not change the definitions.
* The system is minimal when every orbit is dense.

Status (not part of the statement): the source says that there are many references proving
this when `X` is metrizable, and gives an argument when `G` is abelian; no answer was posted.
-/

namespace OMA.S_mo_211099

universe u v

/-- The enveloping semigroup of the action of `G` on `X`: the closure of the translations
`x ↦ g • x` in `X → X` with the topology of pointwise convergence. -/
def envelopingSemigroup (G : Type v) (X : Type u) [TopologicalSpace X] [Group G]
    [MulAction G X] : Set (X → X) :=
  closure (Set.range fun (g : G) (x : X) => g • x)

theorem main :
    ∀ (G : Type v) (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Group G]
      [MulAction G X] [ContinuousConstSMul G X],
      (∀ x : X, Dense (MulAction.orbit G x)) →
      (∀ p ∈ envelopingSemigroup G X, Continuous p) →
      ∀ x y : X, x ≠ y → ∀ p ∈ envelopingSemigroup G X, p x ≠ p y := by
  sorry

end OMA.S_mo_211099

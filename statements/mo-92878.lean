import Mathlib

/-!
# Is there a natural topology on the set of open sets ?

Source: https://mathoverflow.net/questions/92878 (HenrikRüping, 2 April 2012)
Credit: @sobrien032

> Given a topological space $(X,\mathcal{O})$ can one assign a natural topology to $\mathcal{O}$  such that
>
> 1) The intersection of a compact set of open sets is again open,
>
> 2) The maps $\cap,\cup:\mathcal{O}^2\rightarrow \mathcal{O}$ are continuous,
>
> 3) For any continuous map $f: (X,\mathcal{O})\rightarrow (X',\mathcal{O}')$ is the induced map
> $f^{-1}: \mathcal{O}'\rightarrow \mathcal{O}$ also continuous?
>
> Since these properties would allow taking the discrete topology and I am looking for a more interesting one let me also add:
>
> 4) For $X=\mathbb{R}$ the subset $\{]a,b[|a\le b\}$ of intervals has the topology coming from $\{(a,b)\in \mathbb{R}^2| a\le b\}/\Delta \mathbb{R}$.

`main` states the existence of a single assignment satisfying all four conditions.

* Each type `X` and each topology `t` on it receive one topology on `Opens X`. The universe is
  arbitrary. `ULift ℝ` is the usual real line in that universe, via its canonical homeomorphism.
* Compactness uses the assigned topology. The intersection is taken as a set of points of `X`,
  with empty intersection equal to `X`. Binary infimum and supremum of open sets are intersection
  and union, with the product topology on their domain. `Opens.comap` is inverse image along any
  continuous map between the original spaces.
* `EndpointPairs` has the subspace topology of the usual real plane, with finite endpoints and
  `a ≤ b`. `openInterval` sends a pair to the open interval `(a, b)` in the lifted line.
  `endpointInterval` maps onto the range, with the topology inherited from `Opens`.
  Its fibers identify all diagonal pairs with the empty interval, as the asker clarifies.
  Each nonempty interval has unique endpoints. `IsQuotientMap` makes the canonical bijection
  from the collapsed-diagonal quotient to the range a homeomorphism.
* The informal preference for naturalness has no additional specified mathematical condition.
  The statement uses the four numbered requirements.
-/

namespace OMA.S_mo_92878

open TopologicalSpace Topology

universe u

/-- Ordered pairs of finite real endpoints, with their subspace topology. -/
abbrev EndpointPairs := {p : ℝ × ℝ // p.1 ≤ p.2}

/-- The open interval determined by a pair of endpoints. -/
def openInterval (p : EndpointPairs) : Opens (ULift.{u} ℝ) :=
  ⟨ULift.down ⁻¹' Set.Ioo p.val.1 p.val.2, isOpen_Ioo.preimage continuous_uliftDown⟩

/-- The subset of open sets represented by ordered pairs of endpoints. -/
abbrev RealIntervals := Set.range openInterval.{u}

/-- The endpoint map with codomain restricted to the subset of intervals. -/
def endpointInterval (p : EndpointPairs) : RealIntervals.{u} :=
  ⟨openInterval p, ⟨p, rfl⟩⟩

theorem main : ∃ τ : (X : Type u) → (t : TopologicalSpace X) → TopologicalSpace (@Opens X t),
    (∀ (X : Type u) (t : TopologicalSpace X),
      letI : TopologicalSpace X := t
      letI : TopologicalSpace (Opens X) := τ X t
      ∀ K : Set (Opens X), IsCompact K → IsOpen (⋂ U ∈ K, (U : Set X))) ∧
    (∀ (X : Type u) (t : TopologicalSpace X),
      letI : TopologicalSpace X := t
      letI : TopologicalSpace (Opens X) := τ X t
      Continuous (fun p : Opens X × Opens X => p.1 ⊓ p.2) ∧
      Continuous (fun p : Opens X × Opens X => p.1 ⊔ p.2)) ∧
    (∀ (X Y : Type u) (tX : TopologicalSpace X) (tY : TopologicalSpace Y),
      letI : TopologicalSpace X := tX
      letI : TopologicalSpace Y := tY
      letI : TopologicalSpace (Opens X) := τ X tX
      letI : TopologicalSpace (Opens Y) := τ Y tY
      ∀ f : C(X, Y), Continuous (Opens.comap f : Opens Y → Opens X)) ∧
    (letI : TopologicalSpace (Opens (ULift.{u} ℝ)) := τ _ inferInstance
     IsQuotientMap endpointInterval.{u}) := by
  sorry

end OMA.S_mo_92878

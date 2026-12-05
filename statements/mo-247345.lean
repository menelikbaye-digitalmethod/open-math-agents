import Mathlib

/-!
# A variant of Bernstein's localization principle

Source: https://mathoverflow.net/questions/247345 (Q-Zh, 2016-08-12; CC BY-SA).
Credit: @Toolbloxindex

The variant concerns a continuous map from the complement of a closed invariant
subset of an l-space. If $S^*(q^{-1}(y)\cup Z)^G=S^*(Z)^G$ for all $y\in Y$, can we conclude that $S^*(X)^G=S^*(Z)^G$?

Conventions: An l-space is a locally compact, totally disconnected Hausdorff space. An
l-group is a topological group whose underlying space is an l-space. The action is
jointly continuous. Complements and fiber unions carry the subspace topology. The
fiber unions carry the action induced from $X$, using the fiber invariance implicit
in the fixed-distribution notation and in the reference to the original principle.
Test functions are the complex linear span of indicators of compact open sets,
equivalently the compactly supported locally constant complex functions. Distributions
are their algebraic complex linear dual. Invariants are fixed under translation.
The copy of $S^*(Z)^G$ in each larger dual is its image under the transpose of
restriction to $Z$. The Mathlib notions are `LocallyCompactSpace`, `T2Space`,
`TotallyDisconnectedSpace`, `IsTopologicalGroup`, `ContinuousSMul`, `Set.MapsTo`,
`Submodule.span`, and `Module.Dual`.

Not stated here: The original localization principle as a separate assertion, and the
follow-up asking for additional restrictions on $Z$.
-/

namespace OMA.S_mo_247345

noncomputable section

universe uG uX uY

/-- Bruhat–Schwartz test functions, presented as the span of compact open indicators. -/
def TestFunctions (X : Type*) [TopologicalSpace X] : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ
    {f | ∃ U : Set X, IsCompact U ∧ IsOpen U ∧ f = U.indicator (fun _ => 1)}

/-- Complex distributions on a space, with no continuity condition on the dual. -/
abbrev Distribution (X : Type*) [TopologicalSpace X] : Type _ :=
  Module.Dual ℂ (TestFunctions X)

/-- A set preserved by every element of the group acting on the ambient space. -/
def InvariantSet (G : Type*) {X : Type*} [SMul G X] (A : Set X) : Prop :=
  ∀ g : G, Set.MapsTo (fun x : X => g • x) A A

/-- The point action on an invariant subset is the restriction of the ambient action. -/
def restrictedAction {G X : Type*} [SMul G X] {A : Set X}
    (hA : InvariantSet G A) (g : G) (x : A) : A :=
  ⟨g • (x : X), hA g x.property⟩

/-- Distributions that take the same value on each test function and its translate. -/
def InvariantDistributions {G X : Type*} [TopologicalSpace X]
    (act : G → X → X) : Set (Distribution X) :=
  {D | ∀ (g : G) (f : TestFunctions X),
    ∃ h : TestFunctions X, (∀ x, h.val x = f.val (act g x)) ∧ D h = D f}

/-- The image of a set of distributions under the transpose of test-function restriction
along a closed inclusion. The pointwise equation specifies the restricted test function. -/
def pushforwardDistributions {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (i : A → X) (distributions : Set (Distribution A)) : Set (Distribution X) :=
  {D | ∃ E ∈ distributions, ∀ f : TestFunctions X,
    ∃ h : TestFunctions A, (∀ a, h.val a = f.val (i a)) ∧ D f = E h}

/-- The fiber of the map on the complement, viewed in the ambient space and joined with Z. -/
def fiberWithZ {X Y : Type*} (Z : Set X) (q : (Zᶜ : Set X) → Y) (y : Y) : Set X :=
  (Subtype.val '' (q ⁻¹' {y})) ∪ Z

theorem main :
    ∀ (G : Type uG) (X : Type uX) (Y : Type uY)
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
      [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
      [MulAction G X] [ContinuousSMul G X] (Z : Set X),
      (IsClosed Z →
        ∀ (hZ : InvariantSet G Z) (q : (Zᶜ : Set X) → Y),
          (Continuous q →
            ∀ (hFiber : ∀ y, InvariantSet G (fiberWithZ Z q y)),
              ((∀ y, IsClosed (Subtype.val ⁻¹' Z : Set (fiberWithZ Z q y))) →
                ((∀ y, InvariantDistributions (restrictedAction (hFiber y)) =
                  pushforwardDistributions
                    (Set.inclusion (Set.subset_union_right : Z ⊆ fiberWithZ Z q y))
                    (InvariantDistributions (restrictedAction hZ))) →
                  InvariantDistributions (fun (g : G) (x : X) => g • x) =
                    pushforwardDistributions (Subtype.val : Z → X)
                      (InvariantDistributions (restrictedAction hZ)))))) := by
  sorry

end

end OMA.S_mo_247345

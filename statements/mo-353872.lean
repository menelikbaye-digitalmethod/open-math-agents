import Mathlib
/-! # Equivariance of the marked classifying map in the coarse moduli construction
https://mathoverflow.net/questions/353872

This is the covering-space lemma underlying the questioned step. `P` is the
space of isotopy classes of markings of fibers of a family, and `p` forgets
the marking. The marked-family classifier `c` is equivariant for change of
marking. The conclusion gives the lift and the induced mapping-class
homomorphism, together with equivariance. This does not treat the quotient
from Teichmüller space to coarse moduli as a covering map.
-/
namespace OMA.S_mo_353872

theorem main : ∀ {U B P T D G : Type*} [TopologicalSpace U] [TopologicalSpace B]
    [TopologicalSpace P] [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    [Group D] [Group G] [MulAction D U] [MulAction G P] [MulAction G T]
    [ContinuousConstSMul D U] [ContinuousConstSMul G P]
    (q : U → B) (hq : Continuous q) (dq : ∀ d : D, ∀ x, q (d • x) = q x)
    (p : P → B) (hp : IsCoveringMap p) (gp : ∀ g : G, ∀ y, p (g • y) = p y)
    (torsor : ∀ y z, p y = p z → ∃! g : G, g • y = z)
    (c : P → T) (change : ∀ g : G, ∀ y, c (g • y) = g • c y)
    (x₀ : U) (y₀ : P) (h₀ : p y₀ = q x₀),
    ∃ (s : U → P) (ρ : D →* G), Continuous s ∧ p ∘ s = q ∧ s x₀ = y₀ ∧
      ∀ d : D, ∀ x, c (s (d • x)) = ρ d • c (s x) := by sorry
end OMA.S_mo_353872

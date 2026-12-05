import Mathlib

/-! # Thurston's definition of an orbifold
https://mathoverflow.net/questions/91952

The chart projections identify exactly the orbits. For nested charts Thurston
requires an equivariant open embedding over the inclusion of footprints.
We use the local properties of planar rotation actions: the center is fixed
and the action off the center is free. The larger chart's center is not
isolated, as in an open subset of the plane. In particular an injective
chart homomorphism cannot relate groups of orders three and six here.
-/
namespace OMA.S_mo_91952

open Set Filter Topology

theorem main :
    ∀ {A B X G H : Type} [TopologicalSpace A] [TopologicalSpace B]
      [Group G] [Group H] [MulAction G A] [MulAction H B],
    ∀ (a : A) (b : B) (p : A → X) (q : B → X),
      (∀ g : G, g • a = a) →
      (∀ h : H, h • b = b) →
      NeBot (𝓝[≠] b) →
      (∀ h : H, Continuous (fun y : B => h • y)) →
      (∀ (y : B) (h : H), y ≠ b → h • y = y → h = 1) →
      (∀ u v : A, p u = p v ↔ ∃ g : G, g • u = v) →
      (∀ u v : B, q u = q v ↔ ∃ h : H, h • u = v) →
      p a = q b →
      ∀ (e : A → B) (i : G →* H),
        IsOpenEmbedding e → q ∘ e = p →
        (∀ (g : G) (u : A), e (g • u) = i g • e u) →
        Function.Surjective i ∧
          (Function.Injective i → Nat.card G = Nat.card H) := by
  sorry

end OMA.S_mo_91952

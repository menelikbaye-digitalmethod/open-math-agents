import Mathlib

/-! # How does taking intersections and irreducible components affect the degree?
https://mathoverflow.net/questions/383550

We formulate the weaker uniform bound in terms of the geometric input to the
argument: the containment order on varieties, their maximal irreducible
subvarieties, dimension, and the affine Bézout inequality. Degrees of input
varieties are sums over their irreducible components.
-/
namespace OMA.S_mo_383550

structure Geometry (V : Type*) [SemilatticeInf V] where
  irreducible : V → Prop
  components : V → Finset V
  dim : V → ℕ
  degree : V → ℕ
  component_le : ∀ {X C}, C ∈ components X → C ≤ X
  component_irred : ∀ {X C}, C ∈ components X → irreducible C
  cover : ∀ {X C}, irreducible C → C ≤ X → ∃ A ∈ components X, C ≤ A
  maximal : ∀ {X C A}, C ∈ components X → irreducible A → C ≤ A → A ≤ X → A = C
  dim_mono : Monotone dim
  dim_strict : ∀ {A B}, irreducible A → irreducible B → A < B → dim A < dim B
  bezout : ∀ {A B C}, irreducible A → irreducible B → C ∈ components (A ⊓ B) →
    degree C ≤ degree A * degree B

inductive Expression {V : Type*} [SemilatticeInf V] (g : Geometry V) (d D : ℕ) : V → Prop
  | input {X} (hd : g.dim X ≤ d) (hD : (∑ C ∈ g.components X, g.degree C) ≤ D) : Expression g d D X
  | inter {X Y} : Expression g d D X → Expression g d D Y → Expression g d D (X ⊓ Y)
  | bracket {X C} : Expression g d D X → C ∈ g.components X → Expression g d D C

theorem main : ∀ {V : Type*} [SemilatticeInf V] (g : Geometry V) (d D : ℕ) (hD : 1 ≤ D)
    {X : V}, Expression g d D X → ∀ C ∈ g.components X,
      g.dim C ≤ d ∧ g.degree C ≤ D ^ (2 ^ (d - g.dim C)) := by sorry

end OMA.S_mo_383550

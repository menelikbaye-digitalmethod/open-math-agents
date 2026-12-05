import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Defs

/-!
# Non-algebraic quasi-isometric embeddings

Source: https://mathoverflow.net/questions/313465

There is a finitely generated group Γ with infinitely many examples Λ. Each Λ
quasi-isometrically embeds into Γ, is quasi-isometric to neither Γ nor ℤ, and
has no subgroup commensurable with it in Γ. The examples are indexed by the
primes and are pairwise noncommensurable.

A finite symmetric generating set defines the word metric through its closed
balls. The affine bounds use natural-number constants, which can always be
obtained by increasing the constants in the real-valued definition.
Quasi-isometry of spaces is expressed by large-scale Lipschitz maps in both
directions whose composites move points a uniformly bounded distance.
-/

namespace OMA.S_mo_313465

/-- A group with a finite symmetric word generating set. -/
structure MarkedGroup where
  carrier : Type
  group : Group carrier
  generators : Finset carrier
  symmetric : letI := group; ∀ {g}, g ∈ generators → g⁻¹ ∈ generators
  generates : letI := group; ∀ g, ∃ w : List carrier,
    (∀ t ∈ w, t ∈ generators) ∧ w.prod = g

instance (G : MarkedGroup) : Group G.carrier := G.group

/-- The word distance from x to y is at most r. -/
def MarkedGroup.near (G : MarkedGroup) (r : ℕ) (x y : G.carrier) : Prop :=
  ∃ w : List G.carrier, (∀ t ∈ w, t ∈ G.generators) ∧ w.length ≤ r ∧ x * w.prod = y

/-- An affine upper bound for how a map increases distances. -/
def Controlled {X Y : Type} (d : ℕ → X → X → Prop) (e : ℕ → Y → Y → Prop)
    (f : X → Y) : Prop :=
  ∃ a b : ℕ, ∀ r x y, d r x y → e (a * r + b) (f x) (f y)

/-- Both affine distance inequalities for a quasi-isometric embedding. -/
def QuasiEmbedding {X Y : Type} (d : ℕ → X → X → Prop) (e : ℕ → Y → Y → Prop)
    (f : X → Y) : Prop :=
  Controlled d e f ∧ ∃ a b : ℕ, ∀ r x y, e r (f x) (f y) → d (a * r + b) x y

/-- Two controlled maps that are coarse inverses. -/
def QuasiEquivalent {X Y : Type} (d : ℕ → X → X → Prop) (e : ℕ → Y → Y → Prop) : Prop :=
  ∃ (f : X → Y) (g : Y → X) (c : ℕ),
    Controlled d e f ∧ Controlled e d g ∧
    (∀ x, d c (g (f x)) x) ∧ (∀ y, e c (f (g y)) y)

/-- Some subgroup of G is abstractly commensurable with H. An injection
from a finite-index subgroup of H supplies such a subgroup by taking its
image. Conversely, a commensurability supplies an injection by composition. -/
def HasCommensurableSubgroup (G H : MarkedGroup) : Prop :=
  ∃ K : Subgroup H.carrier, K.FiniteIndex ∧
    ∃ f : K →* G.carrier, Function.Injective f

/-- Closed balls for the standard word metric on the integers. -/
def integerNear (r : ℕ) (x y : ℤ) : Prop := (y - x).natAbs ≤ r

theorem main :
    ∃ (Γ : MarkedGroup) (Λ : {p : ℕ // p.Prime} → MarkedGroup),
      (∀ p, (∃ f : (Λ p).carrier → Γ.carrier, QuasiEmbedding (Λ p).near Γ.near f) ∧
        ¬ HasCommensurableSubgroup Γ (Λ p) ∧
        ¬ QuasiEquivalent (Λ p).near Γ.near ∧
        ¬ QuasiEquivalent (Λ p).near integerNear) ∧
      (∀ p q, p ≠ q → ¬ HasCommensurableSubgroup (Λ q) (Λ p)) := by sorry

end OMA.S_mo_313465

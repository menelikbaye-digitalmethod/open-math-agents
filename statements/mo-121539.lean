import Mathlib

/-!
# Properties of Artin, Shephard and generalized von Dyck groups

Source: https://mathoverflow.net/questions/121539
Credit: @alecsadl3r-eng

Question 1 of the source: is every Artin group (resp. Shephard group, resp. generalized von Dyck
group) residually finite (or even linear)?

The groups are defined in the source from a finite simple graph `Γ` whose edges `e` carry labels
`m(e) ≥ 2` and whose vertices `x` carry labels `n(x) ≥ 2`. The vertices are the generators, and
the relators are:
* Artin group `A_Γ`: `xyx⋯ = yxy⋯` (both sides of length `m(e)`) for every edge `e = {x, y}`;
* Shephard group `S_Γ`: the Artin relators together with `x ^ n(x) = 1` for every vertex `x`;
* generalized von Dyck group `D_Γ`: `(xy) ^ m(e) = 1` for every edge `e = {x, y}`, together with
  `x ^ n(x) = 1` for every vertex `x`.
Vertices that are not joined by an edge satisfy no relation.

Formalization notes:
* `main` states the residual-finiteness part of Question 1 for all three classes, as the
  conjunction of `ArtinRF`, `ShephardRF` and `VonDyckRF` (each conjunct is one of the three
  questions joined by `resp.`; they are separate `def`s so that each can be targeted on its own).
  The parenthetical stronger question (linearity) and Questions 2 and 3 of the source are not
  stated here.
* Residual finiteness is Mathlib's `Group.ResiduallyFinite`: the finite index normal subgroups
  intersect in the trivial subgroup.
* The graph is a `SimpleGraph` on a finite type `V` of vertices (the source assumes all groups
  finitely generated; a finite vertex set gives this). The edge labels are a function
  `m : Sym2 V → ℕ`, of which only the values on edges are used, so an edge `{x, y}` has one label
  independent of the order of `x` and `y`. The source places no further condition on the labels
  (for instance no compatibility of `n(x)` and `n(y)` across edges with odd label), so none is
  imposed here.
* `alt k x y` is the alternating word `x y x ⋯` with `k` letters in the free group on `V`, so the
  Artin relator of an edge `{x, y}` is `alt m x y * (alt m y x)⁻¹`. For instance
  `alt 2 x y = x y` (the relator says that `x` and `y` commute) and `alt 3 x y = x y x`
  (the braid relation). When every vertex label is `2`, the Shephard and generalized von Dyck
  groups are the Coxeter group of the labelled graph, as the source remarks.
-/

namespace OMA.S_mo_121539

/-- The alternating word `x y x y ⋯` with `k` letters in the free group on `V`. -/
def alt {V : Type} : ℕ → V → V → FreeGroup V
  | 0, _, _ => 1
  | k + 1, x, y => FreeGroup.of x * alt k y x

/-- Relators of the Artin group: `xyx⋯ = yxy⋯` (length `m(e)` on each side) for each edge. -/
def artinRels {V : Type} (Γ : SimpleGraph V) (m : Sym2 V → ℕ) : Set (FreeGroup V) :=
  {r | ∃ x y : V, Γ.Adj x y ∧ r = alt (m s(x, y)) x y * (alt (m s(x, y)) y x)⁻¹}

/-- The vertex relators `x ^ n(x) = 1`. -/
def vertexRels {V : Type} (n : V → ℕ) : Set (FreeGroup V) :=
  {r | ∃ x : V, r = FreeGroup.of x ^ n x}

/-- Relators of the generalized von Dyck group coming from edges: `(xy) ^ m(e) = 1`. -/
def dyckEdgeRels {V : Type} (Γ : SimpleGraph V) (m : Sym2 V → ℕ) : Set (FreeGroup V) :=
  {r | ∃ x y : V, Γ.Adj x y ∧ r = (FreeGroup.of x * FreeGroup.of y) ^ m s(x, y)}

/-- The Artin group `A_Γ`. -/
abbrev ArtinGroup {V : Type} (Γ : SimpleGraph V) (m : Sym2 V → ℕ) : Type :=
  PresentedGroup (artinRels Γ m)

/-- The Shephard group `S_Γ`. -/
abbrev ShephardGroup {V : Type} (Γ : SimpleGraph V) (m : Sym2 V → ℕ) (n : V → ℕ) : Type :=
  PresentedGroup (artinRels Γ m ∪ vertexRels n)

/-- The generalized von Dyck group `D_Γ`. -/
abbrev VonDyckGroup {V : Type} (Γ : SimpleGraph V) (m : Sym2 V → ℕ) (n : V → ℕ) : Type :=
  PresentedGroup (dyckEdgeRels Γ m ∪ vertexRels n)

/-- Every Artin group is residually finite. -/
def ArtinRF : Prop :=
  ∀ (V : Type) [Finite V] (Γ : SimpleGraph V) (m : Sym2 V → ℕ),
    (∀ e ∈ Γ.edgeSet, 2 ≤ m e) → Group.ResiduallyFinite (ArtinGroup Γ m)

/-- Every Shephard group is residually finite. -/
def ShephardRF : Prop :=
  ∀ (V : Type) [Finite V] (Γ : SimpleGraph V) (m : Sym2 V → ℕ) (n : V → ℕ),
    (∀ e ∈ Γ.edgeSet, 2 ≤ m e) → (∀ x, 2 ≤ n x) →
      Group.ResiduallyFinite (ShephardGroup Γ m n)

/-- Every generalized von Dyck group is residually finite. -/
def VonDyckRF : Prop :=
  ∀ (V : Type) [Finite V] (Γ : SimpleGraph V) (m : Sym2 V → ℕ) (n : V → ℕ),
    (∀ e ∈ Γ.edgeSet, 2 ≤ m e) → (∀ x, 2 ≤ n x) →
      Group.ResiduallyFinite (VonDyckGroup Γ m n)

/-- Question 1 (residual finiteness): every Artin group, every Shephard group and every
generalized von Dyck group is residually finite. -/
theorem main : ArtinRF ∧ ShephardRF ∧ VonDyckRF := by
  sorry

end OMA.S_mo_121539

import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Order.Group.End
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# Is the set of finitely presented groups that split nontrivially over amenable groups QI invariant?

Source: https://mathoverflow.net/questions/511793

The property is the existence of a nontrivial splitting over an amenable subgroup, allowing
both HNN extensions and amalgamated free products. Its Bass–Serre formulation uses a simplicial
tree with an action without inversions, no globally fixed vertex, and amenable edge
stabilizers. An HNN extension or nontrivial amalgam gives such an action. Conversely, a
fixed-point-free action of a finitely generated group gives a one-edge splitting by reducing the
quotient graph of groups and collapsing the other edges. Edge stabilizers are the groups over
which the splittings are taken.

All finitely presented groups can be represented in `Type`. For these groups any witnessing
tree can be reduced to the countable subtree spanned by an orbit. Quasi-isometry is defined
using the graph distances of Cayley graphs for finite generating sets. The two distance
inequalities are the quasi-isometric embedding inequalities with integer bounds, and the
last inequality requires coarse surjectivity.
-/

namespace OMA.S_mo_511793

open scoped Pointwise

open scoped Classical in
/-- The Følner criterion for amenability of a discrete group. -/
def Amenable (G : Type*) [Group G] : Prop :=
  ∀ (K : Finset G) (ε : ℝ), 0 < ε →
    ∃ F : Finset G, F.Nonempty ∧
      ∀ g ∈ K, (((((g • F) \ F) ∪ (F \ (g • F))).card) : ℝ) ≤ ε * (F.card : ℝ)

/-- Quasi-isometry of the word metrics of finitely generated groups. -/
def QuasiIsometric (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ (S : Finset G) (T : Finset H),
    let X := SimpleGraph.mulCayley (S : Set G)
    let Y := SimpleGraph.mulCayley (T : Set H)
    X.Connected ∧ Y.Connected ∧
      ∃ (f : G → H) (L C : ℕ), 1 ≤ L ∧
        (∀ x y, Y.dist (f x) (f y) ≤ L * X.dist x y + C ∧
          X.dist x y ≤ L * Y.dist (f x) (f y) + C) ∧
        (∀ y, ∃ x, Y.dist (f x) y ≤ C)

/-- The subgroup fixing both endpoints of an edge. -/
def edgeStabilizer {G V : Type*} [Group G] {T : SimpleGraph V}
    (ρ : G →* (T ≃g T)) (v w : V) : Subgroup G where
  carrier := {g | ρ g v = v ∧ ρ g w = w}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨hav, haw⟩ ⟨hbv, hbw⟩
    change (ρ (a * b) v = v) ∧ (ρ (a * b) w = w)
    simpa [map_mul, hbv, hbw] using And.intro hav haw
  inv_mem' := by
    rintro a ⟨hav, haw⟩
    change (ρ a⁻¹ v = v) ∧ (ρ a⁻¹ w = w)
    constructor
    · apply (ρ a).injective
      calc
        ρ a (ρ a⁻¹ v) = ρ (a * a⁻¹) v := by rw [map_mul]; rfl
        _ = ρ a v := by simpa using hav.symm
    · apply (ρ a).injective
      calc
        ρ a (ρ a⁻¹ w) = ρ (a * a⁻¹) w := by rw [map_mul]; rfl
        _ = ρ a w := by simpa using haw.symm

/-- A nontrivial splitting over an amenable subgroup in the Bass–Serre formulation. -/
def SplitsOverAmenable (G : Type) [Group G] : Prop :=
  ∃ (V : Type) (T : SimpleGraph V) (ρ : G →* (T ≃g T)),
    T.IsTree ∧
    (∀ g v w, T.Adj v w → ρ g v = w → ρ g w ≠ v) ∧
    (¬ ∃ v, ∀ g, ρ g v = v) ∧
    (∀ v w, T.Adj v w → Amenable (edgeStabilizer ρ v w))

/-- Invariance of admitting a nontrivial splitting over an amenable subgroup. -/
theorem main :
    ∀ (G H : Type) [Group G] [Group H],
      Group.IsFinitelyPresented G → Group.IsFinitelyPresented H →
        QuasiIsometric G H → (SplitsOverAmenable G ↔ SplitsOverAmenable H) := by
  sorry

end OMA.S_mo_511793

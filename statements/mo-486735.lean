import Mathlib

/-!
# Global cut points in boundaries of one-ended hyperbolic graphs

Source: https://mathoverflow.net/questions/486735/is-the-cut-point-conjecture-true-known-for-locally-compact-hyperbolic-groups
Credit: @romechenko

This is the graph formulation in the question. The graph metric is the
shortest-path distance. The Gromov boundary uses the quotient topology
on based geodesic rays, with pointwise convergence of the rays.
-/

namespace OMA.S_mo_486735

open Set

/-- Gromov hyperbolicity of the graph metric in four-point form. -/
def IsHyperbolic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ δ : ℕ, ∀ a b c d : V,
    G.dist a b + G.dist c d ≤
      max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) + δ

/-- Removing a finite vertex set leaves a unique infinite component. -/
def IsOneEnded {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ F : Set V, F.Finite →
    ∃! C : (G.induce Fᶜ).ConnectedComponent, C.supp.Infinite

abbrev Ray {V : Type*} (G : SimpleGraph V) (o : V) :=
  {r : ℕ → V // r 0 = o ∧ ∀ i j, G.dist (r i) (r j) = Nat.dist i j}

/-- Two based rays represent the same point if they stay a bounded
distance apart. -/
def raySetoid {V : Type*} (G : SimpleGraph V) (hG : G.Connected) (o : V) :
    Setoid (Ray G o) where
  r x y := ∃ D : ℕ, ∀ i, G.dist (x.val i) (y.val i) ≤ D
  iseqv := {
    refl := fun x => ⟨0, fun i => by simp⟩
    symm := by
      rintro x y ⟨D, hD⟩
      refine ⟨D, fun i => ?_⟩
      rw [SimpleGraph.dist_comm]
      exact hD i
    trans := by
      rintro x y z ⟨D, hD⟩ ⟨E, hE⟩
      refine ⟨D + E, fun i => ?_⟩
      calc
        G.dist (x.val i) (z.val i) ≤ G.dist (x.val i) (y.val i) + G.dist (y.val i) (z.val i) :=
          (hG (x.val i) (y.val i)).dist_triangle_left (z.val i)
        _ ≤ D + E := Nat.add_le_add (hD i) (hE i)
  }

abbrev Boundary {V : Type*} (G : SimpleGraph V) (hG : G.Connected) (o : V) :=
  Quotient (raySetoid G hG o)

theorem main :
    ∀ (V : Type*) (G : SimpleGraph V) (hG : G.Connected),
      (∀ v, (G.neighborSet v).Finite) →
      (∀ v w, ∃ e : SimpleGraph.Iso G G, e v = w) →
      IsHyperbolic G → IsOneEnded G →
      letI : TopologicalSpace V := ⊥
      ∀ (o : V) (ξ : Boundary G hG o),
        IsPreconnected ({ξ}ᶜ : Set (Boundary G hG o)) := by
  sorry

end OMA.S_mo_486735

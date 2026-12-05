import Mathlib

/-! # A natural topology on d-fibers of a graph
Source: https://mathoverflow.net/questions/508328

Give the vertices the discrete topology, rays the finite-prefix topology
(subspace of the sequence space), and d-fibers the final topology for the
projection. Besides the final-topology property, graph isomorphisms induce
homeomorphisms. No identification with a Gromov boundary is asserted.
-/
namespace OMA.S_mo_508328

universe u

abbrev Ray {V : Type u} (G : SimpleGraph V) :=
  {r : ℕ → V // Function.Injective r ∧ ∀ n, G.Adj (r n) (r (n+1))}

def DRel {V : Type u} (G : SimpleGraph V) (r s : Ray G) : Prop :=
  ∃ p : ℕ,
    (∀ n, ∃ m, ∃ w : G.Walk (r.val n) (s.val m), w.length ≤ p) ∧
    (∀ n, ∃ m, ∃ w : G.Walk (s.val n) (r.val m), w.length ≤ p)

def DFiber {V : Type u} (G : SimpleGraph V) := Quot (DRel G)

def project {V : Type u} (G : SimpleGraph V) : Ray G → DFiber G := Quot.mk _

def rayMap {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (r : Ray G) : Ray H :=
  ⟨e ∘ r.val, e.injective.comp r.property.1, fun n => e.map_rel_iff.mpr (r.property.2 n)⟩

abbrev rayTop {V : Type u} (G : SimpleGraph V) : TopologicalSpace (Ray G) :=
  letI : TopologicalSpace V := ⊥
  inferInstance

instance fiberTop {V : Type u} (G : SimpleGraph V) : TopologicalSpace (DFiber G) :=
  TopologicalSpace.coinduced (project G) (rayTop G)

theorem main : (∀ (V : Type u) (G : SimpleGraph V), Equivalence (DRel G) ∧
    ∀ (Y : Type u) (tY : TopologicalSpace Y) (f : DFiber G → Y),
      Continuous f ↔ @Continuous (Ray G) Y (rayTop G) tY (f ∘ project G)) ∧
    ∀ (V W : Type u) (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H),
      ∃ h : DFiber G ≃ₜ DFiber H, ∀ r, h (project G r) = project H (rayMap e r) := by sorry

end OMA.S_mo_508328

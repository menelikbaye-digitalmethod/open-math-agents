import Mathlib

namespace OMA.S_wp_nearby_lagrangian_conjecture

open Manifold Bundle Set
open scoped Manifold ContDiff Bundle

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev DualModel (n : ℕ) := Model n →L[ℝ] ℝ

abbrev Cotangent (n : ℕ) (Q : Type) [TopologicalSpace Q]
    [ChartedSpace (Model n) Q] :=
  TotalSpace (DualModel n)
    (fun x : Q => TangentSpace (𝓡 n) x →L[ℝ] Bundle.Trivial Q ℝ x)

noncomputable abbrev CotModel (n : ℕ) := (𝓡 n).prod 𝓘(ℝ, DualModel n)

/-- The canonical one-form evaluates a covector on the derivative of the projection. -/
noncomputable def liouville {n : ℕ} {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model n) Q] [IsManifold (𝓡 n) ∞ Q] (z : Cotangent n Q)
    (v : TangentSpace (CotModel n) z) : ℝ :=
  z.2 (mfderiv (CotModel n) (𝓡 n) (fun w : Cotangent n Q => w.1) z v)

/-- Exterior derivative of the canonical one-form, evaluated in an extended chart. -/
noncomputable def symplectic {n : ℕ} {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model n) Q] [IsManifold (𝓡 n) ∞ Q] (z : Cotangent n Q)
    (v w : TangentSpace (CotModel n) z) : ℝ :=
  let c := extChartAt (CotModel n) z
  let a := mfderiv (CotModel n) 𝓘(ℝ, Model n × DualModel n) c z v
  let b := mfderiv (CotModel n) 𝓘(ℝ, Model n × DualModel n) c z w
  let pullback := fun (u x : Model n × DualModel n) =>
    liouville (c.symm x) (mfderiv 𝓘(ℝ, Model n × DualModel n) (CotModel n) c.symm x u)
  fderiv ℝ (pullback b) (c z) a - fderiv ℝ (pullback a) (c z) b

/-- The pullback of the Liouville form is exact and the tangent images are isotropic. -/
def IsExactLagrangian {n : ℕ} {Q L : Type}
    [TopologicalSpace Q] [ChartedSpace (Model n) Q] [IsManifold (𝓡 n) ∞ Q]
    [TopologicalSpace L] [ChartedSpace (Model n) L] [IsManifold (𝓡 n) ∞ L]
    (e : L → Cotangent n Q) : Prop :=
  ContMDiff (𝓡 n) (CotModel n) ∞ e ∧ Topology.IsEmbedding e ∧
    (∀ x, Function.Injective (mfderiv (𝓡 n) (CotModel n) e x)) ∧
    (∀ (x : L) (v w : TangentSpace (𝓡 n) x),
      symplectic (e x) (mfderiv (𝓡 n) (CotModel n) e x v)
        (mfderiv (𝓡 n) (CotModel n) e x w) = 0) ∧
    ∃ f : L → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ (x : L) (v : TangentSpace (𝓡 n) x),
        liouville (e x) (mfderiv (𝓡 n) (CotModel n) e x v) =
          mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v

/-- A compactly supported smooth Hamiltonian carries the starting set onto the target. -/
def HamiltonianIsotopic {n : ℕ} {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model n) Q] [IsManifold (𝓡 n) ∞ Q]
    (S T : Set (Cotangent n Q)) : Prop :=
  ∃ (H : ℝ × Cotangent n Q → ℝ) (flow : ℝ × Cotangent n Q → Cotangent n Q),
    ContMDiff (𝓘(ℝ, ℝ).prod (CotModel n)) 𝓘(ℝ, ℝ) ∞ H ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (CotModel n)) (CotModel n) ∞ flow ∧
    (∃ K : Set (Cotangent n Q), IsCompact K ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∉ K, H (t, z) = 0) ∧
    (∀ z, flow (0, z) = z) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      ∃ eqv : Cotangent n Q ≃ₘ⟮CotModel n, CotModel n⟯ Cotangent n Q,
        ∀ z, eqv z = flow (t, z)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ (z : Cotangent n Q)
      (w : TangentSpace (CotModel n) (flow (t, z))),
        symplectic (flow (t, z))
          (mfderiv 𝓘(ℝ, ℝ) (CotModel n) (fun s => flow (s, z)) t 1) w =
        -(mfderiv (CotModel n) 𝓘(ℝ, ℝ) (fun y => H (t, y)) (flow (t, z)) w)) ∧
    (fun z => flow (1, z)) '' S = T

/-- Arnol'd's nearby Lagrangian conjecture. -/
theorem main :
    ∀ (n : ℕ) (Q L : Type)
      [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ConnectedSpace Q]
      [ChartedSpace (Model n) Q] [IsManifold (𝓡 n) ∞ Q]
      [TopologicalSpace L] [T2Space L] [CompactSpace L] [ConnectedSpace L]
      [ChartedSpace (Model n) L] [IsManifold (𝓡 n) ∞ L]
      (e : L → Cotangent n Q),
      IsExactLagrangian e →
        HamiltonianIsotopic (range e)
          (range (Bundle.zeroSection (DualModel n)
            (fun x : Q => TangentSpace (𝓡 n) x →L[ℝ] Bundle.Trivial Q ℝ x))) := by
  sorry

end OMA.S_wp_nearby_lagrangian_conjecture

import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
Problem: mo-87448 — Minimality of time-t minimal flows
Source: https://mathoverflow.net/questions/87448
LeftToSolve: https://lefttosolve.com/p/mo-87448

Let `M` be a closed smooth manifold (compact, Hausdorff, boundaryless) and
`Φ : ℝ × M → M` be a smooth minimal flow, meaning that for every `x ∈ M`,
its `Φ`-orbit `{Φ(t, x) : t ∈ ℝ}` is dense in `M`.

Question 1: Does there exist at least one `t ∈ ℝ` such that the time-`t`
diffeomorphism `Φ^t : M → M` is minimal (every `ℤ`-orbit `{Φ(k * t, x) : k ∈ ℤ}`
is dense in `M`)?

Question 2: Assuming `Φ` is not conjugate to a suspension flow (i.e., there is no
nonempty closed codimension-1 smooth submanifold `Σ ⊆ M` everywhere transverse
to the flow `Φ`), is `Φ^t : M → M` minimal for every `t ∈ ℝ` with `t ≠ 0`?
-/

namespace OMA.S_mo_87448

open scoped Manifold ContDiff

/-- A smooth (`C^∞`) flow `Φ : ℝ × M → M` on a smooth `d`-manifold `M` without boundary. -/
def IsSmoothFlow (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (Φ : ℝ × M → M) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
    𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ Φ ∧
  (∀ x : M, Φ (0, x) = x) ∧
  (∀ s t : ℝ, ∀ x : M, Φ (s + t, x) = Φ (s, Φ (t, x)))

/-- A flow `Φ : ℝ × M → M` is minimal if every `ℝ`-orbit is dense in `M`. -/
def IsMinimalFlow {M : Type} [TopologicalSpace M] (Φ : ℝ × M → M) : Prop :=
  ∀ x : M, Dense (Set.range (fun t : ℝ => Φ (t, x)))

/-- The time-`t` map `Φ^t` of a flow `Φ` is minimal if every `ℤ`-orbit
`{(Φ^t)^k(x) = Φ(k * t, x) : k ∈ ℤ}` is dense in `M`. -/
def IsMinimalTimeMap {M : Type} [TopologicalSpace M] (Φ : ℝ × M → M) (t : ℝ) : Prop :=
  ∀ x : M, Dense (Set.range (fun k : ℤ => Φ ((k : ℝ) * t, x)))

/-- Existence of a nonempty closed smooth codimension-1 embedded submanifold `S ⊆ M`
everywhere transverse to the flow `Φ`: locally near every `p ∈ S`, `S` is cut out as the
zero locus of a smooth function `φ` whose derivative along the flow at `p` is nonzero. -/
def HasClosedTransverseSection (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (Φ : ℝ × M → M) : Prop :=
  ∃ S : Set M, S.Nonempty ∧ IsClosed S ∧
    ∀ p ∈ S, ∃ (U : Set M) (φ : M → ℝ),
      IsOpen U ∧ p ∈ U ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) ∞ φ U ∧
      (∀ q ∈ U, q ∈ S ↔ φ q = 0) ∧
      deriv (fun t : ℝ => φ (Φ (t, p))) 0 ≠ 0

theorem main :
    ∀ {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M]
      (Φ : ℝ × M → M),
      IsSmoothFlow d Φ →
      IsMinimalFlow Φ →
      (∃ t : ℝ, IsMinimalTimeMap Φ t) ∧
      (¬ HasClosedTransverseSection d Φ → ∀ t : ℝ, t ≠ 0 → IsMinimalTimeMap Φ t) := by
  sorry

end OMA.S_mo_87448

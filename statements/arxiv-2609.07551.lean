import Mathlib

/-!
# Rigidity of Euclidean dual connections with invariant midpoints

Source: https://arxiv.org/html/2609.07551#S9, Conjecture 9.1.

We use the Euclidean metric to encode the cubic form by a bilinear
connection tensor K. Total symmetry is imposed on ⟪K(u,v), w⟫.
The two geodesic equations have connection tensors K and -K.
The midpoint identity is local at each initial point. Small initial
velocities select the local geodesic branches defined by the exponential
maps at zero.
-/

namespace OMA.S_arxiv_2609_07551

open scoped ContDiff

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev ConnectionTensor (d : ℕ) := Space d →L[ℝ] Space d →L[ℝ] Space d

def CubicSymmetric {d : ℕ} (K : ConnectionTensor d) : Prop :=
  ∀ u v w : Space d,
    inner ℝ (K u v) w = inner ℝ (K v u) w ∧
    inner ℝ (K u v) w = inner ℝ (K u w) v

def Geodesic {d : ℕ} (Ω : Set (Space d)) (K : Space d → ConnectionTensor d)
    (γ : ℝ → Space d) : Prop :=
  Set.MapsTo γ (Set.Icc 0 1) Ω ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 γ t) ∧
  ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    deriv (deriv γ) t + K (γ t) (deriv γ t) (deriv γ t) = 0

def MidpointInvariant {d : ℕ} (Ω : Set (Space d)) (K : Space d → ConnectionTensor d) : Prop :=
  ∀ x ∈ Ω, ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧
    ∀ γ η : ℝ → Space d, Geodesic Ω K γ → Geodesic Ω (-K) η →
      γ 0 ∈ Metric.ball x δ → γ 0 = η 0 → γ 1 = η 1 →
      ‖deriv γ 0‖ < r → ‖deriv η 0‖ < r →
      γ (1 / 2) + η (1 / 2) = γ 0 + γ 1

theorem main : ∀ (d : ℕ) (Ω : Set (Space d)) (K : Space d → ConnectionTensor d),
    IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ K Ω →
    (∀ x ∈ Ω, CubicSymmetric (K x)) → MidpointInvariant Ω K →
    ∀ x ∈ Ω, ∀ y ∈ Ω, K x = K y := by
  sorry

end OMA.S_arxiv_2609_07551

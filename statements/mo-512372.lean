import Mathlib

/-!
# Completeness of the manifold of stabilizing static feedback gains

Source: https://mathoverflow.net/questions/512372 (Liu Hui).
Formalization prepared by Kiyan1929 with Codex.

We use the consistent negative-feedback convention F = A - B K. Replacing K by
-K gives the positive-feedback convention. The continuous-time Lyapunov
criterion characterizes a Hurwitz F by a positive definite solution of the
dual Lyapunov equation. Its primal Gramian Y is unique and smooth in F.

We state the primary completeness question using the finite-length curve
criterion. In a finite-dimensional Riemannian manifold, completeness is
equivalent to every C¹ curve of bounded speed on (0,1) having an endpoint in
the manifold as t tends to 1 (Hopf–Rinow, or continuation of unit-speed
geodesics). A curve is written in the graph coordinates (K,Y_K). The unit
speed bound loses no generality by rescaling a terminal subinterval. The
source also asks about a curvature sign, a separate geometric property.
-/
namespace OMA.S_mo_512372
open Matrix Set Filter
open scoped Topology
noncomputable section

abbrev Mat (r c : ℕ) := Matrix (Fin r) (Fin c) ℝ

/-- The usual dual Lyapunov criterion for continuous-time stability. -/
def Hurwitz {n : ℕ} (F : Mat n n) : Prop :=
  ∃ P : Mat n n, P.PosDef ∧ Fᵀ * P + P * F = -1

/-- The normalized controllability Gramian of a stable closed loop. -/
def IsGramian {n : ℕ} (F Y : Mat n n) : Prop :=
  Y.PosDef ∧ F * Y + Y * Fᵀ = -1

def curveVelocity {r c : ℕ} (γ : ℝ → Mat r c) (t : ℝ) : Mat r c :=
  fun i j => deriv (fun s => γ s i j) t

def smoothCurve {r c : ℕ} (γ : ℝ → Mat r c) : Prop :=
  ∀ i j, ContDiffOn ℝ 1 (fun t => γ t i j) (Ioo 0 1)

/-- Squared Riemannian speed for trace(U Y^α Uᵀ), with the spectral power. -/
def squaredSpeed {n m : ℕ} (α : ℝ) (Y : Mat n n) (U : Mat m n) : ℝ :=
  (U * cfc (fun x : ℝ => x ^ α) Y * Uᵀ).trace

def completeGainMetric {n m : ℕ} (A : Mat n n) (B : Mat n m) (α : ℝ) : Prop :=
  ∀ (K : ℝ → Mat m n) (Y : ℝ → Mat n n),
    smoothCurve K → smoothCurve Y →
    (∀ t ∈ Ioo (0 : ℝ) 1, Hurwitz (A - B * K t) ∧ IsGramian (A - B * K t) (Y t)) →
    (∀ t ∈ Ioo (0 : ℝ) 1, squaredSpeed α (Y t) (curveVelocity K t) ≤ 1) →
    ∃ K₁ : Mat m n, Hurwitz (A - B * K₁) ∧
      ∀ i j, Tendsto (fun t => K t i j) (𝓝[<] (1 : ℝ)) (𝓝 (K₁ i j))

/-- Does every stabilizable continuous-time plant admit a positive power of
the Gramian for which the Riemannian metric on its stabilizing gains is complete? -/
theorem main : ∀ (n m : ℕ), 0 < n → 0 < m →
    ∀ (A : Mat n n) (B : Mat n m), (∃ K : Mat m n, Hurwitz (A - B * K)) →
      ∃ α : ℝ, 0 < α ∧ completeGainMetric A B α := by
  sorry

end
end OMA.S_mo_512372

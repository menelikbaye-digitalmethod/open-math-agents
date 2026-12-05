import Mathlib

/-! # Norm estimate for parabolic SPDE solution
https://mathoverflow.net/questions/466167

An energy estimate for variational solutions (zero flux or homogeneous Dirichlet
boundary conditions). We take the integrated Itô energy balance as input, so no
existence theory or construction of a stochastic integral is needed. The q's
include the square roots of the covariance eigenvalues. G is the spatial
gradient of the solution. The estimate applies also to nonseparable coefficients.
-/
namespace OMA.S_mo_466167
open MeasureTheory Set
abbrev D (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable def energy {d : ℕ} (Λ : Set (D d)) (u : D d → ℝ) : ℝ := ∫ x in Λ, |u x| ^ 2
noncomputable def density {d : ℕ} (q : ℕ → D d → ℝ) (x : D d) := ∑' k, (q k x)^2
noncomputable def rate {d : ℕ} (q : ℕ → D d → ℝ) (g₁ g₂ : ℝ → D d → ℝ) (s : ℝ) (x z : D d) := -2 * g₁ s z * ‖z‖^2 + density q x * (g₂ s z)^2

theorem main : ∀ (d : ℕ), 0 < d → ∀ (Λ : Set (D d)), IsOpen Λ → Bornology.IsBounded Λ → Λ.Nonempty →
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T ν K A B : ℝ), 0 < T → 0 < ν → 0 ≤ K → 0 ≤ A → 0 ≤ B → K * B ≤ 2 * ν →
  ∀ (q : ℕ → D d → ℝ) (g₁ g₂ : ℝ → D d → ℝ),
    (∀ x ∈ Λ, Summable (fun k => (q k x)^2) ∧ density q x ≤ K) →
    (∀ s ∈ Icc 0 T, ∀ z, ν ≤ g₁ s z ∧ (g₂ s z)^2 ≤ A + B * ‖z‖^2) →
  ∀ (X : ℝ → Ω → D d → ℝ) (G : ℝ → Ω → D d → D d) (M : ℝ → Ω → ℝ),
    (∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, MemLp (X t ω) 2 (volume.restrict Λ)) →
    (∀ t ∈ Icc 0 T, Integrable (fun ω => energy Λ (X t ω)) P) →
    (∀ t ∈ Icc 0 T, Integrable (M t) P ∧ ∫ ω, M t ω ∂P = 0) →
    (∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P,
      (∀ s ∈ Icc 0 t, IntegrableOn (fun x => rate q g₁ g₂ s x (G s ω x)) Λ) ∧
      IntervalIntegrable (fun s => ∫ x in Λ, rate q g₁ g₂ s x (G s ω x)) volume 0 t ∧
      energy Λ (X t ω) = energy Λ (X 0 ω) + (∫ s in (0:ℝ)..t, ∫ x in Λ, rate q g₁ g₂ s x (G s ω x)) + M t ω) →
    ∀ t ∈ Icc 0 T, (∫ ω, energy Λ (X t ω) ∂P) ≤ (∫ ω, energy Λ (X 0 ω) ∂P) + t * volume.real Λ * K * A := by sorry
end OMA.S_mo_466167

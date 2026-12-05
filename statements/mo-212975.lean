import Mathlib

open scoped InnerProductSpace

namespace OMA.S_mo_212975

/-- `tr` is a faithful normal tracial state on the von Neumann algebra `M ⊆ B(H)`:
linear on `M`, tracial, positive, faithful, normalised (`tr 1 = 1`), and normal (a countable
sum of vector functionals `x ↦ ⟪ξ_k, x ξ_k⟫` with `Σ ‖ξ_k‖² < ∞`). A von Neumann algebra
carrying such a trace is a finite von Neumann algebra. -/
def IsFaithfulNormalTrace {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ) : Prop :=
  (∀ x ∈ M, ∀ y ∈ M, tr (x + y) = tr x + tr y) ∧
  (∀ (c : ℂ), ∀ x ∈ M, tr (c • x) = c * tr x) ∧
  (∀ x ∈ M, ∀ y ∈ M, tr (x * y) = tr (y * x)) ∧
  (∀ x ∈ M, 0 ≤ (tr (star x * x)).re ∧ (tr (star x * x)).im = 0) ∧
  (∀ x ∈ M, tr (star x * x) = 0 → x = 0) ∧
  tr 1 = 1 ∧
  (∃ ξ : ℕ → H, Summable (fun k => ‖ξ k‖ ^ 2) ∧ ∀ x ∈ M, tr x = ∑' k, ⟪ξ k, x (ξ k)⟫_ℂ)

/--
MathOverflow 212975, "Rank–nullity theorem for finite von Neumann algebras"
(https://mathoverflow.net/questions/212975).

Let `M ⊆ B(H)` be a finite von Neumann algebra with a trace `tr`, let `p ∈ M` be a projection
and `T : pH → H` a linear map such that `im(T) = q₁H` and `ker(T) = q₂H` with `q₁, q₂ ∈ M`
projections. Question: is it true that `tr(p) = tr(q₁) + tr(q₂)`?

Translation choices: "finite von Neumann algebra with a trace" is a `VonNeumannAlgebra H`
with a faithful normal tracial state (`IsFaithfulNormalTrace`); projections are self-adjoint
idempotents; `T` is an arbitrary `ℂ`-linear map on the subspace `pH = range p` (as in the
question; no boundedness or membership in `M` is assumed); `ker(T) = q₂H` is read inside `H`.
-/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ), IsFaithfulNormalTrace M tr →
      ∀ p ∈ M, ∀ q₁ ∈ M, ∀ q₂ ∈ M,
        p * p = p → star p = p → q₁ * q₁ = q₁ → star q₁ = q₁ → q₂ * q₂ = q₂ → star q₂ = q₂ →
        ∀ T : LinearMap.range (p : H →ₗ[ℂ] H) →ₗ[ℂ] H,
          LinearMap.range T = LinearMap.range (q₁ : H →ₗ[ℂ] H) →
          (LinearMap.ker T).map (Submodule.subtype _) = LinearMap.range (q₂ : H →ₗ[ℂ] H) →
          tr p = tr q₁ + tr q₂ := by
  sorry

end OMA.S_mo_212975

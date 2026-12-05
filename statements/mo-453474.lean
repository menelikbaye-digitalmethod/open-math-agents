import Mathlib

/-!
# Weak maximal L¹ norms in finite von Neumann subalgebras

Source: https://mathoverflow.net/questions/453474

Let N be a von Neumann subalgebra of a finite von Neumann algebra M with
faithful normal trace. The question asks whether the weak maximal L¹
norm of a sequence in N, computed using compressions in N, is at most
a constant times the norm computed using compressions in M. The constant
may depend on the inclusion and trace. The terms of the sequence may be
arbitrary operators.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_453474

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A concrete von Neumann algebra is equal to its bicommutant. -/
def IsVonNeumann (M : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))) = M

/-- An orthogonal projection in a star algebra. -/
def IsProjection {A : Type*} [Mul A] [Star A] (e : A) : Prop :=
  e * e = e ∧ star e = e

/-- Normality of the trace is expressed on increasing nets of projections
using directed sets and least upper bounds in the projection order. -/
def IsFaithfulNormalTrace (M : StarSubalgebra ℂ (H →L[ℂ] H)) (τ : M →ₗ[ℂ] ℂ) : Prop :=
  (∀ a, 0 ≤ (τ (star a * a)).re ∧ (τ (star a * a)).im = 0) ∧
  (∀ a, τ (star a * a) = 0 → a = 0) ∧
  (∀ a b, τ (a * b) = τ (b * a)) ∧
  ∀ s : Set M, s.Nonempty → DirectedOn (fun p q => p * q = p) s →
    (∀ p ∈ s, IsProjection p) →
    ∀ e : M, IsProjection e →
      (∀ p ∈ s, p * e = p) →
      (∀ q : M, IsProjection q → (∀ p ∈ s, p * q = p) → e * q = e) →
      (τ e).re = sSup ((fun p => (τ p).re) '' s)

/-- Weak maximal L¹ norm with compressing projections drawn from A. -/
noncomputable def weakMaximalNorm {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (τ : M →ₗ[ℂ] ℂ) (A : Set M) (x : ℕ → M) : ℝ≥0∞ :=
  ⨆ cutoff : ℝ, ⨆ _ : 0 < cutoff, ENNReal.ofReal cutoff *
    sInf {c | ∃ e ∈ A, IsProjection e ∧
      (∃ r < cutoff, ∀ n : ℕ, ‖e * x n * e‖ ≤ r) ∧ c = ENNReal.ofReal (τ (1 - e)).re}

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M N : StarSubalgebra ℂ (H →L[ℂ] H)), IsVonNeumann M → IsVonNeumann N →
    N ≤ M → ∀ (τ : M →ₗ[ℂ] ℂ), IsFaithfulNormalTrace M τ →
      ∃ C : ℝ, 0 < C ∧
        ∀ x : ℕ → M, (∀ n, (x n : H →L[ℂ] H) ∈ N) →
          weakMaximalNorm τ {e | (e : H →L[ℂ] H) ∈ N} x ≤
            ENNReal.ofReal C * weakMaximalNorm τ Set.univ x := by
  sorry

end OMA.S_mo_453474

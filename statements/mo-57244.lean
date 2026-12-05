import Mathlib

/-!
# A commuting symplectic action on a tensor power of the spin representation

Source: https://mathoverflow.net/questions/57244
Credit: @qitanda

Use the compact real spin group, its complex spin module in a unitary basis, and
the complex symplectic group. A spinor model is a star representation of the real
negative-definite Clifford algebra on complex matrices of size (2^k). Restricting
it to the even spin group gives the spin representation. Matrix entries of its
tensor power are products in the elementary tensor basis.

The source gives the equality of dimensions of the invariant tensors and the
symplectic module of highest weight (k ω_{r-1}). After identifying these vector
spaces, one may prescribe its action on the invariant tensors. We ask for an
extension of each such symplectic action. The existence question allows a choice
of identification.
-/

namespace OMA.S_mo_57244
noncomputable section

abbrev form (k : ℕ) := QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (2*k+1) => (-1:ℝ))
abbrev Spin (k : ℕ) := ↥(spinGroup (form k))
abbrev Sp (r : ℕ) := ↥(Matrix.symplecticGroup (Fin (r-1)) ℂ)
abbrev SpinorModel (k : ℕ) := CliffordAlgebra (form k) →⋆ₐ[ℝ] Matrix (Fin (2^k)) (Fin (2^k)) ℂ
abbrev Index (k r : ℕ) := Fin (2*r) → Fin (2^k)
abbrev Tensors (k r : ℕ) := EuclideanSpace ℂ (Index k r)

def tensorMatrix {k : ℕ} (r : ℕ) (A : Matrix (Fin (2^k)) (Fin (2^k)) ℂ) :
    Matrix (Index k r) (Index k r) ℂ := fun i j => ∏ t, A (i t) (j t)

def tensorOp {k : ℕ} (r : ℕ) (S : SpinorModel k) (g : Spin k) :
    Tensors k r →L[ℂ] Tensors k r :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Index k r)) (tensorMatrix r (S (g : CliffordAlgebra (form k))))

def fixedTensors {k : ℕ} (r : ℕ) (S : SpinorModel k) : Submodule ℂ (Tensors k r) :=
  ⨅ g : Spin k, LinearMap.ker ((tensorOp r S g).toLinearMap - LinearMap.id)

def CommutesWithSpin {k r : ℕ} (S : SpinorModel k)
    (τ : Sp r →* (Tensors k r ≃ₗ[ℂ] Tensors k r)) : Prop :=
  ∀ h g v, τ h (tensorOp r S g v) = tensorOp r S g (τ h v)

/-- Existence of the commuting action, including realization of any chosen
symplectic module of the dimension of the invariant tensors. -/
theorem main : ∀ (k r : ℕ) (S : SpinorModel k),
    (∃ τ : Sp r →* (Tensors k r ≃ₗ[ℂ] Tensors k r), CommutesWithSpin S τ) ∧
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Sp r →* (W ≃ₗ[ℂ] W)),
      Module.finrank ℂ W = Module.finrank ℂ (fixedTensors r S) →
      ∃ (e : W ≃ₗ[ℂ] fixedTensors r S) (τ : Sp r →* (Tensors k r ≃ₗ[ℂ] Tensors k r)),
        CommutesWithSpin S τ ∧ ∀ h w, τ h (e w : Tensors k r) = (e (σ h w) : Tensors k r) := by
  sorry
end
end OMA.S_mo_57244

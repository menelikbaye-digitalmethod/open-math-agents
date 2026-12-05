import Mathlib

/-!
# Traces mixing tensor products of Fourier coefficients on symmetric groups

Source: https://mathoverflow.net/questions/503265
Credit: @t1c1

For 0-1 valued f on a finite group G with f(x⁻¹) = f(x) and fhat f σ = E_x f(x) σ(x)^*, the
question asks whether Tr(((fhat ρ₁ ⊗ ... ⊗ fhat ρₖ) * fhat (ρ₁ ⊗ ... ⊗ ρₖ))^2) ≥ 0 for all
irreducible unitary representations ρᵢ, and allows assuming G = S_n. `main` states the case
G = S_n, k = 2, for the real part of the trace (the trace is real). A unitary representation of
dimension d is a multiplicative map to unitary d × d complex matrices, irreducible when d > 0 and
the only invariant subspaces of `Fin d → ℂ` are 0 and everything; ⊗ is the Kronecker product.
-/

namespace OMA.S_mo_503265

open Matrix

/-- `ρ` is a unitary representation of `G` of dimension `d`: it is multiplicative and every
`ρ x` is a unitary `d × d` complex matrix. -/
def IsUnitaryRep {G : Type*} [Group G] {d : ℕ} (ρ : G → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ x y, ρ (x * y) = ρ x * ρ y) ∧ ∀ x, ρ x ∈ Matrix.unitaryGroup (Fin d) ℂ

/-- `ρ` is an irreducible unitary representation: a unitary representation of positive
dimension whose only invariant subspaces of `Fin d → ℂ` are `⊥` and `⊤`. -/
def IsIrrUnitaryRep {G : Type*} [Group G] {d : ℕ} (ρ : G → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsUnitaryRep ρ ∧ 0 < d ∧
    ∀ W : Submodule ℂ (Fin d → ℂ), (∀ x, ∀ w ∈ W, ρ x *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤

/-- The normalized Fourier transform: `fhat f σ = (1 / |G|) * ∑ x, f x * (σ x)ᴴ`. -/
noncomputable def fhat {G : Type*} [Fintype G] {ι : Type*} [Fintype ι]
    (f : G → ℂ) (σ : G → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ x, f x • (σ x)ᴴ

theorem main : ∀ (n : ℕ) (f : Equiv.Perm (Fin n) → ℂ),
    (∀ x, f x = 0 ∨ f x = 1) → (∀ x, f x⁻¹ = f x) →
    ∀ (d₁ d₂ : ℕ) (ρ₁ : Equiv.Perm (Fin n) → Matrix (Fin d₁) (Fin d₁) ℂ)
      (ρ₂ : Equiv.Perm (Fin n) → Matrix (Fin d₂) (Fin d₂) ℂ),
      IsIrrUnitaryRep ρ₁ → IsIrrUnitaryRep ρ₂ →
      0 ≤ ((Matrix.kronecker (fhat f ρ₁) (fhat f ρ₂) *
        fhat f (fun x => Matrix.kronecker (ρ₁ x) (ρ₂ x))) ^ 2).trace.re := by
  sorry

end OMA.S_mo_503265

import Mathlib

/-!
# An explicit p-adic Heisenberg extension over the Gaussian rationals

Source: https://mathoverflow.net/questions/208141

The field below is the compositum of an intrinsically specified family of finite
extensions of Q(i), taken in one fixed algebraic closure. Its finite layers
are computable by ray class fields. The multiplication law is that of the
upper unitriangular matrices with coordinates in positions (1,2), (2,3), (1,3).
-/

namespace OMA.S_mo_208141

open NumberField

noncomputable section

abbrev Base := CyclotomicField 4 ℚ
abbrev Subfield := IntermediateField Base (AlgebraicClosure Base)

/-- The finite Galois p-extensions of class at most two unramified away from p. -/
def Admissible (p : ℕ) (L : Subfield) : Prop :=
  FiniteDimensional Base L ∧ IsGalois Base L ∧
  IsPGroup p (L ≃ₐ[Base] L) ∧
  (⊤ : Subgroup (L ≃ₐ[Base] L)).lowerCentralSeries 2 = ⊥ ∧
  ∀ P : Ideal (𝓞 L), P.IsMaximal → (p : 𝓞 L) ∉ P →
    P.ramificationIdx (𝓞 Base) = 1

def heisenbergField (p : ℕ) : Subfield :=
  sSup {L | Admissible p L}

/-- Coordinates (a,b,c) on UT₃, with its product topology. -/
abbrev Coordinates (p : ℕ) [Fact p.Prime] :=
  PadicInt p × PadicInt p × PadicInt p

def matrixProduct {p : ℕ} [Fact p.Prime] (u v : Coordinates p) : Coordinates p :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2 + u.1 * v.2.1)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], IsGalois Base (heisenbergField p) ∧
      ∃ f : ((heisenbergField p) ≃ₐ[Base] (heisenbergField p)) ≃ₜ Coordinates p,
        ∀ σ τ, f (σ * τ) = matrixProduct (f σ) (f τ) := by
  sorry

end

end OMA.S_mo_208141

import Mathlib

/-! Source: https://mathoverflow.net/questions/462677 -/

open scoped ComplexOrder InnerProductSpace

namespace OMA.S_mo_462677

def PositiveDefinite {G H : Type} [Group G] [Star G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (φ : G → H →L[ℂ] H) : Prop :=
  ∀ f : G →₀ H, 0 ≤ f.sum fun s u => f.sum fun t v => ⟪φ (star s * t) v, u⟫_ℂ

/-- Operator-valued positive definiteness is equivalent to a Hilbert-space
factorization of the kernel into products of adjoints and bounded operators. -/
theorem main : ∀ (G H : Type) [Group G] [StarMul G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (φ : G → H →L[ℂ] H),
    PositiveDefinite φ ↔
      ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (V : G → H →L[ℂ] K),
        ∀ s t, φ (star s * t) = (V s).adjoint ∘L V t := by sorry

end OMA.S_mo_462677

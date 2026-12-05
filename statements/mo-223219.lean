import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The essential spectrum of a Bochner integral of self-adjoint operators

Source: https://mathoverflow.net/questions/223219

Let `𝓗` be a separable Hilbert space and `J : [0,1] → 𝓑(𝓗)` a continuous map whose values are
self-adjoint bounded operators, and let `I(J) = ∫₀¹ J(t) dt` be its Bochner integral. The
question's concrete form asks: if `σ_ess(J(t)) = [a(t), b(t)]` for every `t ∈ [0,1]`, is it true
that `σ_ess(I(J)) = [inf_t a(t), sup_t b(t)]`?

The answer is no. Here `𝓗 = ℓ²(ℕ, ℂ)`, the separable infinite-dimensional Hilbert space. The
essential spectrum of `T` is the set of `λ` for which `T - λ` is not Fredholm, meaning that it
does not have a finite-dimensional kernel, a closed range and a finite-dimensional cokernel. For
self-adjoint `T` this set is real, and it is recorded as a subset of `ℝ`.
-/

namespace OMA.S_mo_223219

/-- The Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev H : Type := lp (fun _ : ℕ => ℂ) 2

/-- `T` is a Fredholm operator: finite-dimensional kernel, closed range, finite-dimensional
cokernel. -/
def IsFredholm (T : H →L[ℂ] H) : Prop :=
  FiniteDimensional ℂ (LinearMap.ker (T : H →ₗ[ℂ] H)) ∧
    IsClosed (Set.range T) ∧
    FiniteDimensional ℂ (H ⧸ LinearMap.range (T : H →ₗ[ℂ] H))

/-- The (real part of the) essential spectrum: the real `λ` with `T - λ` not Fredholm. -/
def essSpectrum (T : H →L[ℂ] H) : Set ℝ :=
  {r | ¬ IsFredholm (T - (r : ℂ) • (1 : H →L[ℂ] H))}

theorem main :
    ¬ ∀ (J : ℝ → (H →L[ℂ] H)) (a b : ℝ → ℝ),
      Continuous J →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (J t)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, a t ≤ b t ∧ essSpectrum (J t) = Set.Icc (a t) (b t)) →
      BddBelow (a '' Set.Icc 0 1) → BddAbove (b '' Set.Icc 0 1) →
      essSpectrum (∫ t in (0 : ℝ)..1, J t) =
        Set.Icc (sInf (a '' Set.Icc 0 1)) (sSup (b '' Set.Icc 0 1)) := by
  sorry

end OMA.S_mo_223219

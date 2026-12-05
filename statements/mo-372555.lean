import Mathlib

/-!
# On strong resolvent convergence of unbounded operators

MathOverflow #372555 asks: given a sequence of unbounded self-adjoint operators `Δ_N` on a fixed
domain `D` of `L²(ℝ)` whose resolvents satisfy `((Δ_N - i)⁻¹ - i Id) φ → 0` for every `φ ∈ L²(ℝ)`,
and a positive multiplication operator `V ∈ L²_loc(ℝ)` blowing up as `|x| → ∞` with `D ⊆ D(V)`,
must `(Id + V (Δ_N - i)⁻¹)⁻¹` converge strongly to `(i (V - i))⁻¹`?

We formalize the negative answer on `H := L²(ℝ, ℂ)` with respect to Lebesgue measure `volume`:
there exist a continuous strictly positive function `V : ℝ → ℝ` blowing up at infinity with
`V² ∈ L¹_loc(ℝ)`, a dense domain `D ⊆ D(V)`, the multiplication operator `M_V : D →ₗ[ℂ] H`,
unbounded self-adjoint operators `Δ N : D →ₗ[ℂ] H` (symmetric with bounded resolvents
`R N = (Δ N - i)⁻¹` and `R_neg N = (Δ N + i)⁻¹` mapping `H` bijectively onto `D`) satisfying
`R N φ → i • φ` for all `φ ∈ H`, and bounded two-sided inverses `T N` of `Id + M_V ∘ R N`,
yet strong convergence `T N ψ → T_lim ψ` fails for some `ψ ∈ H`, where `T_lim` is multiplication
by `(i (V - i))⁻¹`.

Source: https://mathoverflow.net/questions/372555
-/

namespace OMA.S_mo_372555

open MeasureTheory Filter

noncomputable abbrev H := MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)

theorem main :
    ∃ (V : ℝ → ℝ) (D : Submodule ℂ H) (M_V : D →ₗ[ℂ] H)
      (Δ : ℕ → D →ₗ[ℂ] H) (R R_neg T : ℕ → H →L[ℂ] H) (T_lim : H →L[ℂ] H),
      Continuous V ∧
      (∀ x : ℝ, 0 < V x) ∧
      Tendsto V (cocompact ℝ) atTop ∧
      LocallyIntegrable (fun x : ℝ => (V x) ^ 2) volume ∧
      Dense (D : Set H) ∧
      (∀ φ : H, φ ∈ D → MemLp (fun x : ℝ => (V x : ℂ) * φ x) 2 volume) ∧
      (∀ φ : D, (M_V φ : ℝ → ℂ) =ᵐ[volume] fun x : ℝ => (V x : ℂ) * (φ : H) x) ∧
      (∀ φ : H, (T_lim φ : ℝ → ℂ) =ᵐ[volume]
        fun x : ℝ => (Complex.I * ((V x : ℂ) - Complex.I))⁻¹ * φ x) ∧
      (∀ N : ℕ, ∀ C : ℝ, ∃ φ : D, C * ‖(φ : H)‖ < ‖Δ N φ‖) ∧
      (∀ N : ℕ, ∀ φ ψ : D, inner ℂ (Δ N φ) (ψ : H) = inner ℂ (φ : H) (Δ N ψ)) ∧
      (∀ N : ℕ, ∀ φ : H, ∃ h : R N φ ∈ D, Δ N ⟨R N φ, h⟩ - Complex.I • R N φ = φ) ∧
      (∀ N : ℕ, ∀ φ : D, R N (Δ N φ - Complex.I • (φ : H)) = (φ : H)) ∧
      (∀ N : ℕ, ∀ φ : H, ∃ h : R_neg N φ ∈ D, Δ N ⟨R_neg N φ, h⟩ + Complex.I • R_neg N φ = φ) ∧
      (∀ N : ℕ, ∀ φ : D, R_neg N (Δ N φ + Complex.I • (φ : H)) = (φ : H)) ∧
      (∀ φ : H, Tendsto (fun N : ℕ => R N φ) atTop (nhds (Complex.I • φ))) ∧
      (∀ N : ℕ, ∀ φ : H, ∃ h : R N (T N φ) ∈ D, T N φ + M_V ⟨R N (T N φ), h⟩ = φ) ∧
      (∀ N : ℕ, ∀ φ : H, ∃ h : R N φ ∈ D, T N (φ + M_V ⟨R N φ, h⟩) = φ) ∧
      (∃ ψ : H, ¬ Tendsto (fun N : ℕ => T N ψ) atTop (nhds (T_lim ψ))) := by
  sorry

end OMA.S_mo_372555

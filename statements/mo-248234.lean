import Mathlib

/-!
# Involutions on power series C[[X_1, ..., X_n]]

Source: https://mathoverflow.net/questions/248234
Credit: @Andyi955

Let `R = MvPowerSeries (Fin n) ℂ` be the ring of formal power series `ℂ[[X_1, ..., X_n]]`
in `n` indeterminates over the complex numbers. The question asks whether every `ℂ`-algebra
automorphism `σ : R ≃ₐ[ℂ] R` of order `2` (an involution, i.e., `∀ f, σ (σ f) = f`) can be
conjugated by a formal change of coordinates `φ : R ≃ₐ[ℂ] R` into a sign-flip map sending each
indeterminate `X_i` to `± X_i`.

Conventions:
* A `ℂ`-algebra automorphism of `ℂ[[X_1, ..., X_n]]` is modeled as
  `MvPowerSeries (Fin n) ℂ ≃ₐ[ℂ] MvPowerSeries (Fin n) ℂ`.
* We state the result for all `n : ℕ` and all involutions `∀ f, σ (σ f) = f` (which includes
  the identity as well as order-2 automorphisms).
* The conjugated automorphism `φ.symm ∘ σ ∘ φ` equals `MvPowerSeries.subst (fun i => ε i • X i)`
  on all power series `f` for signs `ε : Fin n → ℂ` with `ε i = 1 ∨ ε i = -1`, which in
  particular maps `X i ↦ ± X i`.
-/

namespace OMA.S_mo_248234

theorem main :
    ∀ (n : ℕ) (σ : MvPowerSeries (Fin n) ℂ ≃ₐ[ℂ] MvPowerSeries (Fin n) ℂ),
      (∀ f, σ (σ f) = f) →
      ∃ (φ : MvPowerSeries (Fin n) ℂ ≃ₐ[ℂ] MvPowerSeries (Fin n) ℂ) (ε : Fin n → ℂ),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ∀ f, φ.symm (σ (φ f)) =
          MvPowerSeries.subst (fun i => ε i • MvPowerSeries.X i) f := by
  sorry

end OMA.S_mo_248234

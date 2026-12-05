import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Helmholtz decomposition of compactly supported fields

Source: https://mathoverflow.net/questions/422046/helmholtz-decomposition-of-compactly-supported-fields
(MikeTeX, 8 May 2022; CC BY-SA 4.0).
Credit: @dzako

Question: Let `F` be a smooth vector field in `ℝ³` which vanishes outside a compact domain `V`.
By the Helmholtz decomposition theorem, there exist a scalar field `Φ` and a vector field `A` such
that `F = ∇Φ + ∇ × A`. Do there always exist smooth fields `Φ` and `A` which also vanish outside
`V` and satisfy `F = ∇Φ + ∇ × A`?

Conventions:
* `ℝ³` is modeled as `Fin 3 → ℝ`.
* `partialDeriv i g x` is the `i`-th coordinate partial derivative `∂_i g(x)` via `deriv`.
* `grad Φ x` is the gradient `(∂_0 Φ(x), ∂_1 Φ(x), ∂_2 Φ(x))` and `curl A x` is the 3D curl
  `(∂_1 A_2 - ∂_2 A_1, ∂_2 A_0 - ∂_0 A_2, ∂_0 A_1 - ∂_1 A_0)(x)`.
* `main` states the affirmative answer: for every compact domain `V ⊆ ℝ³` and every smooth vector
  field `F : ℝ³ → ℝ³` vanishing outside `V`, there exist smooth `Φ : ℝ³ → ℝ` and `A : ℝ³ → ℝ³`
  vanishing outside `V` such that `F x = grad Φ x + curl A x` for all `x ∈ ℝ³`.
-/

namespace OMA.S_mo_422046

open scoped ContDiff

/-- Partial derivative `∂_i g(x)` along coordinate `i : Fin 3` on `ℝ³ = Fin 3 → ℝ`. -/
noncomputable def partialDeriv (i : Fin 3) (g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun t : ℝ => g (Function.update x i t)) (x i)

/-- Gradient `∇Φ(x)` of a scalar field `Φ : (Fin 3 → ℝ) → ℝ`. -/
noncomputable def grad (Φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => partialDeriv i Φ x

/-- Curl `∇ × A(x)` of a 3D vector field `A : (Fin 3 → ℝ) → (Fin 3 → ℝ)`. -/
noncomputable def curl (A : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => match i with
  | 0 => partialDeriv 1 (fun y => A y 2) x - partialDeriv 2 (fun y => A y 1) x
  | 1 => partialDeriv 2 (fun y => A y 0) x - partialDeriv 0 (fun y => A y 2) x
  | 2 => partialDeriv 0 (fun y => A y 1) x - partialDeriv 1 (fun y => A y 0) x

/-- Affirmative answer to MathOverflow 422046: every smooth vector field on `ℝ³` vanishing outside
a compact set `V` admits a Helmholtz decomposition `F = ∇Φ + ∇ × A` with smooth `Φ` and `A`
vanishing outside `V`. -/
theorem main :
    ∀ (V : Set (Fin 3 → ℝ)), IsCompact V →
    ∀ (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      ContDiff ℝ ∞ F →
      (∀ x, x ∉ V → F x = 0) →
      ∃ (Φ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
        ContDiff ℝ ∞ Φ ∧
        ContDiff ℝ ∞ A ∧
        (∀ x, x ∉ V → Φ x = 0) ∧
        (∀ x, x ∉ V → A x = 0) ∧
        ∀ x : Fin 3 → ℝ, F x = grad Φ x + curl A x := by
  sorry

end OMA.S_mo_422046

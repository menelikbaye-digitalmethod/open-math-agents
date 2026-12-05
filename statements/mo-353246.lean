import Mathlib

/-!
# Multilinear Morse functions on the n-torus (MathOverflow 353246)

Source: https://mathoverflow.net/questions/353246
Credit: Sudharsan Rajendiran

View the torus `T^n = ∏ S¹` as a subset of `ℝ^{2n} = ∏ ℝ²`. The question asks: is it true that a
generic `n`-multilinear functional `ω` on `ℝ²` (a tensor in `T^n_0(ℝ²)`) restricts to a Morse
function on `T^n`, where generic means outside a Haar (Lebesgue) null set of tensors? The asker
finds this reasonable and verifies it for `n = 1, 2`; the thread has no answer. We state the
affirmative answer to this first question only. The follow-up question (whether a generic
`ω` has the minimal number `2^n` of critical points) is not included.

Conventions:
* A multilinear functional on `(ℝ²)^n` is given by its coefficients `c : (Fin n → Fin 2) → ℝ`
  in the basis `e*_{s(1)} ⊗ ⋯ ⊗ e*_{s(n)}`; Lebesgue measure on the coefficient space is the
  Haar measure on `T^n_0(ℝ²)`.
* The restriction to `T^n` is written in angle coordinates: `f(θ) = ω(e^{iθ_1}, …, e^{iθ_n})`
  with `e^{iθ} = (cos θ, sin θ)`. Since `θ ↦ (e^{iθ_k})_k` is a local diffeomorphism
  `ℝ^n → T^n`, `ω|_{T^n}` is Morse iff `f` is Morse on `ℝ^n`: at every critical point of `f`
  (first derivative zero) the Hessian (second derivative) is a nondegenerate bilinear form.
-/

namespace OMA.S_mo_353246

open MeasureTheory

/-- The multilinear functional with coefficients `c`, evaluated at `(e^{iθ_1}, …, e^{iθ_n})`. -/
noncomputable def torusFun {n : ℕ} (c : (Fin n → Fin 2) → ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∑ s : Fin n → Fin 2, c s *
    ∏ k : Fin n, (if s k = 0 then Real.cos (θ k) else Real.sin (θ k))

/-- `g : ℝ^n → ℝ` is Morse: at every critical point the Hessian is nondegenerate. -/
def IsMorse {n : ℕ} (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ θ : Fin n → ℝ, fderiv ℝ g θ = 0 →
    ∀ v : Fin n → ℝ, (∀ w : Fin n → ℝ, fderiv ℝ (fderiv ℝ g) θ v w = 0) → v = 0

/-- Affirmative answer: for every `n`, Lebesgue-almost every multilinear functional on `(ℝ²)^n`
restricts to a Morse function on the torus `T^n`. -/
theorem main : ∀ n : ℕ, ∀ᵐ c : (Fin n → Fin 2) → ℝ, IsMorse (torusFun c) := by sorry

end OMA.S_mo_353246

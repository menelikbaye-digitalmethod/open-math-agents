import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# How are the infinity norm of Fourier transforms of sign vectors distributed?

Source: https://mathoverflow.net/questions/208877
Credit: @yhay81

The source defines the `n`-dimensional discrete Fourier transform by the matrix
`D_{s,t} = ω^{st}` with `ω = exp(-2πi/n)` (indices `s, t ∈ {0, …, n-1}`), and states:
"Notice that `D` is `√n` times a unitary. Observe that for any `x`, it holds that
`‖Dx‖_∞ ≥ ‖x‖₂`, and in particular if `x ∈ {±1}^n`, `‖Dx‖_∞ ≥ √n`." These three facts are
stated here for every `n ≥ 1` and `x ∈ ℂ^n`: `D Dᴴ = n I` (entrywise: the rows of `D` are
orthogonal of squared length `n`), some entry of `Dx` has absolute value at least `‖x‖₂`, and
for a sign vector some entry has absolute value at least `√n`.

Not stated here: the source's question (the distribution of `‖Dx‖_∞` for a uniformly random
sign vector `x`), the Chernoff bound it quotes, and the constructions with `‖Dx‖_∞ = √(n+1)`.
-/

namespace OMA.S_mo_208877

open Complex

/-- `ω = exp(-2πi/n)`. -/
noncomputable def ω (n : ℕ) : ℂ := Complex.exp (-2 * Real.pi * Complex.I / n)

/-- `(Dx)_s = ∑_t ω^{st} x_t`. -/
noncomputable def dft (n : ℕ) (x : Fin n → ℂ) (s : Fin n) : ℂ :=
  ∑ t : Fin n, ω n ^ ((s : ℕ) * (t : ℕ)) * x t

/-- `D` is `√n` times a unitary, `‖Dx‖_∞ ≥ ‖x‖₂`, and `‖Dx‖_∞ ≥ √n` for sign vectors. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      (∀ t t' : Fin n, ∑ s : Fin n, ω n ^ ((t : ℕ) * (s : ℕ)) *
          (starRingEnd ℂ) (ω n ^ ((t' : ℕ) * (s : ℕ))) = if t = t' then (n : ℂ) else 0) ∧
      (∀ x : Fin n → ℂ, ∃ s : Fin n, Real.sqrt (∑ t, ‖x t‖ ^ 2) ≤ ‖dft n x s‖) ∧
      (∀ x : Fin n → ℂ, (∀ t, x t = 1 ∨ x t = -1) →
        ∃ s : Fin n, Real.sqrt n ≤ ‖dft n x s‖) := by
  sorry

end OMA.S_mo_208877

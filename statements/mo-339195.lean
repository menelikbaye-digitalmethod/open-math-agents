import Mathlib

/-!
# Nahm's equations with poles and conservation of characteristic polynomial
Source: https://mathoverflow.net/questions/339195
Credit: @pankajarm
What is stated: For any positive-domain solution `X, A : ℝ → Matrix (Fin n) (Fin n) ℂ` of the
complex Nahm equation `dX/dy + [A, X] = 0` on `(0, ∞)`, the usual pointwise characteristic
polynomial `(X y).charpoly` is independent of `y > 0`.
Reading choices: Matrix differentiation is stated entrywise via `HasDerivAt` so the statement is
independent of any choice of matrix norm. The equation is stated on `(0, ∞)` to allow poles at
`y = 0` as in Section 3.3 of Gaiotto and Witten, and for general `n × n` complex matrices (which
includes `sl_n(ℂ)`). The characteristic polynomial is Mathlib's `Matrix.charpoly`, i.e.
`det (λ I - X y)`.
Asks left out: None; the clarification that the characteristic polynomial is the standard
pointwise `Matrix.charpoly` (rather than `det (y I - X y)`) is built into the statement.
How it is settled: Proved. By Jacobi's formula, for every `λ : ℂ` the derivative of
`det (λ I - X y)` equals `tr (adj (λ I - X y) * (-(dX/dy)))`, which vanishes identically by
`adj M * M = M * adj M = det M • I` and cyclicity of the trace; hence `(X y).charpoly.eval λ`
is constant on `(0, ∞)` for every `λ : ℂ`, so `(X y).charpoly` is constant.
-/

namespace OMA.S_mo_339195

theorem main :
    ∀ (n : ℕ) (X A : ℝ → Matrix (Fin n) (Fin n) ℂ),
      (∀ y > 0, ∀ i j,
        HasDerivAt (fun t => X t i j) (-(A y * X y - X y * A y) i j) y) →
      ∀ y₁ > 0, ∀ y₂ > 0, (X y₁).charpoly = (X y₂).charpoly := by
  sorry

end OMA.S_mo_339195

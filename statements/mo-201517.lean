import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Interval.Finset.Nat

/-!
# t-analogue of the symmetric power of an additive character over 𝔽_q^*

Source: https://mathoverflow.net/questions/201517 (2015).
Credit: @yhay81

The question defines the `t`-analogue of the `n`-th symmetric power of a function `f` on a group
by the recursion `sym⁰ = 1`, `symⁿ_t f = (1/n) ∑_{k=1}^n t^{k-1} f_k · sym^{n-k}_t f`, where
`f_k(x) = f(x^k)`, and says that it is easy to see that this recursion is the Laplace
expansion of a certain `n × n` determinant, displayed for `n = 4`:
`sym⁴_t f = det [[f₁/4, f₂/4, f₃/4, f₄/4], [-t, f₁/3, f₂/3, f₃/3], [0, -t, f₁/2, f₂/2],
[0, 0, -t, f₁]]`.

Stated here: that `n = 4` identity, pointwise: for elements `f 1, …, f 4` and `t` of a field of
characteristic zero (the values of `f_k` and `t` at a fixed group element), any sequence `s`
with `s 0 = 1` that satisfies the recursion has `s 4` equal to the displayed determinant.

Not stated here: the general `n × n` determinant, the specialisations `t = ±1, 0` to symmetric,
exterior and tensor powers of characters, and the question about additive characters of `𝔽_q^*`.
-/

namespace OMA.S_mo_201517

/-- The recursion for `symⁿ_t f` at `n = 4` is the displayed `4 × 4` determinant. -/
theorem main :
    ∀ (K : Type) [Field K] [CharZero K] (f : ℕ → K) (t : K) (s : ℕ → K), s 0 = 1 →
      (∀ n, 0 < n → s n = (1 / n) * ∑ k ∈ Finset.Icc 1 n, t ^ (k - 1) * f k * s (n - k)) →
        s 4 = Matrix.det !![f 1 / 4, f 2 / 4, f 3 / 4, f 4 / 4;
          -t, f 1 / 3, f 2 / 3, f 3 / 3;
          0, -t, f 1 / 2, f 2 / 2;
          0, 0, -t, f 1] := by
  sorry

end OMA.S_mo_201517

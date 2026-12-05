import Mathlib

/-!
# Riordan arrays, the A-matrix, and Somos 4 sequences

Authors: Paul Barry (title: Riordan arrays, the A-matrix, and Somos 4 sequences).
Source: https://arxiv.org/abs/1912.01126 , Proposition 8 (Section 3, A-matrices and Somos conjectures).

Proposition 8 (the paper's own result; the abstract's headline claim is a conjecture, Conjecture 6/14, which is not
formalized here). The Bell matrix `(t_{n,k})` with A-matrix `[[1,a,b],[1,c,d]]` and `ρ = 0` satisfies
`t_{n,k} = t_{n-1,k-1} + a t_{n-1,k} + b t_{n-1,k+1} + t_{n-2,k-1} + c t_{n-2,k} + d t_{n-2,k+1}`
with `t_{n,k} = 0` if `k < 0` or `k > n`, `t_{0,0} = 1`, `t_{1,0} = a + 1`; and this is the Riordan array
`(G, F)` with `G = (1+x)/(1-ax-cx²) · c(x²(1+x)(b+dx)/(1-ax-cx²)²)`, `F = x G`,
where `c` is the generating function of the Catalan numbers (so `t_{n,k} = [x^n] G F^k`).
Conventions: indices are integers so that the zero-extension is literal; the recurrence is imposed for `n ≥ 1`, `k ≥ 0`
except at `(n,k) = (1,0)` where the paper prescribes the initial value `t_{1,0} = a + 1` instead; the scalars live in a
field `K` (the paper does not fix one); the printed formula in the paper has typos (`s` for `x`), the intended `F = x G` is used.
-/

namespace OMA.S_arxiv_1912_01126

open PowerSeries

/-- The generating function `c(x) = ∑ C_n x^n` of the Catalan numbers. -/
noncomputable def catalanSeries (K : Type*) [Field K] : PowerSeries K :=
  PowerSeries.mk fun n => (catalan n : K)

/-- The denominator `1 - a x - c x²`. -/
noncomputable def den {K : Type*} [Field K] (a c : K) : PowerSeries K :=
  1 - C a * X - C c * X ^ 2

/-- The argument `x²(1+x)(b+dx)/(1-ax-cx²)²` of the Catalan series. -/
noncomputable def arg {K : Type*} [Field K] (a b c d : K) : PowerSeries K :=
  X ^ 2 * (1 + X) * (C b + C d * X) * ((den a c) ^ 2)⁻¹

/-- The first component `G = (1+x)/(1-ax-cx²) · c(arg)` of the Riordan array. -/
noncomputable def rG {K : Type*} [Field K] (a b c d : K) : PowerSeries K :=
  (1 + X) * (den a c)⁻¹ * (catalanSeries K).subst (arg a b c d)

/-- The second component `F = x · G` of the Riordan array. -/
noncomputable def rF {K : Type*} [Field K] (a b c d : K) : PowerSeries K :=
  X * rG a b c d

/-- Proposition 8. -/
theorem main : ∀ {K : Type*} [Field K] (a b c d : K) (t : ℤ → ℤ → K),
    t 0 0 = 1 → t 1 0 = a + 1 →
    (∀ n k : ℤ, (k < 0 ∨ n < k) → t n k = 0) →
    (∀ n k : ℤ, 1 ≤ n → 0 ≤ k → (n, k) ≠ (1, 0) →
      t n k = t (n - 1) (k - 1) + a * t (n - 1) k + b * t (n - 1) (k + 1)
        + t (n - 2) (k - 1) + c * t (n - 2) k + d * t (n - 2) (k + 1)) →
    ∀ n k : ℕ, t n k = PowerSeries.coeff n (rG a b c d * rF a b c d ^ k) := by
  sorry

end OMA.S_arxiv_1912_01126

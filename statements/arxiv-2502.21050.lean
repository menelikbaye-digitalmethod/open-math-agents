import Mathlib

/-!
# Hankel determinants of convolution powers of Motzkin numbers

Source: Y. Wang, Z. Zhang, *Hankel determinants for convolution powers of Motzkin numbers*,
https://arxiv.org/abs/2502.21050 (Conjecture 3)

Let `M_n = ∑_k C(n, 2k) C_k` be the Motzkin numbers, `M(x) = ∑ M_n x^n`, and
`F(x, r) = M(x)^r`. For a power series `A(x) = ∑ a_n x^n` the Hankel determinant is
`H_n(A) = det (a_{i+j})_{0 ≤ i, j ≤ n-1}`, with `H_0(A) = 1`.

**Conjecture 3.** For `r ≡ 0 (mod 3)`,
`H_{rn}(F(x,r)) = H_{rn+1}(F(x,r)) = (-1)^n (n+1)^{r-1}`, and
`H_{rn+2}(F(x,r)) + H_{rn-1}(F(x,r)) = 3^2 α (n+1)^{r-1}` where `|α| = r(r-3)/18`.

## Formalization notes

* The paper considers `r ≥ 3` here (the cases `r = 1, 2` are treated separately), so we
  assume `3 ≤ r`.
* The second identity involves `H_{rn-1}`; we state it for `n ≥ 1`, with `α` allowed to depend
  on `r` and `n`.
* `convolutionPower r n` is the coefficient of `x^n` in `M(x)^r`, computed by repeated Cauchy
  products.
-/

namespace OMA.S_arxiv_2502_21050

/-- The Motzkin numbers `M_n = ∑_k C(n, 2k) C_k`. -/
def motzkin (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n (2 * k) * catalan k : ℕ)

/-- Coefficients of `M(x)^r`. -/
def convolutionPower : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | r + 1, n => ∑ k ∈ Finset.range (n + 1), convolutionPower r k * motzkin (n - k)

/-- The Hankel determinant `H_n(A) = det (a_{i+j})_{0 ≤ i, j ≤ n-1}` (so `H_0 = 1`). -/
def hankel (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  Matrix.det (fun i j : Fin n => a (i.val + j.val))

/-- Conjecture 3 of Wang and Zhang. -/
theorem main :
    ∀ r : ℕ, 3 ≤ r → r % 3 = 0 → ∀ n : ℕ,
      (hankel (convolutionPower r) (r * n) = (-1 : ℤ) ^ n * ((n : ℤ) + 1) ^ (r - 1) ∧
        hankel (convolutionPower r) (r * n + 1) = (-1 : ℤ) ^ n * ((n : ℤ) + 1) ^ (r - 1)) ∧
      (1 ≤ n → ∃ α : ℚ, |α| = (r : ℚ) * ((r : ℚ) - 3) / 18 ∧
        ((hankel (convolutionPower r) (r * n + 2) + hankel (convolutionPower r) (r * n - 1) : ℤ) : ℚ)
          = 3 ^ 2 * α * ((n : ℚ) + 1) ^ (r - 1)) := by
  sorry

end OMA.S_arxiv_2502_21050

import Mathlib

/-!
# Catalan Hankel determinants as determinants of the matrices `H_n^{(p)}(0, 0)`

The question defines matrices `H_n^{(p)}(k, c) = (h)_{i,j=0}^{n-1}`: `H_n^{(0)}(k, c)` has entry
`1` at `(i, j)` if `i + j = k + 2l` for some `l ≥ 0` and `|j - i| ≤ k`, and `0` otherwise, and for
`p > 0`: `H^{(p)}(0, c) = c H^{(p-1)}(0, c) + H^{(p-1)}(1, c)`,
`H^{(p)}(k, c) = H^{(p-1)}(k-1, c) + c H^{(p-1)}(k, c) + H^{(p-1)}(k+1, c)` for `k ≥ 1`.
It states the connection with Hankel determinants: for the sequence
`a = (1, 0, 1, 0, 2, 0, 5, 0, 14, 0, ...)` (Catalan numbers interleaved with zeros),
`det (a(i + j + p))_{i,j=0}^{n-1} = det H_n^{(p)}(0, 0)`.

This file formalizes that identity for the finite range `1 ≤ n ≤ 4` and `0 ≤ p ≤ 3`. The
question's actual ask (a direct closed formula for the determinants of `H_n^{(p)}(k, c)` in the
literature) and the identity for all `n, p` are not formalized.

Source: https://mathoverflow.net/questions/22420
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_22420

/-- The sequence `(1, 0, 1, 0, 2, 0, 5, 0, 14, 0, ...)`: Catalan numbers at even indices, zero at odd. -/
def a (m : ℕ) : ℤ := if m % 2 = 0 then (catalan (m / 2) : ℤ) else 0

/-- `H_n^{(0)}(k, c)`: entry `1` if `i + j = k + 2l` (`l ≥ 0`) and `|j - i| ≤ k`, else `0`. -/
def base (n k : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if k ≤ (i : ℕ) + j ∧ ((i : ℕ) + j - k) % 2 = 0 ∧ (i : ℤ) - j ≤ k ∧ (j : ℤ) - i ≤ k then 1 else 0

/-- `H_n^{(p)}(k, c)`, by the recursion on `p` from the question. -/
def H (n : ℕ) (c : ℤ) (p : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℤ :=
  Nat.rec (fun k => base n k)
    (fun _ ih k => Nat.casesOn k (c • ih 0 + ih 1) (fun k' => ih k' + c • ih (k' + 1) + ih (k' + 2)))
    p

theorem main : ∀ n ∈ Finset.Icc 1 4, ∀ p ∈ Finset.range 4,
    (Matrix.of fun (i j : Fin n) => a ((i : ℕ) + j + p)).det = (H n 0 p 0).det := by
  sorry

end OMA.S_mo_22420

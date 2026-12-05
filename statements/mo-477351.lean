import Mathlib

/-!
# A coefficient transform for a product generating function

Source: https://mathoverflow.net/questions/477351
Credit: @marcusbuffett

Question (MathOverflow 477351, 2024). Let `f` be an integer-valued function, `c` an integer
sequence and `a` the integer sequence with
`∑ c_N x^N = ∑ a(m) x^m ∏_{k=1}^{m+1} (1 - f(k) x^k)`.
Start with the vector `ν = (c_0, c_1, ..., c_{n-1})` (indexed `ν_1, ..., ν_n`), and for `i`
from `1` to `⌊n/2⌋` and for `j` from `2i` to `n` apply `ν_j := f(i) ν_{j-i} + ν_j`. The asker
conjectures that afterwards `ν_i = a(i-1)` for every `i`, and asks for a proof.

`main` states this conjecture.

Conventions:
* `f`, `c`, `a` are functions `ℕ → ℤ`; only `f k` with `k ≥ 1` is used.
* The generating-function identity is stated coefficientwise: the coefficient of `x^N` on the
  right only involves the terms with `m ≤ N`, so it is the coefficient of `x^N` of the
  polynomial `∑_{m ≤ N} a(m) x^m ∏_{k=1}^{m+1} (1 - f(k) x^k)`.
* The vector is a function `ℕ → ℤ` whose entries `1, ..., n` are `ν_1, ..., ν_n`; the other
  entries are never read or written. The updates are performed in place, in the stated order.
-/

namespace OMA.S_mo_477351

open Polynomial

/-- The inner loop for a fixed `i`: for `j` from `2i` to `n`, `ν_j := f(i) ν_{j-i} + ν_j`. -/
def pass (f : ℕ → ℤ) (n i : ℕ) (v : ℕ → ℤ) : ℕ → ℤ :=
  (List.range' (2 * i) (n + 1 - 2 * i)).foldl
    (fun w j => Function.update w j (f i * w (j - i) + w j)) v

/-- The whole transform of `ν = (c_0, ..., c_{n-1})`: the passes `i = 1, ..., ⌊n/2⌋`. -/
def transform (f c : ℕ → ℤ) (n : ℕ) : ℕ → ℤ :=
  (List.range' 1 (n / 2)).foldl (fun v i => pass f n i v) (fun j => c (j - 1))

/-- The conjecture: after the transform, `ν_i = a(i-1)` for `1 ≤ i ≤ n`. -/
theorem main : ∀ f c a : ℕ → ℤ,
    (∀ N : ℕ, c N = (∑ m ∈ Finset.range (N + 1),
      C (a m) * X ^ m * ∏ k ∈ Finset.Icc 1 (m + 1), (1 - C (f k) * X ^ k)).coeff N) →
    ∀ n i : ℕ, 1 ≤ i → i ≤ n → transform f c n i = a (i - 1) := by
  sorry

end OMA.S_mo_477351

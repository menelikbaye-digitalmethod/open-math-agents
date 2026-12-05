import Mathlib

/-!
# A248667: every composite term is a product of two terms greater than one

Source: https://oeis.org/A248667
Credit: @marcusbuffett

`p(n, x)` is the numerator of `1 + 1/(nx+1) + 1/((nx+1)(nx+2)) + ... +
1/((nx+1)(nx+2)...(nx+n-1))` written over the denominator `(nx+1)(nx+2)...(nx+n-1)`, so
`p(n, x) = Σ_{j=0}^{n-1} Π_{i=j+1}^{n-1} (nx + i)`. A248667 lists the `n ≥ 1` for which the
coefficients of `p(n, x)` are relatively prime (`p(n, x)` is primitive over the integers).

Conjecture (Mikhail Kurkov, Apr 09 2022): any composite term can be represented as a product
`a(i) a(j)` with `i > 1`, `j > 1` in at least one way. Since `a(1) = 1` and the sequence is
increasing, `i > 1` means `a(i) > 1`, so the conjecture is stated on the set of terms.
-/

namespace OMA.S_oeis_a248667

open Polynomial

/-- `p(n, x) = Σ_{j=0}^{n-1} Π_{i=j+1}^{n-1} (n x + i)`. -/
noncomputable def p (n : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range n, ∏ i ∈ Finset.Ico (j + 1) n, (C (n : ℤ) * X + C (i : ℤ))

/-- `n` is a term of A248667. -/
def InA248667 (n : ℕ) : Prop := 0 < n ∧ (p n).IsPrimitive

theorem main :
    ∀ n : ℕ, InA248667 n → 1 < n → ¬ n.Prime →
      ∃ a b : ℕ, InA248667 a ∧ InA248667 b ∧ 1 < a ∧ 1 < b ∧ n = a * b := by
  sorry

end OMA.S_oeis_a248667

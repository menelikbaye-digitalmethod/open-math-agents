import Mathlib

/-!
# A subsequence expressed in terms of a sum with a triangle
Source: https://mathoverflow.net/questions/403711
Credit: @Aryan-Poonacha
The source asks: Is there a way to prove it? The asserted formula is
a((4^n−1)/3,2,q) = a((4^n−1)/3,q,2) = ∑ (q−1)^(n−k) T(n,k). I omit the further questions about other parameters and triangles.
There was no accepted answer on 2026-11-29. The answer and proof here are
this submission’s own. The sequence is specified by its defining equations:
in the even recurrence its half-index is written 2^i (2b+1), so its
2-adic valuation is i. These equations determine all entries from smaller
indices. The coefficient rule in the source is
[x^(n-k)y^k]P(n,0), so the polynomial rows below specialize y to one.
-/
namespace OMA.S_mo_403711

open scoped BigOperators

noncomputable def weight (j : ℕ) : Polynomial ℝ :=
  let t : ℝ := j
  Polynomial.C (t * (t + 1) / 2) * Polynomial.X +
    Polynomial.C ((t + 1) * (t + 2) / 2)

noncomputable def row : ℕ → ℕ → Polynomial ℝ
  | 0, _ => 1
  | n + 1, h => ∑ j ∈ Finset.range (h + 1), weight j * row n (j + 1)

noncomputable def T (n k : ℕ) : ℝ := (row n 0).coeff (n - k)

theorem main : ∀ a : ℕ → ℝ → ℝ → ℝ,
    (∀ p q, a 0 p q = 1) →
    (∀ n p q, a (2*n+1) p q = a n p q) →
    (∀ i b p q, a (2^(i+1)*(2*b+1)) p q =
      p*a (2^i*(2*b+1)) p q + q*a (2^(i+1)*b) p q + a (2^i*(4*b+1)) p q) →
    ∀ (n : ℕ) (q : ℝ),
    let m : ℕ := (4 ^ n - 1) / 3
    a m 2 q = a m q 2 ∧
      a m q 2 = ∑ k ∈ Finset.range (n + 1), (q - 1) ^ (n - k) * T n k := by
  sorry

end OMA.S_mo_403711

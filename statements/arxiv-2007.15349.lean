import Mathlib

namespace OMA.S_arxiv_2007_15349

noncomputable def denom (m j : ℕ) : ℝ := (j.factorial : ℝ) * ((m : ℝ) + j)

/-- Coefficients of the inverse Kazhdan–Lusztig polynomial of the uniform
matroid Uₘ,𝑑 of rank d on m + d elements, in the factorial form of Theorem 3.3. -/
noncomputable def coefficient (m d j : ℕ) : ℝ :=
  if 2 * j < d then
    ((m + d).factorial : ℝ) / (m - 1).factorial * ((d : ℝ) - 2 * j) *
      (denom m j)⁻¹ * (denom m (d - j))⁻¹
  else 0

/--
Alice L. L. Gao and Matthew H. Y. Xie, *The inverse Kazhdan–Lusztig polynomial
of a matroid*, arXiv:2007.15349v1, Proposition 4.3
(https://arxiv.org/abs/2007.15349).

The uniform-matroid coefficients are log-concave and have no internal zeros.
The positivity clause gives the entire nonzero support.
-/
theorem main : ∀ (m d : ℕ), 1 ≤ m → 1 ≤ d →
    (∀ j, 0 < coefficient m d j ↔ 2 * j < d) ∧
    ∀ j, coefficient m d j * coefficient m d (j + 2) ≤ coefficient m d (j + 1) ^ 2 :=
  by sorry

end OMA.S_arxiv_2007_15349

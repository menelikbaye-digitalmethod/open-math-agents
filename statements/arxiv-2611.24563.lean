import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2611_24563

noncomputable def chernAtOne (k d : ℕ) : Polynomial ℤ :=
  ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
    ∏ i ∈ I, (Polynomial.C (i.val : ℤ) +
      Polynomial.C ((d - i.val : ℕ) : ℤ) * Polynomial.X)

noncomputable def schurCoefficient (k j d : ℕ) : ℤ :=
  (chernAtOne k d).coeff j -
    (if j = 0 then 0 else (chernAtOne k d).coeff (j - 1))

noncomputable def newtonCoefficient (k j N : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (N + 1),
    (-1 : ℤ) ^ (N - d) * (N.choose d : ℤ) * schurCoefficient k j d

/-- The unshifted Newton rows of the rank-two Chern Schur coefficients are log-concave. -/
theorem main :
    ∀ (k j : ℕ), 2 * j ≤ k →
      let B := newtonCoefficient k j
      (∀ N : ℕ, 0 ≤ B N) ∧
      (∀ N : ℕ, B N * B (N + 2) ≤ (B (N + 1)) ^ 2) ∧
      (∀ a b c : ℕ, a < b → b < c → B a ≠ 0 → B c ≠ 0 → B b ≠ 0) := by
  sorry

end OMA.S_arxiv_2611_24563

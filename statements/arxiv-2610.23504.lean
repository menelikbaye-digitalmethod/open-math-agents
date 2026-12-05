import Mathlib

/-!
# Convergence criterion under MCAR: the reported weight stays within a fraction of its mean iff α > 1/2

Source: https://arxiv.org/abs/2610.23504 (Ashwin K. Seshadri and Abhishek Pal Majumder, Weighted
spatial averages with missing observations: Convergence and accuracy of delta-method variance
approximations, Proposition 2.1 (Convergence on nonempty reporting patterns, label prop:var-conv),
last sentence)

> Suppose that m_S = E S > 0 and that E r_i² < ∞ for every site. If, whenever at least one site
> reports, the denominator stays within a fixed fraction q̄ < 1 of its mean,
> |S − E S| / E S ≤ q̄ almost surely on {S > 0},
> then the series in Eq. (2) converges absolutely on every nonempty reporting pattern, and the
> second moment of r̂ on these patterns may be computed term by term. Under MCAR, condition (3)
> holds if and only if α > 1/2.

Setting (Section 2 and Table 1 of the paper): N sites with weights β_i > 0, ∑_i β_i = 1;
reporting indicators s_i, under MCAR independent Bernoulli(α) with availability α ∈ (0, 1);
the denominator is the total reported weight S = ∑_i β_i s_i, and under MCAR E S = α.

What is stated: only the MCAR clause (last sentence) of Proposition 2.1: condition (3) holds
for some q̄ < 1 if and only if α > 1/2. The convergence part of the proposition is not stated.

Conventions: sites are `Fin N`; a reporting pattern is the set `T : Finset (Fin N)` of reporting
sites (s_i = 1 iff i ∈ T), so S = ∑_{i ∈ T} β_i; E S is replaced by its MCAR value α. Under MCAR
the pattern T has probability α^|T| (1 − α)^(N − |T|), and the sample space is finite, so
"almost surely on {S > 0}" means: for every pattern T of positive probability with S > 0.
-/

namespace OMA.S_arxiv_2610_23504

theorem main :
    ∀ (N : ℕ) (β : Fin N → ℝ) (α : ℝ), (∀ i, 0 < β i) → ∑ i, β i = 1 → 0 < α → α < 1 →
      ((∃ q : ℝ, q < 1 ∧ ∀ T : Finset (Fin N),
          0 < α ^ T.card * (1 - α) ^ (N - T.card) → 0 < ∑ i ∈ T, β i →
            |∑ i ∈ T, β i - α| / α ≤ q) ↔ 1 / 2 < α) := by
  sorry

end OMA.S_arxiv_2610_23504

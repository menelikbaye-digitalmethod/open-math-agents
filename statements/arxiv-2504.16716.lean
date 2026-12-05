import Mathlib

/-!
# The count of the sectors (0, kJ) in the proof of Theorem 4.2 (diagonal Calabi-Yau case)

Source: https://arxiv.org/abs/2504.16716 (Marco Aldi, Andrija Peruničić, *Invertible Calabi-Yau Orbifolds over Finite Fields*,
proof of Theorem 4.2, label thm:4.2)

The theorem concerns a diagonal $n \times n$ Berglund-Hübsch matrix $A$ with $n \ge 3$ and
$JA^{-T}J^T = 1$, under the assumption

> that for all $i\le i\le n$ the weights $w_i=m(JA^{-T})_i$, where $m$ is the smallest integer
> such that each $w_i$ is an integer, are pairwise coprime.

and its proof contains the count

> The elements $(\gamma,\lambda)\in G^T\times G$ such that $\delta(\gamma,\lambda)\neq 0$ are of
> the form: 1) $(0, kJ)$ for $k\in \{1,\ldots,l-1\}$ not divisible by any $A_{ii}$, where $l$ is
> the least common multiple of the $A_{ii}$, or 2) [...] so the total number of elements in 1) is
> $l - \sum_{i=1}^n (\frac{l}{A_{ii}}-1) - 1 = n - 1$

What is stated: this count. For a diagonal matrix $A = \mathrm{diag}(a_1, \ldots, a_n)$ with
positive integer entries, $n \ge 3$, $JA^{-T}J^T = \sum_i 1/a_i = 1$ and pairwise coprime weights
$w_i = l / a_i$, the number of $k \in \{1, \ldots, l - 1\}$ divisible by none of the $a_i$ is
$n - 1$. The remaining Berglund-Hübsch conditions (regular sequence, $\det A \mid p - 1$) only
involve the prime $p$ and play no role in this count, so they are omitted: the statement is the
count for every such diagonal matrix (this is slightly more general than in the theorem). The
rest of Theorem 4.2 (the point count) is not stated here.

Conventions: the diagonal entries are `a : Fin n → ℕ`, all positive. `J = (1, …, 1)`, so
`JA^{-T}J^T = ∑ i, 1 / a i` (computed in `ℚ`) and `(JA^{-T})_i = 1 / a i`; the smallest positive
integer `m` with every `m / a i` an integer is `l = lcm (a 1, …, a n)` (`Finset.univ.lcm a`), so
the weights are `w i = l / a i` (exact division, as `a i ∣ l`). The set `{1, …, l − 1}` is
`Finset.Ioo 0 l`.
-/

namespace OMA.S_arxiv_2504_16716

theorem main : ∀ (n : ℕ) (a : Fin n → ℕ), 3 ≤ n → (∀ i, 0 < a i) →
    ∑ i, (1 : ℚ) / (a i : ℚ) = 1 →
    (∀ i j, i ≠ j → Nat.Coprime (Finset.univ.lcm a / a i) (Finset.univ.lcm a / a j)) →
    ((Finset.Ioo 0 (Finset.univ.lcm a)).filter (fun k => ∀ i, ¬ a i ∣ k)).card = n - 1 := by
  sorry

end OMA.S_arxiv_2504_16716

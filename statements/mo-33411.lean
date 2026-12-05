import Mathlib

/-!
# A generalisation of the equation `n = ab + ac + bc`

Source: https://mathoverflow.net/questions/33411
Credit: @petepp2

The set of positive integers `n` not of the form `n = ab + ac + bc` with integers `0 < a < b < c` is
finite. The question asks whether the same holds for every number `m` of variables: is there `n₀`
such that every `n > n₀` can be written as
$$n = x_1 \cdots x_m \left(\frac{1}{x_1} + \cdots + \frac{1}{x_m}\right)
  = \sum_{i=1}^{m} \prod_{j \ne i} x_j, \qquad 0 < x_1 < x_2 < \cdots < x_m ?$$

We state the positive answer for all `m ≥ 2`. For `m = 1` the expression is the empty product `1`
for every `x₁`, so the question is degenerate there, and the source clearly means `m ≥ 2` (it
starts from `m = 3`). The right-hand side is written with integers only, as the sum over `i` of
the product of the `x_j` with `j ≠ i`; `x` is a strictly increasing map `Fin m → ℕ` with positive
values.
-/

namespace OMA.S_mo_33411

/-- MathOverflow 33411: for every `m ≥ 2` there is `n₀` such that every `n > n₀` equals
$\sum_{i} \prod_{j \ne i} x_j$ for some integers $0 < x_1 < \cdots < x_m$. -/
theorem main : ∀ m : ℕ, 2 ≤ m → ∃ n₀ : ℕ, ∀ n > n₀, ∃ x : Fin m → ℕ,
    (∀ i, 0 < x i) ∧ StrictMono x ∧ n = ∑ i, ∏ j ∈ Finset.univ.erase i, x j := by
  sorry

end OMA.S_mo_33411

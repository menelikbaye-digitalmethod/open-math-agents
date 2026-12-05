import Mathlib

/-!
# Barely lonely runners and very lonely runners

Source: https://arxiv.org/abs/1912.06034
Credit: @marcusbuffett

Row text (Kravitz, Barely lonely runners and very lonely runners):
More precisely, we conjecture that for each choice of $v_1, \ldots, v_n$, we have either
$\text{ML}(v_1, \ldots, v_n)=s/(ns+1)$ for some $s \in \mathbb{N}$ or
$\text{ML}(v_1, \ldots, v_n) \geq 1/n$.

The source defines, for positive integer speeds $v_1, \ldots, v_n$, the maximum loneliness
$\text{ML}(v_1, \ldots, v_n)=\max_{t \in \mathbb{R}}\min_{1 \leq i \leq n} \Vert tv_i \Vert$, where
$\Vert x \Vert$ is the distance from $x$ to the nearest integer.

Reading choices:
* `distNearestInt x = |x - round x|` is the distance from `x` to the nearest integer.
* `ML v` is the supremum over real `t` of the minimum over `i` of `distNearestInt (t * v i)`.
  The source writes a maximum; the supremum is attained, so both readings give the same number.
* The speeds form a set of positive integers, so `v : Fin n → ℕ` is injective with positive
  values, and `n ≥ 1`.
* `s` ranges over `ℕ` including `0`. The value `s = 0` would give `ML = 0`, which never occurs
  for positive speeds, so the convention for `ℕ` does not change the statement.
-/

namespace OMA.S_arxiv_1912_06034

/-- The distance from `x` to the nearest integer. -/
noncomputable def distNearestInt (x : ℝ) : ℝ := |x - round x|

/-- The maximum loneliness `ML(v_1, ..., v_n) = max_t min_i ‖t v_i‖`. -/
noncomputable def ML {n : ℕ} (v : Fin n → ℕ) : ℝ :=
  ⨆ t : ℝ, ⨅ i : Fin n, distNearestInt (t * (v i : ℝ))

/-- Kravitz's conjecture: for every set of `n ≥ 1` positive integer speeds, either
`ML = s / (n s + 1)` for some natural number `s`, or `ML ≥ 1 / n`. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ v : Fin n → ℕ, Function.Injective v → (∀ i, 0 < v i) →
      (∃ s : ℕ, ML v = (s : ℝ) / ((n : ℝ) * s + 1)) ∨ (1 : ℝ) / n ≤ ML v := by
  sorry

end OMA.S_arxiv_1912_06034

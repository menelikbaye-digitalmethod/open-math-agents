import Mathlib

/-!
# Green Function of Simple Random Walk on ℤᵈ

Source: https://mathoverflow.net/questions/65679
Problem on MathOverflow (CC BY-SA 4.0).

For `d ≥ 1`, let `p_n^{(d)}(x)` be the `n`-step transition probability from `0` to `x ∈ ℤᵈ`
of the simple symmetric random walk on `ℤᵈ`, defined recursively by
- `p_0^{(d)}(x) = 1` if `x = 0` and `0` otherwise,
- `p_{n+1}^{(d)}(x) = (1 / (2 d)) ∑_{j=1}^d (p_n^{(d)}(x - e_j) + p_n^{(d)}(x + e_j))`.

Let `G_d(x) = ∑'_{n : ℕ} p_n^{(d)}(x)` be the Green function of the walk, and consider the sum
$$S_d = \sum_{x \in \mathbb{Z}^d \setminus \{0\}} \left(\sqrt{1 + \frac{G_d(x)^2}{G_d(0)}} - 1\right).$$

We formalize the finiteness of `G_d(x)` and `S_d` for all `d ≥ 5`, together with the
conjecture asked in MathOverflow 65679 that `S_d → 0` as `d → ∞`.
-/

namespace OMA.S_mo_65679

/-- The `n`-step transition probability from `0` to `x ∈ ℤᵈ` of the simple symmetric
random walk on `ℤᵈ`. -/
noncomputable def srwProb (d : ℕ) : ℕ → (Fin d → ℤ) → ℝ
  | 0, x => if x = 0 then 1 else 0
  | n + 1, x =>
      (1 / (2 * d : ℝ)) *
        ∑ j : Fin d, (srwProb d n (x - Pi.single j 1) + srwProb d n (x + Pi.single j 1))

/-- The Green function `G_d(x) = ∑'_{n : ℕ} p_n^{(d)}(x)` of the simple symmetric
random walk on `ℤᵈ`. -/
noncomputable def greenFun (d : ℕ) (x : Fin d → ℤ) : ℝ :=
  ∑' n : ℕ, srwProb d n x

/-- The sum `S_d = ∑_{x ≠ 0} (√(1 + G_d(x)² / G_d(0)) - 1)` from MathOverflow 65679. -/
noncomputable def greenSum (d : ℕ) : ℝ :=
  ∑' x : {x : Fin d → ℤ // x ≠ 0},
    (Real.sqrt (1 + (greenFun d x.1) ^ 2 / greenFun d 0) - 1)

theorem main :
    (∀ d : ℕ, 5 ≤ d →
      (∀ x : Fin d → ℤ, Summable (fun n => srwProb d n x)) ∧
      Summable (fun x : {x : Fin d → ℤ // x ≠ 0} =>
        Real.sqrt (1 + (greenFun d x.1) ^ 2 / greenFun d 0) - 1)) ∧
    Filter.Tendsto greenSum Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_65679

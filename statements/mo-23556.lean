import Mathlib

/-!
# Cyclic coordinate thresholding

Source: Sylvain Sardy, https://mathoverflow.net/questions/23556
Credit: @ihor-sokoliuk

The author's paper https://www.unige.ch/~sardy/Papers/smoothSJS.pdf,
Section 5.1, specifies γ ≥ 0 (take ν = 1 for the question here).
At a zero score the updated coefficient is zero, the continuous value of
the entire expression. At γ = 0 the update is ordinary least squares.
The columns are indexed first. The residual omits the column being updated.
One time step changes one coordinate, starting with the first column.
-/

namespace OMA.S_mo_23556

/-- The new coefficient in column i with all other coefficients held fixed. -/
noncomputable def coefficient {n p : ℕ} (X : Fin p → Fin n → ℝ) (y : Fin n → ℝ)
    (lam gamma : ℝ) (a : Fin p → ℝ) (i : Fin p) : ℝ :=
  let s := ∑ k, (y k - ∑ j ∈ Finset.univ.erase i, a j * X j k) * X i k
  s / (∑ k, (X i k) ^ 2) * (max (|s| - lam) 0 / |s|) ^ gamma

/-- The sequence after each individual coordinate update, cycling in column order. -/
noncomputable def trajectory {n p : ℕ} (X : Fin (p+1) → Fin n → ℝ)
    (y : Fin n → ℝ) (lam gamma : ℝ) (a : Fin (p+1) → ℝ) :
    ℕ → Fin (p+1) → ℝ
  | 0 => a
  | t+1 =>
    let b := trajectory X y lam gamma a t
    let i : Fin (p+1) := ⟨t % (p+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    Function.update b i (coefficient X y lam gamma b i)

/-- Does every starting vector converge to a fixed point, and is that point
independent of the starting vector? A fixed point is unchanged in every coordinate. -/
theorem main : ∀ (n p : ℕ) (X : Fin (p+1) → Fin n → ℝ) (y : Fin n → ℝ)
    (lam gamma : ℝ), LinearIndependent ℝ X → 0 < lam → 0 ≤ gamma →
    (∀ a, ∃ b, (∀ i, coefficient X y lam gamma b i = b i) ∧
      Filter.Tendsto (trajectory X y lam gamma a) Filter.atTop (nhds b)) ∧
    (∀ b c, (∀ i, coefficient X y lam gamma b i = b i) →
      (∀ i, coefficient X y lam gamma c i = c i) → b = c) := by
  sorry

end OMA.S_mo_23556

import Mathlib

/-!
# Mixed partial derivatives of planar functions converging to delta distribution

Source: https://mathoverflow.net/questions/371920
Credit: @thomasfredrickson

Question: let `(f_k)_{k ∈ ℕ} ⊂ C²(ℝ²)` be strictly positive functions `f_k(x,y)` with
`‖f_k(x,·)‖_{L¹} = 1` for all `x ∈ ℝ`, such that for each `x ∈ ℝ`, `f_k(x,·) → δ_x` in the
distributional sense as `k → ∞`. Can we infer that for infinitely many `k ∈ ℕ` the mixed
derivatives `∂_y ∂_x log(f_k)` vanish (almost) nowhere on the diagonal `Δ = {(x,x) | x ∈ ℝ}`
(or any compact subset thereof)?

Formalization notes.
* `f k x y` is `f_k(x,y)`. Membership in `C²(ℝ²)` is `ContDiff ℝ 2` of the uncurried map on `ℝ × ℝ`.
* `‖f_k(x,·)‖_{L¹} = 1`: `f k x` is Lebesgue integrable with integral `1` (it is positive).
* Distributional convergence `f_k(x,·) → δ_x`: for every smooth (`C^n` for all `n`) compactly
  supported real test function `φ`, `∫ f_k(x,y) φ(y) dy → φ(x)` as `k → ∞`.
* `mixedLogDeriv f k x` is `∂_y ∂_x log f_k` at the diagonal point `(x,x)`: the derivative in `y`,
  at `y = x`, of `y ↦ ∂_x log f_k(x,y)`.
* The conclusion is the weakest of the readings the question offers: for infinitely many `k` there
  is a compact set `K ⊆ ℝ` (a compact piece `{(x,x) | x ∈ K}` of the diagonal) of positive
  Lebesgue measure such that the mixed derivative is nonzero at `(x,x)` for almost every `x ∈ K`.
  Vanishing nowhere on `Δ`, almost nowhere on `Δ`, or almost nowhere on every compact piece of `Δ`
  each imply it. Positive measure is required because an almost-everywhere condition on a null set
  says nothing.
-/

namespace OMA.S_mo_371920

/-- `∂_y ∂_x log f_k` evaluated at the diagonal point `(x, x)`. -/
noncomputable def mixedLogDeriv (f : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  deriv (fun y => deriv (fun s => Real.log (f k s y)) x) x

theorem main :
    ∀ f : ℕ → ℝ → ℝ → ℝ,
      (∀ k, ContDiff ℝ 2 (fun p : ℝ × ℝ => f k p.1 p.2)) →
      (∀ k x y, 0 < f k x y) →
      (∀ k x, MeasureTheory.Integrable (f k x) ∧ ∫ y, f k x y = 1) →
      (∀ (x : ℝ) (φ : ℝ → ℝ), (∀ n : ℕ, ContDiff ℝ n φ) → HasCompactSupport φ →
        Filter.Tendsto (fun k => ∫ y, f k x y * φ y) Filter.atTop (nhds (φ x))) →
      Set.Infinite {k : ℕ | ∃ K : Set ℝ, IsCompact K ∧ 0 < MeasureTheory.volume K ∧
        ∀ᵐ x ∂MeasureTheory.volume, x ∈ K → mixedLogDeriv f k x ≠ 0} := by
  sorry

end OMA.S_mo_371920

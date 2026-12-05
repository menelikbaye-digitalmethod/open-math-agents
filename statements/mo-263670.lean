import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Order.Basic

/-!
# Does a nontrivial notion of integral under logarithmic deformations of $\mathbb{R}_+$ exist?

Source: https://mathoverflow.net/questions/263670
Credit: @yhay81

For `h ≠ 0` the source deforms addition on `ℝ` (Maslov dequantization) to
`u +_h v = h log (e^{u/h} + e^{v/h})`, so that `u_1 +_h ⋯ +_h u_n = h log ∑_j e^{u_j/h}`.
Writing `◊` for the maximum when `h > 0` and for the minimum when `h < 0`, it states:
"it is easy to see that `h log ∑_j e^{u_j/h} = ◊_j u_j + h log ∑_j e^{(u_j - ◊_k u_k)/h}`.
Clearly, as `h → 0`, this tends to `◊_j u_j`." Both claims are stated here, for finitely many
(at least one) real numbers `u_j`; the limit is taken as `h ↓ 0` for the maximum and as `h ↑ 0`
for the minimum, as in the source.

Not stated here: the question itself, which asks for a notion of deformed integral.
-/

namespace OMA.S_mo_263670

open Filter Topology Finset

/-- The deformed sum `h log ∑ e^{u_j/h}` splits off the maximum (`h > 0`) or the minimum
(`h < 0`), and tends to the maximum as `h ↓ 0` and to the minimum as `h ↑ 0`. -/
theorem main :
    ∀ (n : ℕ) (u : Fin (n + 1) → ℝ),
      (∀ h : ℝ, 0 < h → h * Real.log (∑ j, Real.exp (u j / h)) =
          univ.sup' univ_nonempty u +
            h * Real.log (∑ j, Real.exp ((u j - univ.sup' univ_nonempty u) / h))) ∧
      (∀ h : ℝ, h < 0 → h * Real.log (∑ j, Real.exp (u j / h)) =
          univ.inf' univ_nonempty u +
            h * Real.log (∑ j, Real.exp ((u j - univ.inf' univ_nonempty u) / h))) ∧
      Tendsto (fun h : ℝ => h * Real.log (∑ j, Real.exp (u j / h))) (𝓝[>] 0)
        (𝓝 (univ.sup' univ_nonempty u)) ∧
      Tendsto (fun h : ℝ => h * Real.log (∑ j, Real.exp (u j / h))) (𝓝[<] 0)
        (𝓝 (univ.inf' univ_nonempty u)) := by
  sorry

end OMA.S_mo_263670

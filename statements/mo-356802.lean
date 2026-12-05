import Mathlib

/-!
# Points where singular sum is small

Source: https://mathoverflow.net/questions/356802
Credit: @thomasfredrickson

For points x_1, ..., x_N in the plane let
  F(x) = N^{-2} * sum_i sum_{j != i} |x_i - x_j|^{-2}.
The asker looks for a statement of the form: if F(x) <= 1 then |x| ⪆ N, where
|x| = (sum_i |x_i|^2)^{1/2} is the norm of the configuration (circles of radius sqrt N give
|x| = N and F of order 1), and in an edit asks whether this is too optimistic.

`main` answers that the hoped-for bound is false: there are no constant c > 0 and threshold N_0
such that every configuration of N >= N_0 distinct points with F(x) <= 1 has |x| >= c N.

Formalization notes:
- Points live in `EuclideanSpace ℝ (Fin 2)` (Euclidean norm); a configuration is
  `x : Fin N → EuclideanSpace ℝ (Fin 2)` and the points are required to be distinct
  (`Function.Injective x`), so every term |x_i - x_j|^{-2} with j != i is a genuine value.
- `F x` is N^{-2} times the double sum over ordered pairs i != j of (|x_i - x_j|^2)^{-1}.
- `confNorm x` is the Euclidean norm sqrt(sum_i |x_i|^2) of x in (ℝ^2)^N.
- "|x| ⪆ N" is read as |x| >= c N for some constant c > 0 and all large N; `main` refutes
  every such bound.
-/

namespace OMA.S_mo_356802

/-- `F(x) = N⁻² ∑ᵢ ∑_{j ≠ i} |xᵢ - xⱼ|⁻²`. -/
noncomputable def F {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / (N : ℝ) ^ 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹

/-- `|x| = (∑ᵢ |xᵢ|²)^{1/2}`, the norm of the configuration in `(ℝ²)ᴺ`. -/
noncomputable def confNorm {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (∑ i, ‖x i‖ ^ 2)

/-- The hoped-for bound "`F(x) ≤ 1` implies `|x| ⪆ N`" fails: no `c > 0` and `N₀` make
`|x| ≥ c N` hold for all configurations of `N ≥ N₀` distinct points with `F(x) ≤ 1`. -/
theorem main : ¬ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : Fin N → EuclideanSpace ℝ (Fin 2),
    Function.Injective x → F x ≤ 1 → c * N ≤ confNorm x := by
  sorry

end OMA.S_mo_356802

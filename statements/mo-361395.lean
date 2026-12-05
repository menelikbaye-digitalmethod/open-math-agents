import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Basic

/-!
# Number of solutions to linear diophantine equations, with natural coefficients in a box

Source: https://mathoverflow.net/questions/361395
Credit: @yhay81

The question counts solutions `x ∈ ℕ^k` of `∑ aᵢ xᵢ = c` with all `xᵢ ≤ d`. A comment states:
for fixed `k` and `aᵢ`, let `f(c)` be the number of solutions of `∑_{i=1}^k aᵢ xᵢ = c` (with
`xᵢ ∈ ℕ` unrestricted); then by inclusion-exclusion the number of solutions bounded by `xᵢ ≤ d`
equals `∑_{A ⊆ {a₁, …, a_k}} (-1)^{|A|} f(c - (d+1) ∑_{a ∈ A} a)`. That formula is stated
here, with positive weights `aᵢ ≥ 1` (so that `f` is finite), `f(m) = 0` for `m < 0`, and `A`
running over the subsets of the index set `{1, …, k}` (the comment's subsets of
`{a₁, …, a_k}`, read with repeated weights counted separately).

Not stated here: the question itself (a tight bound on the maximal number of bounded
solutions when `aᵢ = O(d 2^i)`) and the remarks on anticoncentration.
-/

namespace OMA.S_mo_361395

/-- `f(m)`: the number of `x ∈ ℕ^k` with `∑ aᵢ xᵢ = m` (zero when `m < 0`). -/
noncomputable def f {k : ℕ} (a : Fin k → ℕ) (m : ℤ) : ℕ :=
  {x : Fin k → ℕ | ((∑ i, a i * x i : ℕ) : ℤ) = m}.ncard

/-- Inclusion-exclusion for the number of solutions of `∑ aᵢ xᵢ = c` with all `xᵢ ≤ d`. -/
theorem main :
    ∀ (k d c : ℕ) (a : Fin k → ℕ), (∀ i, 1 ≤ a i) →
      (({x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c}.ncard : ℕ) : ℤ) =
        ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1) ^ A.card * (f a ((c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)) : ℤ) := by
  sorry

end OMA.S_mo_361395

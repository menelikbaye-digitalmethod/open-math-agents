import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin

/-!
# Metric analogues of bounded variation

Source: https://mathoverflow.net/questions/234251
Credit: @yhay81

The question first proposes to call `f : X → ℝ` of bounded variation if
`sup_𝒫 ∑_{A ∈ 𝒫} (sup_A f - inf_A f) ≤ V` for some finite `V`, the supremum running over all
finite partitions `𝒫` of `X`. A comment objects that this notion is quite different from the
classical one: "the function `y = x` on `[0,1]` has infinite variation". That claim is stated
here: for every `V` there is a finite partition `A₀, …, A_{m-1}` of `[0, 1]` into nonempty,
pairwise disjoint blocks with `∑_i (sup_{A_i} f - inf_{A_i} f) > V` for `f(x) = x`, that is
`∑_i (sup A_i - inf A_i) > V` (each block is a bounded set of reals, so `sSup` and `sInf` are
its supremum and infimum).

Not stated here: the source's later definitions (partitions into blocks of diameter at most
`ε`, Voronoi partitions), the further examples in the comments, and the question about the
literature.
-/

namespace OMA.S_mo_234251

/-- `A₀, …, A_{m-1}` is a partition of `[0, 1]` into nonempty, pairwise disjoint blocks. -/
def IsPartition {m : ℕ} (A : Fin m → Set ℝ) : Prop :=
  (∀ i, (A i).Nonempty) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) ∧
    (⋃ i, A i) = Set.Icc 0 1

/-- The identity of `[0, 1]` has infinite variation in the first proposed sense. -/
theorem main :
    ∀ V : ℝ, ∃ (m : ℕ) (A : Fin m → Set ℝ), IsPartition A ∧
      V < ∑ i, (sSup (A i) - sInf (A i)) := by
  sorry

end OMA.S_mo_234251

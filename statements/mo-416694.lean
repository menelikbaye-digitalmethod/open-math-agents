import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Proper isotopy of proper embeddings of manifolds

Source: https://mathoverflow.net/questions/416694 (2022).
Credit: @yhay81

The question quotes that any two smooth embeddings of a closed `n`-manifold in `ℝ^{2n+1}` are
isotopic (for `n > 1`) and asks about proper isotopy of proper embeddings in a disc. A comment
points out that the quoted statement is not true for `n = 0`: "there are non-isotopic embeddings
`S⁰ → ℝ`".

That remark is stated here. `S⁰` is the two-point space `Fin 2`, and an embedding `S⁰ → ℝ` is
an injective map `Fin 2 → ℝ` (smoothness is automatic). An isotopy from `f` to `g` is a family
`H t : Fin 2 → ℝ`, `t ∈ [0, 1]`, continuous in `t`, with `H 0 = f`, `H 1 = g`, and `H t`
injective for every `t ∈ [0, 1]`. The embeddings `![0, 1]` and `![1, 0]` (the two points
swapped) are not isotopic.

Not stated here: the question about proper embeddings in a disc, and the comment about knotted
embeddings `S¹ → ℝ³`.
-/

namespace OMA.S_mo_416694

/-- The embeddings `![0, 1]` and `![1, 0]` of `S⁰ = Fin 2` in `ℝ` are not isotopic. -/
theorem main :
    ¬ ∃ H : ℝ → Fin 2 → ℝ,
      (∀ i, ContinuousOn (fun t => H t i) (Set.Icc 0 1)) ∧
      H 0 = ![0, 1] ∧ H 1 = ![1, 0] ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (H t) := by
  sorry

end OMA.S_mo_416694

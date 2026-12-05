import Mathlib

/-!
# Symmetric matching in special graphs

Source: https://mathoverflow.net/questions/476779
Credit: @JeremyDevs

Question (MathOverflow 476779, 2024). Let `G` be a bipartite graph with left part `L` and right
part `R`. Consider the bipartite graph `T` with vertex set `R × L` in the left part and `L × R`
in the right part, where `(r_1, l_1)` and `(l_2, r_2)` are adjacent in `T` iff `l_1` and `r_2`
are adjacent in `G` and `l_2` and `r_1` are adjacent in `G`. Then `T` has the automorphism `F`
with `F((r,l)) = (l,r)`, `F((l,r)) = (r,l)`. It seems that if `T` has any perfect matching, then
`T` has a perfect matching invariant under `F`. Any ideas on how to prove this?

`main` states the claim.

Conventions:
* `L, R` are finite types and `G` is given by a relation `adj : L → R → Prop`.
* A perfect matching of `T` is a bijection `σ : R × L ≃ L × R` with `x` adjacent to `σ x` in `T`.
  It is invariant under `F` when `F` maps each matching edge `{x, σ x}` to a matching edge, i.e.
  `σ ((σ x).swap) = x.swap` for all `x`.
-/

namespace OMA.S_mo_476779

/-- If the graph `T` built from a bipartite graph has a perfect matching, then it has a perfect
matching invariant under the swap automorphism. -/
theorem main : ∀ (L R : Type) [Fintype L] [Fintype R] (adj : L → R → Prop),
    (∃ σ : R × L ≃ L × R, ∀ x, adj x.2 (σ x).2 ∧ adj (σ x).1 x.1) →
    ∃ σ : R × L ≃ L × R, (∀ x, adj x.2 (σ x).2 ∧ adj (σ x).1 x.1) ∧
      ∀ x, σ (σ x).swap = x.swap := by
  sorry

end OMA.S_mo_476779

import Mathlib

/-!
# Polishability of the compact-open space of continuous functions

Source: https://mathoverflow.net/questions/310647 (Taras Banakh, 2018-09-15; CC BY-SA).
Credit: @Toolbloxindex

For a Tychonoff space $X$, let $C_k(X)$ be the space of all continuous real-valued
functions on $X$ with the compact-open topology. Is the space $C_k(X)$ Polish if it is Polishable in the sense that it admits a stronger Polish group topology?

Conventions: The domain ranges over Tychonoff spaces in any universe, including the empty
space. Mathlib's `T35Space` means completely regular and $T_0$. The functions form
`ContinuousMap X ℝ`, with pointwise addition and the usual topology on the reals.
The comparison topology is finer than or equal to `ContinuousMap.compactOpen` and is
encoded by the reverse order on `TopologicalSpace`. It must be an
`IsTopologicalAddGroup` topology for the existing pointwise additive group. Both occurrences
of Polish use Mathlib's `PolishSpace`, meaning separable and completely metrizable.

Not stated here: The characterization of Polish $C_k(X)$ via submetrizable hemicompact
$k$-spaces, the necessary conditions of submetrizability and hemicompactness for
Polishability, and the answer's locally convex variant and follow-up question.
-/

namespace OMA.S_mo_310647

open scoped ContinuousMap

universe u

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [T35Space X],
      ((∃ τ : TopologicalSpace C(X, ℝ),
        (τ ≤ ContinuousMap.compactOpen) ∧
          @IsTopologicalAddGroup C(X, ℝ) τ inferInstance ∧
          @PolishSpace C(X, ℝ) τ) →
        PolishSpace C(X, ℝ)) := by
  sorry

end OMA.S_mo_310647

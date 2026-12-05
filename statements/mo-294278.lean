import Mathlib

/-!
# Fundamental weights of parabolic sub-root systems are not far from dominant

Source: https://mathoverflow.net/questions/294278
-- Credit: @max-otc

Let `Φ` be a crystallographic (reduced) root system with simple roots `α_j` (a base `b`).
For `I ⊆ [n]` let `Φ_I` be the parabolic sub-root system with simple roots `α_i`, `i ∈ I`.
The question's claim concerns `u ∈ Span_ℝ {α_i : i ∈ I}` that is zero or a minuscule weight of
`Φ_I` and asserts `⟨u, α_j^∨⟩ > -2` for all `j ∈ [n]`. That claim is true, and the answer
confirms it. The comments replace "zero or minuscule" by "fundamental weight of `Φ_I`" and
report that this variant is false (counterexamples in `F_4`, `E_7`, `E_8`).

The statement below is that refuted variant: `u` lies in the span of `α_i` (`i ∈ I`), and is a
fundamental weight of `Φ_I`, i.e. `⟨u, α_i^∨⟩ = δ_{i,j₀}` for all `i ∈ I`, for some `j₀ ∈ I`.
The claim is then `⟨u, α_j^∨⟩ > -2` for every simple root `α_j` of `Φ`.

Conventions: `RootPairing` over `ℝ` with finite index type, crystallographic and reduced;
`b` is a base, so `b.support` indexes the simple roots; coroots are `P.coroot' j`, with the
pairing `⟨u, α_j^∨⟩ = P.coroot' j u`.
-/

namespace OMA.S_mo_294278

theorem main :
    ∀ (ι : Type) [Finite ι] [DecidableEq ι] (M N : Type)
      [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
      (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]
      (b : P.Base) (I : Finset ι) (j₀ : ι) (u : M),
      I ⊆ b.support → j₀ ∈ I →
      u ∈ Submodule.span ℝ ((fun i => P.root i) '' (I : Set ι)) →
      (∀ i ∈ I, P.coroot' i u = if i = j₀ then (1 : ℝ) else 0) →
      ∀ j ∈ b.support, (-2 : ℝ) < P.coroot' j u := by
  sorry

end OMA.S_mo_294278

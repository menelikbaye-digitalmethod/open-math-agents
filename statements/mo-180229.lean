import Mathlib

/-!
# Operators on bounded families and almost disjoint families of subsets

Source: https://mathoverflow.net/questions/180229
Credit: @Aryan-Poonacha
(Q₁) Is this result true? The requested operator implication fails even for the
weaker uncountable-subset conclusion, hence also for a subset of full cardinality.
The scalar field may be real or complex. Vanishing at infinity means tending to zero
along the cofinite filter. The copy of the smaller space consists of families zero
off the given subset. The separate almost-disjoint-family question Q₂ is omitted.
There was no accepted answer on 2026-11-29 UTC. The answer to Q₁ and the proof
here are this submission’s own.
-/

namespace OMA.S_mo_180229

abbrev B (Γ 𝕜 : Type*) [RCLike 𝕜] := lp (fun _ : Γ => 𝕜) ⊤

theorem main : ∀ (𝕜 : Type*) [RCLike 𝕜],
    ∃ (Γ : Type) (_ : Uncountable Γ) (T : B Γ 𝕜 →L[𝕜] B Γ 𝕜),
      (∀ x, Filter.Tendsto (fun i => (x : B Γ 𝕜) i) Filter.cofinite (nhds 0) → T x = 0) ∧
      ¬ ∃ M : Set Γ, ¬ M.Countable ∧
        ∀ x : B Γ 𝕜, (∀ i ∉ M, x i = 0) → T x = 0 := by
  sorry

end OMA.S_mo_180229

import Mathlib

/-!
# A criterion for norming sets

Source: https://mathoverflow.net/questions/279163
Credit: @Aryan-Poonacha
Does it follow that $E$ is norming?
No. I read the question, both unaccepted answers and the displayed comments
on 2026-11-29 UTC. Mikhail Ostrovskii (2017-08-22) constructed a counterexample
using a sum of copies of ℓ¹ and explained the tail estimate further on
2017-08-24. Only the Lean formalization of his counterexample is this
submission's own. There is no further ask in the question. The original
unit ball is complete for the stated norm precisely when every Cauchy
sequence in it converges in that norm to a member of it.
-/

namespace OMA.S_mo_279163

noncomputable def gauge {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (E : Submodule 𝕜 (F →L[𝕜] 𝕜)) (x : F) : ℝ :=
  sSup {t : ℝ | ∃ e : F →L[𝕜] 𝕜, e ∈ E ∧ e ≠ 0 ∧ t = ‖e x‖ / ‖e‖}

theorem main :
    ¬ (∀ (𝕜 F : Type) [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
          [CompleteSpace F] (E : Submodule 𝕜 (F →L[𝕜] 𝕜)),
        (∀ x : F, (∀ e : F →L[𝕜] 𝕜, e ∈ E → e x = 0) → x = 0) →
        (∀ u : ℕ → F, (∀ n, ‖u n‖ ≤ 1) →
          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ,
            N ≤ i → N ≤ j → gauge E (u i - u j) < ε) →
          ∃ x : F, ‖x‖ ≤ 1 ∧
            ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i : ℕ,
              N ≤ i → gauge E (u i - x) < ε) →
        ∃ r : ℝ, 0 < r ∧ ∀ x : F, r * ‖x‖ ≤ gauge E x) := by
  sorry

end OMA.S_mo_279163

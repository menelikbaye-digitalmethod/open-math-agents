import Mathlib

/-!
# MathOverflow 347538: Completeness of discrete shifts in $\mathbb{R}^n$

Source: https://mathoverflow.net/questions/347538
Credit: @YevhenDiachenko0

For `L^2(R)` it is known that there is a sequence `(x_n)` such that the translates
`f(. - x_n)` of a Gaussian `f` span a dense subspace. The question asks whether this generalizes to
`L^2(R^d)`, `d > 1`, with `(x_n)` a sequence in `R^d`, and whether `f` can again be a Gaussian.
`main` answers both at once: for every `d` there is a sequence `x : ℕ → R^d` such that the linear
span of the translates `y ↦ exp(-‖y - x n‖^2)` of the Gaussian `exp(-‖y‖^2)` is dense in `L^2(R^d)`.

Conventions: `R^d` is `EuclideanSpace ℝ (Fin d)` with Lebesgue measure; `L^2` is the complex
Hilbert space `Lp ℂ 2 volume`; `hG` records that each translate is square integrable, so that it
defines an element of `L^2`; dense span means that the topological closure of the complex linear
span is the whole space. Every `d` is allowed (the cases `d = 0, 1` are included).
-/

namespace OMA.S_mo_347538

theorem main : ∀ d : ℕ, ∃ x : ℕ → EuclideanSpace ℝ (Fin d),
    ∃ hG : ∀ n : ℕ, MeasureTheory.MemLp
        (fun y : EuclideanSpace ℝ (Fin d) => ((Real.exp (-‖y - x n‖ ^ 2) : ℝ) : ℂ)) 2
        MeasureTheory.volume,
      (Submodule.span ℂ (Set.range fun n : ℕ => (hG n).toLp _)).topologicalClosure = ⊤ := by
  sorry

end OMA.S_mo_347538

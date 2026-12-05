import Mathlib

/-!
# The tangency criterion for a function of two real variables

Source: https://arxiv.org/abs/2611.23279, Lemma 4.5 (Theophile Caby, "Existence of SRB measures
for some Rössler systems")

Let `S = [s₋, s₊]`, `J = [c_L, c_R]` and let `g : S × J → ℝ` be continuous, twice differentiable
in `s` and differentiable in `c`, such that
* (T1) `∂²g/∂s² < 0` on `S × J`;
* (T2) `∂g/∂s (s₋, c) > 0 > ∂g/∂s (s₊, c)` for all `c ∈ J`;
* (T3) `g (s, c_L) < 0` for all `s ∈ S`, and `g (s₀, c_R) > 0` for some `s₀ ∈ S`;
* (T4) `∂g/∂c > 0` on `S × J`.
Then for each `c ∈ J`, `∂g/∂s (·, c)` has a unique zero `s_*(c)`, it lies in `(s₋, s₊)` and is a
maximiser of `g (·, c)` on `S`; the function `G (c) = max_S g (·, c)` is continuous and strictly
increasing on `J`, with a unique zero `c_*`, which lies in `(c_L, c_R)`; at `(s_*(c_*), c_*)` one has
`g = ∂g/∂s = 0`, `∂²g/∂s² < 0` and `∂g/∂c > 0`; and this is the only point of `S × J` where
`g = ∂g/∂s = 0`.

Modelling notes.
* The partial derivatives are given as functions `gs`, `gss`, `gc : ℝ → ℝ → ℝ`; the hypotheses
  say that they are the one-sided (within the closed interval) derivatives at every point of the
  closed rectangle, which is the paper's assumption on a closed domain. `g` is only used on
  `S × J`.
* `G c` is the supremum of `g (·, c)` over `S`; the conclusion shows it is attained.
* The final sentence of the lemma (if `g` is `C²`, then `s_*` and `G` are `C¹` with
  `G' (c) = ∂g/∂c (s_*(c), c)`) is not part of this statement; the paper's own Lean
  formalisation also omits it.
-/

namespace OMA.S_arxiv_2611_23279

open Set

/-- `G c = sup_{s ∈ [s₋, s₊]} g (s, c)`. -/
noncomputable def G (g : ℝ → ℝ → ℝ) (sm sp : ℝ) (c : ℝ) : ℝ :=
  sSup ((fun s => g s c) '' Icc sm sp)

/-- Lemma 4.5 of the paper, without its final regularity sentence. -/
theorem main : ∀ (sm sp cL cR : ℝ), sm < sp → cL < cR → ∀ (g gs gss gc : ℝ → ℝ → ℝ),
    ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc sm sp ×ˢ Icc cL cR) →
    (∀ s ∈ Icc sm sp, ∀ c ∈ Icc cL cR,
      HasDerivWithinAt (fun t => g t c) (gs s c) (Icc sm sp) s) →
    (∀ s ∈ Icc sm sp, ∀ c ∈ Icc cL cR,
      HasDerivWithinAt (fun t => gs t c) (gss s c) (Icc sm sp) s) →
    (∀ s ∈ Icc sm sp, ∀ c ∈ Icc cL cR,
      HasDerivWithinAt (fun u => g s u) (gc s c) (Icc cL cR) c) →
    -- (T1)
    (∀ s ∈ Icc sm sp, ∀ c ∈ Icc cL cR, gss s c < 0) →
    -- (T2)
    (∀ c ∈ Icc cL cR, 0 < gs sm c ∧ gs sp c < 0) →
    -- (T3)
    ((∀ s ∈ Icc sm sp, g s cL < 0) ∧ ∃ s₀ ∈ Icc sm sp, 0 < g s₀ cR) →
    -- (T4)
    (∀ s ∈ Icc sm sp, ∀ c ∈ Icc cL cR, 0 < gc s c) →
    (∀ c ∈ Icc cL cR, ∃ s ∈ Ioo sm sp, gs s c = 0 ∧ IsMaxOn (fun t => g t c) (Icc sm sp) s ∧
      ∀ t ∈ Icc sm sp, gs t c = 0 → t = s) ∧
    ContinuousOn (G g sm sp) (Icc cL cR) ∧
    StrictMonoOn (G g sm sp) (Icc cL cR) ∧
    (∃ c ∈ Ioo cL cR, G g sm sp c = 0 ∧ ∀ c' ∈ Icc cL cR, G g sm sp c' = 0 → c' = c) ∧
    ∃ s ∈ Ioo sm sp, ∃ c ∈ Ioo cL cR, G g sm sp c = 0 ∧ g s c = 0 ∧ gs s c = 0 ∧
      gss s c < 0 ∧ 0 < gc s c ∧
      ∀ s' ∈ Icc sm sp, ∀ c' ∈ Icc cL cR, g s' c' = 0 → gs s' c' = 0 → s' = s ∧ c' = c := by
  sorry

end OMA.S_arxiv_2611_23279

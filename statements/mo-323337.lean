import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Example in $L^p_s$-Sobolev spaces

Source: https://mathoverflow.net/questions/323337
Credit: @dzako

For $s \in \mathbb{R}$ and $1 \le p \le \infty$, the Bessel-potential $L^p$-Sobolev space on
$\mathbb{R}^d$ is
$$L^p_s(\mathbb{R}^d) = \{f \in \mathcal{S}'(\mathbb{R}^d) :
  \mathcal{F}^{-1}[\langle \cdot \rangle^s \mathcal{F}(f)] \in L^p(\mathbb{R}^d)\},$$
where $\langle \xi \rangle = (1 + |\xi|^2)^{1/2}$, and $H^s(\mathbb{R}^d) = L^2_s(\mathbb{R}^d)$.
In Mathlib, this space is formalized directly by `TemperedDistribution.MemSobolev s p`.

Question (I) asks whether there exist $s_1 > 0$, $2 < p < \infty$, and $f \in L^p_{s_1}(\mathbb{R}^d)$
such that $f \notin H^s(\mathbb{R}^d)$ for $0 < s < 1/2$.
Question (II) asks whether one can additionally require $f \in L^p_{s_1}(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$
(which implies Question (I)).

We formalize Question (II) (and simultaneously Question (I)) for every dimension $d \ge 1$ and
uniformly for all $0 < s < 1/2$.
-/

namespace OMA.S_mo_323337

open MeasureTheory TemperedDistribution ENNReal
open scoped SchwartzMap

/-- For every dimension `d ≥ 1`, there exist `s₁ > 0`, `2 < p < ∞`, and a tempered distribution
`f ∈ L^p_{s₁}(ℝ^d) ∩ L²(ℝ^d)` such that `f ∉ H^s(ℝ^d)` for every `0 < s < 1/2`. -/
theorem main :
    ∀ (d : ℕ), 1 ≤ d →
      ∃ (s₁ : ℝ) (p : ℝ≥0∞) (_ : Fact (1 ≤ p))
        (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
        0 < s₁ ∧ 2 < p ∧ p < ⊤ ∧
        TemperedDistribution.MemSobolev s₁ p f ∧
        TemperedDistribution.MemSobolev 0 2 f ∧
        ∀ s : ℝ, 0 < s → s < 1 / 2 → ¬ TemperedDistribution.MemSobolev s 2 f := by
  sorry

end OMA.S_mo_323337

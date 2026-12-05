import Mathlib

/-!
# Oracle inequalities for complexity-penalized empirical risk minimization

Peter L. Bartlett, Andrea Montanari and Alexander Rakhlin,
*Deep learning: a statistical viewpoint*, Theorem 2.3.
https://arxiv.org/abs/2103.09177

The standing assumptions encode the empirical minimizers in each class and
the class selected by minimizing penalized empirical risk. The two conclusions
are the oracle bounds (8) and (10) under the respective uniform deviation
assumptions (7) and (9). The risk is bounded below so that its infimum is a real number.
-/

namespace OMA.S_arxiv_2103_09177

open Set

theorem main : ∀ (F ι : Type) [LinearOrder ι] (classes : ι → Set F)
    (risk empirical : F → ℝ) (penalty : ι → ℝ) (erm : ι → F) (chosen : ι),
    BddBelow (range risk) →
    (∀ r, erm r ∈ classes r) →
    (∀ r f, f ∈ classes r → empirical (erm r) ≤ empirical f) →
    (∀ r, empirical (erm chosen) + penalty chosen ≤ empirical (erm r) + penalty r) →
    let best := sInf (range risk)
    ((∀ r f, f ∈ classes r → |risk f - empirical f| ≤ penalty r) →
      risk (erm chosen) - best ≤
        sInf (range fun r => sInf (risk '' classes r) - best + 2 * penalty r)) ∧
    (Monotone classes → Monotone penalty → ∀ opt : ι → F,
      (∀ r, opt r ∈ classes r) →
      (∀ r f, f ∈ classes r → risk (opt r) ≤ risk f) →
      (∀ r f, f ∈ classes r →
        risk f - risk (opt r) - 2 * (empirical f - empirical (opt r)) ≤ 2 * penalty r / 7 ∧
        empirical f - empirical (opt r) - 2 * (risk f - risk (opt r)) ≤ 2 * penalty r / 7) →
      risk (erm chosen) - best ≤
        sInf (range fun r => sInf (risk '' classes r) - best + 3 * penalty r)) := by
  sorry

end OMA.S_arxiv_2103_09177

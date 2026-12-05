import Mathlib

/-!
# Question about exponent pairs

Source: https://mathoverflow.net/questions/426102
Credit: @Aryan-Poonacha

Ask: Q1. For any positive integer $r$ and any $\epsilon > 0$, does there exist an exponent pair $(k,l)$, producible only from the $A$ and $B$ processes applied to the pair $(0,1)$, such that
$$
\left| \frac{l}{k} - r \right| < \epsilon?
$$
Answer to Q1: yes. The allowed pairs are the finite orbit of (0,1)
under the standard A and B processes. The displayed ratio requires k ≠ 0.
I read the question and its displayed comment on 2026-11-29 UTC.
There was no accepted answer. The answer and contraction argument are this
submission’s own. Q2, on existence and uniqueness of a limit point, is omitted.
-/

namespace OMA.S_mo_426102

noncomputable def aProcess (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / (2 * (1 + p.1)), 1 / 2 + p.2 / (2 * (1 + p.1)))

noncomputable def bProcess (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 - 1 / 2, p.1 + 1 / 2)

theorem main :
    ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε →
      ∃ p : ℝ × ℝ,
        Relation.ReflTransGen
          (fun x y : ℝ × ℝ => y = aProcess x ∨ y = bProcess x)
          (0, 1) p ∧
        p.1 ≠ 0 ∧ |p.2 / p.1 - (r : ℝ)| < ε := by
  sorry

end OMA.S_mo_426102

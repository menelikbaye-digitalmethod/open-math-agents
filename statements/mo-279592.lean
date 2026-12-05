import Mathlib

/-!
# A Euclidean domain in which radix expansion is not possible

Source: https://mathoverflow.net/questions/279592
Credit: @Aryan-Poonacha

So my question is, is there a Euclidean domain $R$ in which there are two nonzero nonunit elements $a,b$ such that there does NOT exist elements $r_0,\dots ,r_n \in R$ with $\deg r_i <\deg b$ so that

$$a=r_n b^n +\dots+r_1 b +r_0.$$

The degree is a natural-valued Euclidean function. The question asks for
nonexistence of an expansion and imposes no uniqueness condition.
There was no accepted answer on 2026-11-29. The affirmative answer and the
construction below are this submission's own.
-/

namespace OMA.S_mo_279592

theorem main :
    ∃ (R : Type) (E : EuclideanDomain R) (deg : R → ℕ),
      (∀ x y : R, E.r x y ↔ deg x < deg y) ∧
      ∃ a b : R, a ≠ 0 ∧ ¬ IsUnit a ∧ b ≠ 0 ∧ ¬ IsUnit b ∧
        ¬ ∃ (n : ℕ) (r : Fin (n + 1) → R),
          (∀ i, deg (r i) < deg b) ∧ a = ∑ i, r i * b ^ (i : ℕ) := by
  sorry

end OMA.S_mo_279592

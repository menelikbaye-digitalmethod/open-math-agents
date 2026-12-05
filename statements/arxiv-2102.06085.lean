import Mathlib

/-!
# A Hölder function with zero derivative off an `H^θ`-null closed set is constant (Lemma 2.1)

Source: arXiv:2102.06085, Luigi De Rosa and Silja Haffter, "Dimension of the singular set of
wild Hölder solutions of the incompressible Euler equations", Lemma 2.1 (Section 2.1).

This file formalizes a PROVEN result of the paper (Lemma 2.1, proved in the paper), not the
catalogue's open conjecture. The catalogue sentence is: "This lower bound on the Hausdorff
dimension of the singular set in time is intrinsically linked to the Hölder regularity of the
kinetic energy and we conjecture it to be sharp."

Context (verbatim). "The following lemma asserts that a θ−Hölder continuous function, defined on
a 1-dimensional domain, cannot increase only on a null set of the θ-dimensional Hausdorff
measure. Since we could not find a reference for it, we give a detailed proof."

Lemma 2.1 (verbatim). "Let e ∈ C θ ([0, T ]) for some θ ∈ (0, 1) and let B ⊂ [0, T ] be a closed
set with Hθ (B) = 0. If (d/dt) e = 0 on B c , then e(t) = e(0) for all t ∈ [0, T ]."

Translation choices:
* `θ : ℝ≥0` with `0 < θ < 1`; `e ∈ C θ ([0, T ])` is `e : ℝ → ℝ` that is `θ`-Hölder on
  `[0, T]` with some constant: `∃ C, HolderOnWith C θ e (Set.Icc 0 T)` (values of `e` outside
  `[0, T]` play no role).
* `Hθ` is the `θ`-dimensional Hausdorff measure `μH[θ]` on `ℝ`.
* `B c` is the complement of `B` in the domain `[0, T]`; "(d/dt) e = 0 on B c" is
  `HasDerivWithinAt e 0 (Set.Icc 0 T) t` for every `t ∈ [0, T] \ B` (the two-sided derivative at
  interior points, one-sided at the endpoints).
* No assumption on `T` is needed (for `T < 0` the statement is vacuous).
-/

namespace OMA.S_arxiv_2102_06085

open MeasureTheory

/-- Lemma 2.1 of arXiv:2102.06085. -/
theorem main : ∀ (T : ℝ) (θ : NNReal) (e : ℝ → ℝ) (B : Set ℝ),
    0 < θ → θ < 1 → (∃ C : NNReal, HolderOnWith C θ e (Set.Icc 0 T)) →
    IsClosed B → B ⊆ Set.Icc 0 T → μH[(θ : ℝ)] B = 0 →
    (∀ t ∈ Set.Icc 0 T \ B, HasDerivWithinAt e 0 (Set.Icc 0 T) t) →
    ∀ t ∈ Set.Icc 0 T, e t = e 0 := by
  sorry

end OMA.S_arxiv_2102_06085

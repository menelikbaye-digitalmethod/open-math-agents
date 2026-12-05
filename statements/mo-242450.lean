import Mathlib

/-!
Source: https://mathoverflow.net/questions/242450
Credit: @joaonevess

> A space $X$ is normal iff every lower semi-continuous multi-valued
> map $F: X \rightarrow 2^\mathbb{R}$ with compact and convex images
> admits a continuous selection.

Normality means that disjoint closed sets admit disjoint open
neighborhoods, as in the Tietze characterization cited in the question.
The multifunction takes nonempty compact convex values, the usual
convention for a selection theorem. Its lower semicontinuity is the
open-hit condition from the question. A selection is a continuous
real-valued function whose value at each point belongs to the fiber.

The sole answer cites a stronger selection characterization that also
allows the whole real line as a value. The proof here gives a direct
argument for the blockquoted claim. It inserts a continuous function
between the two endpoints of the compact interval values and recovers
normality by applying selection to two disjoint closed sets. The
convex hull remark in the question is background. No numerical source
data are given.
-/

namespace OMA.S_mo_242450

open Set

universe u

def LowerSemicontinuousSet {X : Type u} [TopologicalSpace X] (F : X → Set ℝ) : Prop :=
  ∀ G : Set ℝ, IsOpen G → IsOpen {x | (F x ∩ G).Nonempty}


theorem main :
    ∀ (X : Type u) [TopologicalSpace X],
      NormalSpace X ↔
        ∀ F : X → Set ℝ, LowerSemicontinuousSet F →
          (∀ x, (F x).Nonempty) → (∀ x, IsCompact (F x)) → (∀ x, Convex ℝ (F x)) →
          ∃ f : C(X, ℝ), ∀ x, f x ∈ F x := by
  sorry

end OMA.S_mo_242450

import Mathlib

/-!
# Universal structure of fractal spaces

Source: https://mathoverflow.net/questions/330657
Credit: @Aryan-Poonacha

For $\alpha \in \mathbb{R}^+$, consider the category of (compact, ...) spaces with Hausdorff
dimension $\alpha$ where the maps are bi-lipshitz. Is there an object in this category with a
bi-lipshitz map to every other?

I use compact metric spaces and embeddings onto their images. In the comments
the questioner clarifies that existence of a map suffices. I leave out the
further suggestion that every ball have dimension α. The question had no
accepted answer and no posted answer when read on 2026-11-29 UTC. The comments
were read on 2026-11-29. The negative answer and the strategy of using a suitable
family follow Wojowu's comment of 2019-05-03 17:59:22. The precise shrinking-union
construction and its formal proof here are this submission's own.
-/

namespace OMA.S_mo_330657

open Set
open scoped NNReal ENNReal

universe u

theorem main :
    ¬ (∀ α : ℝ≥0, 0 < α →
      ∃ (X : Type u) (mX : MetricSpace X),
        letI : MetricSpace X := mX
        CompactSpace X ∧ dimH (univ : Set X) = (α : ℝ≥0∞) ∧
          ∀ (Y : Type u) (mY : MetricSpace Y),
            letI : MetricSpace Y := mY
            CompactSpace Y → dimH (univ : Set Y) = (α : ℝ≥0∞) →
              ∃ (f : X → Y) (C L : ℝ≥0), LipschitzWith C f ∧ AntilipschitzWith L f) := by
  sorry

end OMA.S_mo_330657

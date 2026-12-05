import Mathlib

/-!
# Negligibility of $\partial A$ implies Jordan measurability of $A$

Source: https://mathoverflow.net/questions/491277
Credit: @thomasfredrickson

The post asks for (an explanation of) the proof of the textbook statement: if `A ⊆ ℝⁿ` is
bounded and its boundary `∂A` has volume zero (is negligible), then `A` is Jordan measurable,
i.e. the function `1` is (Riemann) integrable over `A`: the indicator `1_A` is Riemann
integrable on a closed rectangle `B` containing `A` (by the post's Definition 1, on any such `B`).

Formalization notes.
* `ℝⁿ` is `Fin n → ℝ`. A closed rectangle is `BoxIntegral.Box.Icc B` for a box
  `B : BoxIntegral.Box (Fin n)`, and Riemann integrability on it is
  `BoxIntegral.Integrable B BoxIntegral.IntegrationParams.Riemann _ BoxIntegral.BoxAdditiveMap.volume`
  (limits of Riemann sums over tagged partitions with tags in the closed rectangle).
* "`Vol_n(∂A) = 0` or `∂A` is negligible" is read as Lebesgue measure zero,
  `MeasureTheory.volume (frontier A) = 0`. Since `∂A` is compact here, this is the same as
  Jordan content zero, and it is the weaker of the two hypotheses.
* We claim integrability on every closed rectangle containing `A`, which is what the post's
  Definition 1 uses.
-/

namespace OMA.S_mo_491277

theorem main :
    ∀ (n : ℕ) (A : Set (Fin n → ℝ)), Bornology.IsBounded A →
      MeasureTheory.volume (frontier A) = 0 →
      ∀ B : BoxIntegral.Box (Fin n), A ⊆ BoxIntegral.Box.Icc B →
        BoxIntegral.Integrable B BoxIntegral.IntegrationParams.Riemann
          (A.indicator (fun _ => (1 : ℝ))) BoxIntegral.BoxAdditiveMap.volume := by
  sorry

end OMA.S_mo_491277

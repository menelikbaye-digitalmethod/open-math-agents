import Mathlib.Analysis.BoxIntegral.Basic
import Mathlib.Analysis.BoxIntegral.Partition.Measure

/-!
# Is the implication (f is Riemann integrable over D_1 and D_2) => (f is Riemann integrable over D = D_1 ∪ D_2) true?

Source: https://mathoverflow.net/questions/208488
Credit: @xor2k

The post first recalls the known result for Jordan measurable sets:
'Let D_1, D_2 be a bounded subset of R^n and ∂D_1, ∂D_2 are both of Lebesgue measure zero
(that is to say: D_1, D_2 are Jordan measurable). Also, let f : D_1 ∪ D_2 = D → R be a bounded
function. Then (f is Riemann integrable over D_1 and over D_2) <=> (f is Riemann integrable
over D = D_1 ∪ D_2).'

The question posed (quoted):
'If we remove the condition: '∂D_1, ∂D_2 are both of Lebesgue measure zero' from the above
statement, by my intuition, (f is Riemann integrable over D_1 and over D_2) => (f is Riemann
integrable over D = D_1 ∪ D_2) is also not correct ! But until now I have as yet neither found
a counterexample to illustrate my intuition nor given a proof to support it correct !'

So the yes/no question is whether, for arbitrary bounded `D1, D2 ⊆ ℝ^n` and bounded `f`,
integrability over `D1` and over `D2` implies integrability over `D1 ∪ D2`. The statement
`main` is this implication (the positive claim; the asker guessed that it fails).

Reading choices.
* Integrability over a set. The post's own counterexample for the other direction shows the
  notion used: `f` is Riemann integrable over `E` when the extension of `f` by zero outside `E`
  (written `f · χ_E` in the post) is Riemann integrable over a box containing the set
  (there `[0,1]^2`). Here this extension is `E.indicator f`, and Riemann integrability over a
  box is Mathlib's box integral with the parameters `IntegrationParams.Riemann` (tagged
  partitions of the box into sub-boxes, tags in the closed sub-boxes, a constant bound on the
  size of the sub-boxes) and the volume `BoxAdditiveMap.volume`. This is the classical
  n-dimensional Riemann integral.
* The box. One box `I` whose closed box `Box.Icc I` contains `D1` and `D2` (hence `D`) is used
  for all three integrability statements, for every such box. Boundedness of `D1, D2` is
  exactly the existence of such a box; Mathlib boxes have nonempty interior, which is no
  restriction. (The classical notion does not depend on the box chosen.)
* `ℝ^n` is `Fin n → ℝ`, for every `n : ℕ` (the case `n = 0` is included and trivial).
* `f : D → ℝ` of the post is a total function `(Fin n → ℝ) → ℝ`; only its values on
  `D1 ∪ D2` enter, since everything is stated through indicators of subsets of `D`.
  Bounded means `|f x| ≤ C` on `D1 ∪ D2` for some real `C`.
* No measurability (Jordan or Lebesgue) of `D1`, `D2` is assumed, as the question demands.

The dump of the page used here (ending April 2024) contains no answer to this question;
later answers were not available.
-/

namespace OMA.S_mo_208488

open BoxIntegral

/-- If `f` is bounded on `D1 ∪ D2` and Riemann integrable over `D1` and over `D2` (the
extensions by zero are Riemann integrable on a box containing both sets), then `f` is Riemann
integrable over `D1 ∪ D2`. -/
theorem main :
    ∀ (n : ℕ) (I : Box (Fin n)) (D1 D2 : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ),
      D1 ⊆ Box.Icc I → D2 ⊆ Box.Icc I →
      (∃ C : ℝ, ∀ x ∈ D1 ∪ D2, |f x| ≤ C) →
      Integrable I IntegrationParams.Riemann (D1.indicator f) BoxAdditiveMap.volume →
      Integrable I IntegrationParams.Riemann (D2.indicator f) BoxAdditiveMap.volume →
      Integrable I IntegrationParams.Riemann ((D1 ∪ D2).indicator f) BoxAdditiveMap.volume := by
  sorry

end OMA.S_mo_208488

import Mathlib

/-!
Source: https://mathoverflow.net/questions/351859
Credit: @joaonevess

The question concerns the assertion that if there is a semi-flow $\varphi^{t}$,
$t \geq 0$, on a locally compact metric space $\mathcal{S}$ such that every point
$x \in \mathcal{S}$ has a unique backward orbit then the semi-flow $\varphi^{t}$
can be extended to a flow on $\mathcal{S}$. It asks for the justification of
continuity of $\varphi^{-t}(x) = (\varphi^{t})^{-1}(x)$ for $t > 0$.

Mathlib's Flow gives the jointly continuous additive action in both cases,
with nonnegative real time for the semiflow and real time for the extension.
A backward orbit is represented by its entire orbit through x, obtained by
appending the existing forward orbit, as in Definition 2.4 and Remark 2.1 of
the cited Shen–Yi memoir, https://doi.org/10.1090/memo/0647.
Extension means pointwise agreement at every nonnegative time.

The thread answer treats a general continuous bijection and leaves the
semiflow question open. The proof here uses a compact neighborhood of each
finite backward orbit segment. Images of the frontier exclude nearby starting
points, so their backward paths stay in the compact neighborhood. Compactness
and injectivity of the forward maps then give joint continuity.
-/

namespace OMA.S_mo_351859

open scoped NNReal

def OrbitThrough {X : Type*} [TopologicalSpace X] (φ : Flow ℝ≥0 X) (x : X)
    (b : ℝ → X) : Prop :=
  Continuous b ∧ b 0 = x ∧ ∀ (r : ℝ) (s : ℝ≥0), b (r + s) = φ s (b r)

theorem main :
    ∀ (X : Type*) [MetricSpace X] [LocallyCompactSpace X] (φ : Flow ℝ≥0 X),
      (∀ x : X, ∃! b, OrbitThrough φ x b) →
      ∃ ψ : Flow ℝ X, ∀ (s : ℝ≥0) (x : X), ψ (s : ℝ) x = φ s x := by
  sorry

end OMA.S_mo_351859

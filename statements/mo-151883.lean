import Mathlib

/-!
# A Gaussian measure on a separable Banach space sits in a Hilbert space with the same Cameron-Martin space

Source: https://mathoverflow.net/questions/151883

Question (MathOverflow 151883, titled `Gaussian measure on Banach spaces`, 2013). Given any
separable Banach space `B` and a centered Gaussian measure `Q` on it with Cameron-Martin space `H`,
does there exist a Hilbert space `G` and a Gaussian measure `W` on it such that the following hold:
1) `B` is a dense subspace of `G` and the restriction of `W` to `B` is `Q` (that makes `W`
   supported on `B`);
2) `(B, Q)` and `(G, W)` have the same Cameron-Martin space `H`?

`main` is the affirmative form of this yes/no question, exactly as asked: for every separable real
Banach space `B` and every centered Gaussian measure `Q` on `B` there are a (real) Hilbert space
`G`, a Gaussian measure `W` on `G`, and an embedding `ι : B → G` such that (1) `ι` identifies `B`
with a dense subspace of `G` and the restriction of `W` to `B` is `Q`, and (2) the Cameron-Martin
space of `(G, W)` is the Cameron-Martin space of `(B, Q)`, with the same Hilbert norm. The question
has no other precise claim (the remark in parentheses is a consequence of (1)), so nothing else is
formalized.

Conventions and reading choices.
* Real scalars. Banach spaces and Hilbert spaces are real (Gaussian measures are real objects).
  `B` and `G` are in the universe `Type`; every separable Banach space is isometrically
  isomorphic to one in `Type` (it has at most continuum cardinality), so nothing is lost.
* Gaussian measure: Mathlib's `ProbabilityTheory.IsGaussian`, a Borel probability measure such that
  every continuous linear functional has a real Gaussian law (a Dirac mass is allowed, as in the
  standard definition of a Gaussian measure on a Banach space). Measurable structures are the Borel
  ones. Centered: every continuous linear functional has mean zero (these means exist by Fernique's
  theorem, so no junk value of the Bochner integral is involved).
* Cameron-Martin space of a centered Gaussian measure `μ` on a normed space `E`: the standard
  description `H(μ) = {h : sup {f h : f ∈ E*, ‖f‖_{L²(μ)} ≤ 1} < ∞}` with Hilbert norm
  `|h|_H = sup {f h : f ∈ E*, ‖f‖_{L²(μ)} ≤ 1}`. Here `cmNorm μ h ∈ [0, ∞]` is this supremum
  (`‖f‖_{L²(μ)}` is `eLpNorm f 2 μ`, with no junk values; the set of `f` is symmetric, so it is the
  supremum of `|f h|`), and `cmSpace μ` is the set where it is finite. Mathlib has no
  Cameron-Martin space, hence the definition in this file. For the standard Gaussian on `ℝ` this
  gives `H = ℝ` with the norm `|h|`, and for a Dirac mass it gives `H = {0}`.
* `B` is a dense subspace of `G`: a continuous linear injection `ι : B →L[ℝ] G` with dense range.
  Continuity is the only possible reading: `B` is complete, so a dense subspace of `G` carrying the
  subspace topology would be `G` itself, and the restriction of `W` to `B` makes sense only for a
  measurable (hence, between separable Banach spaces, continuous) inclusion, as in the theory of
  abstract Wiener spaces.
* The restriction of `W` to `B` is `Q`: `W.comap ι = Q`. For an injective `ι` whose images of
  Borel sets are `W`-null-measurable, `Measure.comap` is the measure `A ↦ W (ι '' A)` on `B`, and
  otherwise it is `0`; so this says that `ι` is such a map and `W (ι '' A) = Q A` for all Borel
  sets `A` (in particular `W` is carried by the subspace, `W (ι '' univ) = 1`).
* The same Cameron-Martin space `H`: `ι` maps `cmSpace Q` onto `cmSpace W` and preserves the
  Cameron-Martin norm, so `H ⊆ B ⊆ G` is the same Hilbert space for both pairs.
-/

namespace OMA.S_mo_151883

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The Cameron-Martin norm of `h` for the measure `μ` on the normed space `E`:
`sup {f h : f ∈ E*, ‖f‖_{L²(μ)} ≤ 1}`, an element of `[0, ∞]`. -/
noncomputable def cmNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (h : E) : ℝ≥0∞ :=
  ⨆ (f : StrongDual ℝ E) (_ : eLpNorm (fun x => f x) 2 μ ≤ 1), ENNReal.ofReal (f h)

/-- The Cameron-Martin space of `μ`: the points `h` whose Cameron-Martin norm is finite. -/
noncomputable def cmSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) : Set E :=
  {h | cmNorm μ h < ⊤}

/-- For every separable real Banach space `B` and centered Gaussian measure `Q` on `B` there are a
Hilbert space `G`, a continuous linear injection `ι : B → G` with dense range, and a Gaussian
measure `W` on `G` whose restriction to `B` is `Q` and such that `ι` maps the Cameron-Martin space
of `(B, Q)` onto that of `(G, W)`, preserving the Cameron-Martin norm. -/
theorem main :
    ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      [TopologicalSpace.SeparableSpace B] [MeasurableSpace B] [BorelSpace B]
      (Q : Measure B) [IsGaussian Q],
      (∀ f : StrongDual ℝ B, ∫ x, f x ∂Q = 0) →
      ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℝ G) (_ : CompleteSpace G)
        (_ : MeasurableSpace G) (_ : BorelSpace G) (ι : B →L[ℝ] G) (W : Measure G),
        IsGaussian W ∧ Function.Injective ι ∧ DenseRange ι ∧ W.comap ι = Q ∧
        cmSpace W = ι '' cmSpace Q ∧ ∀ h ∈ cmSpace Q, cmNorm W (ι h) = cmNorm Q h := by
  sorry

end OMA.S_mo_151883

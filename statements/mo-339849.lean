import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.ProjIcc

/-!
# Run-away Volterra operator

Source: https://mathoverflow.net/questions/339849/run-away-volterra-operator (AB_IM, 4 September 2019; CC BY-SA 4.0).
Credit: @dzako

Question: For a continuous function `k : [0, 1]² → ℝ`, let `A` be the generalized Volterra
integral operator on `C([0, 1], ℝ)` defined by
  `A(f)(t) = ∫₀ᵗ k(s, t) f(s) ds`, `t ∈ [0, 1]`.
Given a finite Borel measure `μ` on `C([0, 1], ℝ)` (with no invariant atom at `0`, i.e. `μ {0} = 0`,
per the author's comment excluding `A`-invariant measures such as `δ₀`), does there always exist a
continuous kernel `k` such that `A` is injective and for every `ε > 0`, there exists a Borel subset
`B ⊆ C([0, 1], ℝ)` with:
* `B ∩ A^n(B) = ∅` for some positive `n ∈ ℕ`, and
* `μ(C([0, 1], ℝ) \ B) < ε`?

Conventions:
* `[0, 1]` is `Set.Icc (0 : ℝ) 1`, and `C([0, 1], ℝ)` carries its standard sup-norm topology and
  corresponding Borel `σ`-algebra `borel C(Set.Icc (0 : ℝ) 1, ℝ)`.
* Since every generalized Volterra operator `A` is linear (`A 0 = 0`), the Dirac mass `δ₀` is
  `A`-invariant for every kernel `k`, making `μ {0} = 0` necessary for the conclusion to hold.
  We include `μ {0} = 0` as the minimal hypothesis implementing the author's comment excluding
  `A`-invariant measures.
* `main` states the affirmative answer ("yes, such a kernel `k` exists").
-/

namespace OMA.S_mo_339849

open MeasureTheory

/-- The unit interval `[0, 1]`. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/-- The generalized Volterra integral operator `A(f)(t) = ∫₀ᵗ k(s, t) f(s) ds` on `C([0, 1], ℝ)`. -/
noncomputable def volterraOp (k : C(UnitInterval × UnitInterval, ℝ))
    (f : C(UnitInterval, ℝ)) : C(UnitInterval, ℝ) where
  toFun t := ∫ s in (0 : ℝ)..t.1,
    k (Set.projIcc 0 1 zero_le_one s, t) * f (Set.projIcc 0 1 zero_le_one s)
  continuous_toFun := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (t : UnitInterval) (s : ℝ) =>
        k (Set.projIcc 0 1 zero_le_one s, t) * f (Set.projIcc 0 1 zero_le_one s))
      ?_ continuous_subtype_val
    exact (k.continuous.comp ((continuous_projIcc.comp continuous_snd).prodMk continuous_fst)).mul
      (f.continuous.comp (continuous_projIcc.comp continuous_snd))

/-- For every finite Borel measure `μ` on `C([0, 1], ℝ)` with `μ {0} = 0`, there exists a
continuous kernel `k : [0, 1]² → ℝ` whose Volterra operator `A` is injective and satisfies the
run-away wandering property up to arbitrarily small `μ`-measure. -/
theorem main :
    letI : MeasurableSpace C(UnitInterval, ℝ) := borel C(UnitInterval, ℝ)
    ∀ (μ : Measure C(UnitInterval, ℝ)), IsFiniteMeasure μ → μ {0} = 0 →
      ∃ k : C(UnitInterval × UnitInterval, ℝ),
        Function.Injective (volterraOp k) ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ B : Set C(UnitInterval, ℝ), MeasurableSet B ∧
            (∃ n : ℕ, 0 < n ∧ Disjoint B ((volterraOp k)^[n] '' B)) ∧
            μ Bᶜ < ENNReal.ofReal ε := by
  sorry

end OMA.S_mo_339849

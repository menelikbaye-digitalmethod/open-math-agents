import OMAStatements.S_mo_76811
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Matthew Daws's counterexample uses the nonnegative even integers as the winning set.
Source: https://mathoverflow.net/a/81260
The outer integral is an ultrafilter limit along the negative even ray. Every
invariant inner measure gives a payoff at most one half, while an ultrafilter
limit along the positive even ray gives payoff one.
-/

namespace OMA.S_mo_76811

open Filter Set
open scoped BoundedContinuousFunction Topology

private theorem tendstoBounded (u : Ultrafilter ℤ) (f : ℤ →ᵇ ℝ) :
    Tendsto f (u : Filter ℤ) (𝓝 (limUnder (u : Filter ℤ) f)) := by
  apply tendsto_nhds_limUnder
  have h : Icc (-‖f‖) ‖f‖ ∈ u.map f := by
    apply Ultrafilter.mem_map.mpr
    exact Eventually.of_forall fun x : ℤ => ⟨f.neg_norm_le_apply x, f.apply_le_norm x⟩
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map f) h
  exact ⟨a, ha⟩

private noncomputable def ultrafilterProbability (u : Ultrafilter ℤ) : FinAddProbability where
  integral :=
    { toFun := fun f => limUnder (u : Filter ℤ) f
      map_add' := fun f g => tendsto_nhds_unique (tendstoBounded u (f + g))
        ((tendstoBounded u f).add (tendstoBounded u g))
      map_smul' := fun c f => tendsto_nhds_unique (tendstoBounded u (c • f))
        ((tendstoBounded u f).const_smul c) }
  monotone_integral := fun {f g} h =>
    le_of_tendsto_of_tendsto' (tendstoBounded u f) (tendstoBounded u g) h
  integral_one := tendsto_nhds_unique (tendstoBounded u 1) tendsto_const_nhds

private noncomputable def rayProbability (ray : ℕ → ℤ) : FinAddProbability :=
  ultrafilterProbability ((Ultrafilter.of (atTop : Filter ℕ)).map ray)

private theorem rayIntegral_eq {ray : ℕ → ℤ} {f : ℤ →ᵇ ℝ} {c : ℝ}
    (h : ∀ᶠ n in atTop, f (ray n) = c) : (rayProbability ray).integral f = c := by
  let u := (Ultrafilter.of (atTop : Filter ℕ)).map ray
  have he : (fun _ : ℤ => c) =ᶠ[(u : Filter ℤ)] f := by
    change ∀ᶠ n in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ), c = f (ray n)
    exact (Ultrafilter.of_le atTop) (h.mono fun _ hn => hn.symm)
  exact tendsto_nhds_unique (tendstoBounded u f) (tendsto_const_nhds.congr' he)

private def winningSet : Set ℤ := {x | 0 ≤ x ∧ x % 2 = 0}

private def positiveRay (n : ℕ) : ℤ := 2 * (n : ℤ)

private def negativeRay (n : ℕ) : ℤ := -positiveRay n

open scoped Classical in
private theorem shiftedIndicator_apply (W : Set ℤ) (y x : ℤ) :
    shiftedIndicator W y x = (if x + y ∈ W then 1 else 0) := by
  classical
  change (Set.indicator {z | z + y ∈ W} (1 : ℤ → ℝ)) x = _
  by_cases h : x + y ∈ W <;> simp [Set.indicator, h]

private theorem negativeRay_shift (y : ℤ) :
    (rayProbability negativeRay).integral (shiftedIndicator winningSet y) = 0 := by
  apply rayIntegral_eq
  refine eventually_atTop.2 ⟨y.natAbs + 1, fun n hn => ?_⟩
  have hy : y ≤ (y.natAbs : ℤ) := Int.le_natAbs
  rw [shiftedIndicator_apply, if_neg]
  change ¬ (0 ≤ -(2 * (n : ℤ)) + y ∧ (-(2 * (n : ℤ)) + y) % 2 = 0)
  omega

private theorem positiveRay_shift (n : ℕ) :
    (rayProbability positiveRay).integral (shiftedIndicator winningSet (negativeRay n)) = 1 := by
  apply rayIntegral_eq
  refine eventually_atTop.2 ⟨n, fun m hm => ?_⟩
  rw [shiftedIndicator_apply, if_pos]
  change 0 ≤ 2 * (m : ℤ) - 2 * (n : ℤ) ∧ (2 * (m : ℤ) - 2 * (n : ℤ)) % 2 = 0
  omega

private theorem invariantPayoff_le (μ outer : FinAddProbability) (hμ : InvariantOn winningSet μ) :
    payoff winningSet μ outer ≤ 1 / 2 := by
  have hbound : shiftedIndicator winningSet 0 + shiftedIndicator winningSet 1 ≤ 1 := by
    intro x
    change shiftedIndicator winningSet 0 x + shiftedIndicator winningSet 1 x ≤ (1 : ℝ)
    simp only [shiftedIndicator_apply, winningSet, mem_ofPred_eq, add_zero]
    split <;> split <;> norm_num
    omega
  have hsum := μ.monotone_integral hbound
  rw [map_add, μ.integral_one, hμ 1] at hsum
  have heq : innerIntegral winningSet μ =
      μ.integral (shiftedIndicator winningSet 0) • (1 : ℤ →ᵇ ℝ) := by
    ext y
    change μ.integral (shiftedIndicator winningSet y) =
      μ.integral (shiftedIndicator winningSet 0) * 1
    simpa only [mul_one] using hμ y
  rw [payoff, heq, map_smul, outer.integral_one, smul_eq_mul, mul_one]
  linarith

private theorem rayPayoff_eq :
    payoff winningSet (rayProbability positiveRay) (rayProbability negativeRay) = 1 := by
  apply rayIntegral_eq
  exact Eventually.of_forall positiveRay_shift

end OMA.S_mo_76811

open OMA.S_mo_76811 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_76811.main) := by
  intro h
  have houter : InvariantOn winningSet (rayProbability negativeRay) := by
    intro y
    rw [negativeRay_shift y, negativeRay_shift 0]
  obtain ⟨μ, hμ, hmax⟩ := h winningSet (rayProbability negativeRay) houter
  have hle := hmax (rayProbability positiveRay)
  rw [rayPayoff_eq] at hle
  have hub := invariantPayoff_le μ (rayProbability negativeRay) hμ
  linarith

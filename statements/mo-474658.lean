import Mathlib

/-!
# A constant-kernel counterexample to Skorokhod coupling

Source: https://mathoverflow.net/questions/474658

Take dimension one and put equal mass at 0 and 1. Its Brownian bridge in
distribution-function coordinates is the path equal to Z before time 1 and
0 at time 1, where Z is centered normal with variance 1/4. This has the
centered Gaussian finite-dimensional laws with covariance F(min(s,t)) -
F(s)F(t), since F is 1/2 before time 1 and 1 at time 1.

Use a Polish Skorokhod metric and its Borel sigma-algebra on the càdlàg
paths. The statement takes these structures and the measurability of the
bridge path parametrization as inputs. Every sample kernel is constant
at the bridge law, so the assumed almost-sure weak convergence holds.
-/

namespace OMA.S_mo_474658

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

def Cadlag (f : unitInterval → ℝ) : Prop :=
  (∀ t, ContinuousWithinAt f (Ici t) t) ∧
    ∀ t : unitInterval, 0 < t → ∃ a : ℝ, Tendsto f (𝓝[<] t) (𝓝 a)

def Paths := {f : unitInterval → ℝ // Cadlag f}

noncomputable def bridgePath (z : ℝ) : Paths := by
  refine ⟨fun t => if t < 1 then z else 0, ?_, ?_⟩
  · intro t
    by_cases ht : t < 1
    · change Tendsto (fun s : unitInterval => if s < 1 then z else 0)
        (𝓝[Ici t] t) (𝓝 (if t < 1 then z else 0))
      rw [if_pos ht]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs
      exact (if_pos hs).symm
    · have heq : t = 1 := le_antisymm (unitInterval.le_one _) (le_of_not_gt ht)
      subst t
      have heq : Ici (1 : unitInterval) = {1} := by
        ext s
        exact ⟨fun hs => le_antisymm (unitInterval.le_one _) hs, fun hs => hs.ge⟩
      rw [heq]
      exact continuousWithinAt_singleton
  · intro t _
    refine ⟨z, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Iio t) (a := t)] with s hs
    exact (if_pos (lt_of_lt_of_le hs (unitInterval.le_one _))).symm

noncomputable def sampleLaw : Measure (ℕ → unitInterval) :=
  Measure.infinitePi fun _ =>
    bernoulliMeasure (0 : unitInterval) 1 ⟨1 / 2, by constructor <;> norm_num⟩

noncomputable def bridgeLaw [MeasurableSpace Paths] (hm : Measurable bridgePath) :
    ProbabilityMeasure Paths :=
  ProbabilityMeasure.map (⟨gaussianReal 0 (1 / 4), inferInstance⟩ : ProbabilityMeasure ℝ)
    hm.aemeasurable

def HasCoupling [MetricSpace Paths] [MeasurableSpace Paths]
    [MeasurableSpace (ProbabilityMeasure Paths)]
    (K : ∀ n : ℕ, (Fin n → unitInterval) → ProbabilityMeasure Paths)
    (μ₀ : ProbabilityMeasure Paths) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω) (Q : @Measure Ω m) (_ : IsProbabilityMeasure Q)
    (Y : Ω → ℕ → unitInterval) (B : Ω → Paths)
    (Kstar : ∀ n : ℕ, (Fin n → unitInterval) → ProbabilityMeasure Paths),
      HasLaw Y sampleLaw Q ∧ HasLaw B μ₀ Q ∧
      (∀ n, Measurable (Kstar n)) ∧
      (∀ n, HasLaw (fun ω => Kstar n (fun i => Y ω i.val))
        (sampleLaw.map (fun s => K n (fun i => s i.val))) Q) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂Q,
        Tendsto (fun n => (Kstar n (fun i => Y ω i.val) : Measure Paths)
          {f | ε < dist f (B ω)}) atTop (𝓝 0)

theorem main :
    ∀ [MetricSpace Paths] [PolishSpace Paths] [MeasurableSpace Paths] [BorelSpace Paths]
      (hm : Measurable bridgePath),
      letI : MeasurableSpace (ProbabilityMeasure Paths) := borel _
      let μ₀ := bridgeLaw hm
      let K : ∀ n : ℕ, (Fin n → unitInterval) → ProbabilityMeasure Paths := fun _ _ => μ₀
      (∀ n, Measurable (K n)) ∧
      (∀ᵐ s ∂sampleLaw, Tendsto (fun n => K n (fun i => s i.val)) atTop (𝓝 μ₀)) ∧
      ¬ HasCoupling K μ₀ := by
  sorry

end OMA.S_mo_474658

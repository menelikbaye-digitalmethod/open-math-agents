import OMAStatements.S_mo_362713
import Mathlib

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open OMA.S_mo_362713

private def w₀ : OMA.S_mo_362713.Path Unit := ContinuousMap.const _ ()
private noncomputable def P₀ (_ : Unit) : Measure (OMA.S_mo_362713.Path Unit) := Measure.dirac w₀

private theorem hit₀ (w : OMA.S_mo_362713.Path Unit) : hitting w Set.univ = 0 := by
  apply le_antisymm _ bot_le
  apply iInf_le_of_le ⟨0, Set.mem_univ _⟩
  simp

private theorem mom₀ (x : Unit) : moment P₀ Set.univ x = 1 := by
  simp [moment, hit₀, expTime, P₀]

private theorem trans₀ (t : ℝ≥0) (f : Unit → ℝ) (x : Unit) :
    transition P₀ t f x = f x := by
  unfold transition
  have e : (fun w : OMA.S_mo_362713.Path Unit => f (w t)) = fun _ => f x := by
    funext w
    rw [Subsingleton.elim (w t) x]
  rw [e]
  haveI : IsProbabilityMeasure (P₀ x) := by unfold P₀; infer_instance
  simp

private theorem markov₀ : StrongMarkov P₀ := by
  intro x τ hτ A hA u B hB
  apply lintegral_congr
  intro w
  classical
  have he : {v : OMA.S_mo_362713.Path Unit | v u ∈ B} = if () ∈ B then Set.univ else ∅ := by
    ext v
    change v u ∈ B ↔ v ∈ (if () ∈ B then Set.univ else ∅)
    rw [Subsingleton.elim (v u) ()]
    split <;> simp_all
  rw [he, Subsingleton.elim (w (τ w + u)) ()]
  by_cases h : () ∈ B <;> simp [P₀, h, Set.indicator]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362713.main) := by
  intro claim
  let μ : Measure Unit := Measure.dirac ()
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  obtain ⟨q, H, hH, hq, ht⟩ := claim Unit μ P₀
    (fun _ => by unfold P₀; infer_instance)
    measurable_const
    (fun x => Filter.Eventually.of_forall fun w => Subsingleton.elim _ _)
    markov₀
    (fun t f g _ _ _ _ => by simp [trans₀])
    Set.univ isCompact_univ
    (fun x => by simp only [hit₀]; exact aemeasurable_const)
    ⟨1, by simp, fun x => by simp [mom₀]⟩
  have hz (t : ℝ≥0) : q t = 0 := by
    apply Lp.ext
    filter_upwards [hq t, Lp.coeFn_zero ℝ 2 μ] with x hx hy
    simp [hx, hy, trans₀]
  have hzlim : Tendsto q (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    rw [show q = fun _ => 0 from funext hz]
    exact tendsto_const_nhds
  have hzero : H = 0 := by simpa using tendsto_nhds_unique ht hzlim
  have hh : (0 : Unit → ℝ) =ᵐ[μ] fun _ => 1 := by
    filter_upwards [hH, Lp.coeFn_zero ℝ 2 μ] with x hx hy
    rw [hzero] at hx
    simpa [hy, mom₀] using hx
  have hf : ∀ᵐ x ∂μ, False := hh.mono fun x hx => zero_ne_one (by simpa using hx : (0 : ℝ) = 1)
  simpa [ae_iff, μ] using hf

import OMAStatements.S_mo_500570
import Mathlib
open MeasureTheory OMA.S_mo_500570
theorem OMA.solution : type_of% @OMA.S_mo_500570.main := by
  intro Ω m P hP W hW
  let X : NNReal → Ω → ℝ := fun t _ => t
  have hs (τ : Ω → NNReal) : Sol P X τ := Filter.Eventually.of_forall (fun _ _ => rfl)
  refine ⟨?_, X, hs _, hs _, ?_⟩
  · intro A B τ υ hA hB
    filter_upwards [hA, hB] with ω a b
    intro t
    let s := min t (min (τ ω) (υ ω))
    have h₁ : s ≤ τ ω := le_trans (min_le_right ..) (min_le_left ..)
    have h₂ : s ≤ υ ω := le_trans (min_le_right ..) (min_le_right ..)
    have ha := a s
    have hb := b s
    simp only [stopped, min_eq_left h₁] at ha
    simp only [stopped, min_eq_left h₂] at hb
    exact ha.trans hb.symm
  · let f (a : NNReal) : NNReal → ℝ := fun t => ((min t a : NNReal) : ℝ)
    change Measure.map (fun _ : Ω => f 1) P ≠ Measure.map (fun _ : Ω => f 2) P
    rw [Measure.map_const, Measure.map_const, measure_univ, one_smul, one_smul]
    intro h
    let S : Set (NNReal → ℝ) := {g | g 2 = 1}
    have ev : Measurable (fun g : NNReal → ℝ => g 2) := measurable_pi_apply _
    have hm : MeasurableSet S := ev (measurableSet_singleton (1 : ℝ))
    have he := congrArg (fun μ : Measure (NNReal → ℝ) => μ S) h
    change Measure.dirac (f 1) S = Measure.dirac (f 2) S at he
    have h1 : f 1 ∈ S := by change ((min 2 1 : NNReal) : ℝ) = 1; norm_num [min_def]
    have h2 : f 2 ∉ S := by change ¬ ((min 2 2 : NNReal) : ℝ) = 1; norm_num
    simp [Measure.dirac_apply' _ hm, h1, h2] at he

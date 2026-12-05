-- Credit: @zhibuzhibu
import OMAStatements.S_mo_289493

open Filter MeasureTheory
open scoped Topology

namespace OMA.Work

lemma natCast_not_convergent (l : ℝ) :
    ¬ Tendsto (fun t : ℕ => (t : ℝ)) atTop (𝓝 l) := by
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop l

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289493.main) := by
  intro claimed
  let : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let F : Filtration ℕ (⊤ : MeasurableSpace Unit) := ⊤
  have : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hc : ∀ᵐ _ω ∂μ, ∃ l : ℝ,
      Tendsto (fun t : ℕ => (t : ℝ)) atTop (𝓝 l) := by
    refine claimed Unit ℝ Unit
      (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => 1)
      ?_ ?_ μ F (fun t _ => (t : ℝ)) (fun _ _ => 0)
      (fun _ => 1) (fun _ => 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i u
      simp
    · intro u v huv
      exact congrFun huv ()
    · exact ⟨0, LipschitzWith.const (1 : ℝ)⟩
    · intro t
      exact zero_lt_one
    · exact stronglyAdapted_const' F (fun t => (t : ℝ))
    · exact stronglyAdapted_const F (0 : ℝ)
    · intro t
      exact integrable_zero Unit ℝ μ
    · intro t
      change μ[(0 : Unit → ℝ) | F t] =ᵐ[μ] 0
      rw [condExp_zero]
    · intro t
      exact Filter.Eventually.of_forall fun _ => by simp [Nat.cast_add]
  have hc' : ∃ l : ℝ, Tendsto (fun t : ℕ => (t : ℝ)) atTop (𝓝 l) := by
    simpa [μ] using hc
  obtain ⟨l, hl⟩ := hc'
  exact OMA.Work.natCast_not_convergent l hl

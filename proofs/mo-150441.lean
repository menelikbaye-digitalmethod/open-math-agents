import OMAStatements.S_mo_150441
import Mathlib

-- Credit: @altock

open MeasureTheory OMA.S_mo_150441
open scoped ENNReal

private lemma pos_tail {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    (f : Lp ℝ p μ) (hf : f ≠ 0) : ∃ ε : ℝ, 0 < ε ∧ 0 < μ {x | ε ≤ ‖f x‖} := by
  classical
  by_contra h
  apply hf
  apply Lp.ext
  have hcuts : ∀ᵐ x ∂μ, ∀ n : ℕ, ¬ 1 / ((n : ℝ) + 1) ≤ ‖f x‖ := by
    apply ae_all_iff.mpr
    intro n
    have hnull : μ {x | 1 / ((n : ℝ) + 1) ≤ ‖f x‖} = 0 := by
      by_contra hn
      exact h ⟨1 / ((n : ℝ) + 1), by positivity, pos_iff_ne_zero.mpr hn⟩
    exact measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [hcuts, Lp.coeFn_zero ℝ p μ] with x hx hx0
  rw [hx0]
  change f x = 0
  by_contra hn
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hn)
  exact hx n hn'.le

/-- Every distinct pair can be separated by a basic neighborhood, including
in L⁰, where the quasi-norm itself would give no separation. -/
private lemma lpT1 {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞) :
    @T1Space (Lp ℝ p μ) (lpTopology μ p) := by
  refine @T1Space.mk _ (lpTopology μ p) (fun a => ?_)
  let _ := lpTopology μ p
  apply isOpen_compl_iff.mp
  refine TopologicalSpace.GenerateOpen.basic _ ?_
  intro f hf
  have hfa : f - a ≠ 0 := sub_ne_zero.mpr (by simpa using hf)
  by_cases hp : p = 0
  · obtain ⟨ε, hε, hm⟩ := pos_tail (f - a) hfa
    refine ⟨ε, hε, μ {x | ε ≤ ‖(f - a) x‖}, hm, ?_⟩
    intro u hu h
    have hua : u = a := h
    subst u
    simpa [basicNh, hp] using hu
  · have hn : 0 < ‖f - a‖ := lt_of_le_of_ne ENNReal.toReal_nonneg
        (Ne.symm (fun he => hfa ((Lp.norm_eq_zero_iff (pos_iff_ne_zero.mpr hp)).mp he)))
    refine ⟨‖f - a‖, hn, 1, zero_lt_one, ?_⟩
    intro u hu h
    have hua : u = a := h
    subst u
    simpa [basicNh, hp] using hu

-- Pullbacks fix zero. Its Dirac law gives every Borel set containing zero
-- full probability, and gives every other Borel set zero probability.
theorem OMA.solution : type_of% @OMA.S_mo_150441.main := by
  intro X G _ _ _ _ _ μ h _ p
  let _ := lpTopology μ p
  let _ := borel (Lp ℝ p μ)
  have _ : BorelSpace (Lp ℝ p μ) := ⟨rfl⟩
  have _ := lpT1 μ p
  refine ⟨Measure.dirac (0 : Lp ℝ p μ), inferInstance, ?_, ?_⟩
  · intro g
    rw [Measure.map_dirac]
    rfl
  · intro A hA _
    by_cases h₀ : (0 : Lp ℝ p μ) ∈ A
    · right
      simp [Measure.dirac_apply' _ hA.compl, h₀]
    · left
      simp [Measure.dirac_apply' _ hA, h₀]

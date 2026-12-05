import OMAStatements.S_arxiv_2601_00350

open OMA.S_arxiv_2601_00350
open scoped NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_00350.main) := by
  intro hmain
  let E : ℝ≥0 → ℝ≥0 := fun t => if t = 0 then 0 else 1
  let d : Bool → ℝ≥0 → ℝ := fun _ u => min (u : ℝ) 1
  have hE_mono : Monotone E := by
    intro a b hab
    by_cases ha : a = 0
    · simp [E, ha]
    · have hb : b ≠ 0 := fun h => ha (le_antisymm (h ▸ hab) (by positivity))
      simp [E, ha, hb]
  have hE_pos : ∀ t : ℝ≥0, 0 < t → 0 < E t := by
    intro t ht
    simp [E, ht.ne']
  have hd_mem : ∀ (x : Bool) (u : ℝ≥0), d x u ∈ Set.Icc (0 : ℝ) 1 := by
    intro x u
    exact ⟨le_min (by positivity) (by norm_num), min_le_right _ _⟩
  obtain ⟨ψ, hψ_adm, hψ_opt⟩ :=
    hmain.1 Bool inferInstance inferInstance E d hE_mono hE_pos hd_mem
  have hcost1 := hψ_adm.2 1
  have hsum1 : (ψ false 1 : ℝ) + (ψ true 1 : ℝ) = 1 := by
    have ht := hcost1.2
    rw [tsum_fintype, Fintype.sum_bool] at ht
    simpa [E, add_comm] using ht
  have hpick : ∃ x₀ : Bool, (ψ x₀ 1 : ℝ) ≤ 1 / 2 := by
    by_cases h : (ψ false 1 : ℝ) ≤ 1 / 2
    · exact ⟨false, h⟩
    · refine ⟨true, ?_⟩
      linarith
  obtain ⟨x₀, hx₀⟩ := hpick
  let φ₀ : Bool → ℝ≥0 → ℝ≥0 := fun x t => if x = x₀ then E t else 0
  have hφ₀_adm : admissible cellCost E φ₀ := by
    refine ⟨fun x => ?_, fun t => ?_⟩
    · by_cases hx : x = x₀
      · simpa [φ₀, hx] using hE_mono
      · simpa [φ₀, hx] using monotone_const
    · refine ⟨(hasSum_fintype _).summable, ?_⟩
      rw [tsum_fintype, Fintype.sum_bool]
      cases x₀ <;> simp [φ₀]
  have hle := hψ_opt x₀ 1 φ₀ hφ₀_adm
  have hlhs : d x₀ (φ₀ x₀ 1) = 1 := by
    simp [d, φ₀, E]
  have hrhs : d x₀ (ψ x₀ 1) ≤ 1 / 2 :=
    (min_le_left _ _).trans hx₀
  linarith

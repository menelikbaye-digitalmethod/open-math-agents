import OMAStatements.S_mo_294379
import Mathlib

open OMA.S_mo_294379 Set

private def equivIcc : Space Unit ≃ₜ Set.Icc (0 : ℝ) 1 where
  toFun f := f.1 ()
  invFun y := ⟨fun _ => y, upperSemicontinuous_const⟩
  left_inv f := by
    ext x
    cases x
    rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_apply ()).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ => continuous_id) _

private def clamp01 (r : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 r), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

private lemma continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01
  fun_prop

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294379.main) := by
  intro H
  let p0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let pm : Set.Icc (0 : ℝ) 1 := ⟨(1 : ℝ) / 2, by norm_num⟩
  obtain ⟨h, hh⟩ := H Unit (equivIcc.symm p0) (equivIcc.symm pm)
  let φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 := equivIcc.symm.trans (h.trans equivIcc)
  have hφ0 : φ p0 = pm := by
    simp [φ, hh]
  have hS1_eq : clamp01 '' Set.Ioc (0 : ℝ) 1 = {x : Set.Icc (0 : ℝ) 1 | x ≠ p0} := by
    ext ⟨r, hr0, hr1⟩
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, hEq⟩
      have hr : r = t := by
        have := congrArg Subtype.val hEq
        dsimp only [clamp01] at this
        rw [min_eq_right ht1, max_eq_right (le_of_lt ht0)] at this
        exact this.symm
      intro h0
      have : r = 0 := congrArg Subtype.val h0
      linarith
    · intro hne
      have hr_pos : 0 < r := lt_of_le_of_ne hr0 (fun h0 => hne (Subtype.ext h0.symm))
      refine ⟨r, ⟨hr_pos, hr1⟩, ?_⟩
      apply Subtype.ext
      dsimp only [clamp01]
      rw [min_eq_right hr1, max_eq_right hr0]
  have hS1_pre : IsPreconnected {x : Set.Icc (0 : ℝ) 1 | x ≠ p0} := by
    rw [← hS1_eq]
    exact isPreconnected_Ioc.image clamp01 continuous_clamp01.continuousOn
  have hS2_pre : IsPreconnected (Subtype.val '' (φ '' {x : Set.Icc (0 : ℝ) 1 | x ≠ p0})) :=
    (hS1_pre.image φ φ.continuous.continuousOn).image Subtype.val continuous_subtype_val.continuousOn
  have hS2_eq : Subtype.val '' (φ '' {x : Set.Icc (0 : ℝ) 1 | x ≠ p0}) =
      Set.Icc (0 : ℝ) 1 \ {(1 : ℝ) / 2} := by
    ext r
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨(φ x).2, ?_⟩
      intro heq
      apply hx
      apply φ.injective
      rw [hφ0]
      exact Subtype.ext heq
    · rintro ⟨hr, hne⟩
      refine ⟨⟨r, hr⟩, ⟨φ.symm ⟨r, hr⟩, ?_, φ.apply_symm_apply _⟩, rfl⟩
      intro hEq
      have : φ (φ.symm ⟨r, hr⟩) = φ p0 := congrArg φ hEq
      rw [φ.apply_symm_apply, hφ0] at this
      exact hne (congrArg Subtype.val this)
  rw [hS2_eq] at hS2_pre
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 \ {(1 : ℝ) / 2} := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 \ {(1 : ℝ) / 2} := by norm_num
  have hmem := hS2_pre.Icc_subset h0 h1 (show (1 : ℝ) / 2 ∈ Set.Icc 0 1 by norm_num)
  exact hmem.2 rfl

import OMAStatements.S_mo_262823
import Mathlib

noncomputable def OMA.phi262823 : Zsqrtd 2 →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt 2, by
    rw [Real.mul_self_sqrt (by norm_num)]; norm_num⟩

lemma OMA.phi262823_apply (a : Zsqrtd 2) :
    OMA.phi262823 a = (a.re : ℝ) + (a.im : ℝ) * Real.sqrt 2 := by
  simp [OMA.phi262823]

theorem OMA.solution : type_of% @OMA.S_mo_262823.main := by
  refine ⟨IsUnit.of_mul_eq_one (⟨-1, 1⟩ : Zsqrtd 2) (by ext <;> decide),
    IsUnit.of_mul_eq_one (⟨-1, -1⟩ : Zsqrtd 2) (by ext <;> decide), ?_⟩
  intro u v hu hv
  have hvu : v * u = -1 := by
    apply Units.ext
    push_cast
    rw [hu, hv]
    ext <;> decide
  have hv' : v = -1 * u⁻¹ := eq_mul_inv_of_mul_eq hvu
  have hu' : u = -1 * v⁻¹ := by
    apply eq_mul_inv_of_mul_eq
    rw [mul_comm]; exact hvu
  refine ⟨?_, ?_⟩
  · intro h
    have hmem : v ∈ Subgroup.zpowers u := by rw [h]; exact Subgroup.mem_zpowers v
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have key := congrArg (fun w : (Zsqrtd 2)ˣ => OMA.phi262823 (w : Zsqrtd 2)) hn
    have e1 : OMA.phi262823 ((u ^ n : (Zsqrtd 2)ˣ) : Zsqrtd 2) =
        ((Units.map (OMA.phi262823 : Zsqrtd 2 →* ℝ) u ^ n : ℝˣ) : ℝ) := by
      rw [← map_zpow]; rfl
    have e2 : ((Units.map (OMA.phi262823 : Zsqrtd 2 →* ℝ) u : ℝˣ) : ℝ) = 1 + Real.sqrt 2 := by
      show OMA.phi262823 (u : Zsqrtd 2) = _
      rw [hu, OMA.phi262823_apply]; simp
    rw [e1, Units.val_zpow_eq_zpow_val, e2, hv, OMA.phi262823_apply] at key
    have hpos : (0 : ℝ) < (1 + Real.sqrt 2) ^ n := by positivity
    have hs : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp at key
    linarith
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      intro w hw
      rcases hw with rfl | hw
      · exact Subgroup.subset_closure (by simp)
      · rw [Set.mem_singleton_iff] at hw
        subst hw
        rw [hu']
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
    · rw [Subgroup.closure_le]
      intro w hw
      rcases hw with rfl | hw
      · exact Subgroup.subset_closure (by simp)
      · rw [Set.mem_singleton_iff] at hw
        subst hw
        rw [hv']
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))

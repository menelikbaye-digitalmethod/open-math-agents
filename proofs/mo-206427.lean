import OMAStatements.S_mo_206427

open OMA.S_mo_206427

theorem OMA.solution : type_of% @OMA.S_mo_206427.main := by
  intro k hk
  constructor
  · intro H V hV
    by_cases hdiv : ∀ r ∈ Finset.Icc 2 (k + 1), ∃ v ∈ V, r ∣ v
    · exact H V hV hdiv
    · push Not at hdiv
      obtain ⟨r, hr, hnd⟩ := hdiv
      obtain ⟨hr2, hrk⟩ := Finset.mem_Icc.1 hr
      have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      refine ⟨1 / r, ⟨by positivity, ?_⟩, fun v hv => ?_⟩
      · rw [div_le_one hrpos]; exact_mod_cast (show 1 ≤ r by omega)
      · unfold nd
        set z : ℤ := round ((1 / (r : ℝ)) * v)
        have hne : (v : ℤ) - r * z ≠ 0 := by
          intro h
          apply hnd v hv
          have : (r : ℤ) ∣ (v : ℤ) := ⟨z, by linarith⟩
          exact_mod_cast this
        have hge : 1 ≤ |((v : ℤ) - r * z : ℤ)| := Int.one_le_abs hne
        have hge' : (1 : ℝ) ≤ |((v : ℝ) - r * z)| := by exact_mod_cast hge
        have heq : (1 / (r : ℝ)) * v - z = ((v : ℝ) - r * z) / r := by
          field_simp
        rw [heq, abs_div, abs_of_pos hrpos]
        have hk' : (r : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hrk
        calc 1 / ((k : ℝ) + 1) ≤ 1 / r := one_div_le_one_div_of_le hrpos hk'
          _ ≤ |(v : ℝ) - r * z| / r := by gcongr
  · intro H V hV _
    exact H V hV

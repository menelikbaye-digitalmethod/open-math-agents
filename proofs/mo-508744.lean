import OMAStatements.S_mo_508744
import Mathlib

open OMA.S_mo_508744

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508744.main) := by
  intro h
  set s : ℝ := Real.sqrt 2 / 2 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by
    have h2 : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hs]; linarith
  have hempty : covered 1 (1 / 2) (1 / 2 - s) (Real.pi / 4) = ∅ := by
    ext ⟨a, b⟩
    simp only [covered, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨v₁, ⟨h10, h11⟩, v₂, ⟨h20, h21⟩, ha, hb⟩
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, ← hs] at ha hb
    push_cast at h11 h21
    have e1 : ((a + b - 1 : ℤ) : ℝ) = s * (2 * v₁ - 1) := by push_cast; linarith
    have e2 : ((b - a : ℤ) : ℝ) = s * (2 * v₂ - 1) := by push_cast; linarith
    have u1 : ((a + b - 1 : ℤ) : ℝ) < 1 := by rw [e1]; nlinarith
    have u2 : ((a + b - 1 : ℤ) : ℝ) > -1 := by rw [e1]; nlinarith
    have u3 : ((b - a : ℤ) : ℝ) < 1 := by rw [e2]; nlinarith
    have u4 : ((b - a : ℤ) : ℝ) > -1 := by rw [e2]; nlinarith
    have i1 : a + b - 1 < 1 := by exact_mod_cast u1
    have i2 : a + b - 1 > -1 := by exact_mod_cast u2
    have i3 : b - a < 1 := by exact_mod_cast u3
    have i4 : b - a > -1 := by exact_mod_cast u4
    omega
  have hmem : (0 : ℕ) ∈ {k : ℕ | ∃ c₁ c₂ θ : ℝ, (covered 1 c₁ c₂ θ).ncard = k} :=
    ⟨1 / 2, 1 / 2 - s, Real.pi / 4, by rw [hempty, Set.ncard_empty]⟩
  rw [h 1 le_rfl] at hmem
  simp at hmem

import OMAStatements.S_mo_162055
import Mathlib

open OMA.S_mo_162055

theorem OMA.solution : type_of% @OMA.S_mo_162055.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz g hg
    have hn : Complex.normSq (z^3) = 1 := by simp [hz]
    have hi : (z^3)⁻¹ = star (z^3) := by
      apply inv_eq_of_mul_eq_one_right
      change z^3 * (starRingEnd ℂ) (z^3) = 1
      rw [Complex.mul_conj, hn, Complex.ofReal_one]
    rcases hg with ⟨ha, hb, hc⟩
    refine ⟨ha, ?_, ?_⟩
    · change (z^3)⁻¹ * g 1 0 = star (z^3 * g 0 1)
      rw [hi, hb, star_mul, mul_comm]
    · change Complex.normSq (g 0 0) - Complex.normSq (z^3 * g 0 1) = 1
      simpa [map_mul, hn] using hc
  · intro g hg
    rcases hg with ⟨ha, hb, hc⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [action, ha, hb, show (-1 : ℂ)^3 = -1 by norm_num]
  · refine ⟨!![0, 1; 1, 0], ?_, ?_⟩
    · simp [p]
    · rintro ⟨A, B, hX, hA, hB⟩
      have ha := congrArg (fun g : M => g 0 1) (hA 2 (by norm_num))
      have hb := congrArg (fun g : M => g 0 1) (hB 2 (by norm_num))
      change (2 : ℂ)^3 * A 0 1 = 2 * A 0 1 at ha
      change (2 : ℂ)^3 * B 0 1 = (2 : ℂ)⁻¹ * B 0 1 at hb
      have ha' : A 0 1 = 0 := by linear_combination ha / 6
      have hb' : B 0 1 = 0 := by linear_combination 2 * hb / 15
      have h := congrArg (fun g : M => g 0 1) hX
      change (1 : ℂ) = A 0 1 + B 0 1 at h
      simp [ha', hb'] at h

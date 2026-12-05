import OMAStatements.S_mo_334001
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334001.main := by
  intro h
  rcases h with ⟨s, hadd, hsmul, hinv, hnondeg⟩
  have hinvE := hinv (0, 1)
  have hzero : s (0, 1) = 0 := by
    have hscale : s (0, 2) = (2 : ℚ) * s (0, 1) := by
      convert hsmul 2 (0, 1) using 1 <;> norm_num
    have hinv' : s (0, 2) = s (0, 1) := by
      simpa [OMA.S_mo_334001.scaleEps] using hinvE
    linarith
  have hzeroa : ∀ a : ℚ, s (0, a) = 0 := by
    intro a
    have ha := hsmul a (0, 1)
    simpa [hzero] using ha
  have hvanish : ∀ a : ℚ × ℚ, s (OMA.S_mo_334001.dualMul (0, 1) a) = 0 := by
    intro a
    rcases a with ⟨a, b⟩
    simp [OMA.S_mo_334001.dualMul, hzeroa]
  have heq := hnondeg (0, 1) hvanish
  norm_num at heq

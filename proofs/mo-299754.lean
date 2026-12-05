import OMAStatements.S_mo_299754
import Mathlib

open OMA.S_mo_299754 MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299754.main) := by
  intro h
  let Y : S3 → ℂ := fun l => (l.val.1.re : ℂ)
  let e : S3 := ⟨(1,0), by simp⟩
  let j : S3 := ⟨(0,1), by simp⟩
  have hY : SphericalHarmonic 1 Y := by
    refine ⟨X 0, isHomogeneous_X _ 0, ?_, ?_⟩
    · apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i = 0 <;> simp [pderiv_X, hi, eq_comm]
    · intro l
      simp [coords, Y]
  have hn : Y ≠ 0 := by
    intro hh
    have := congrFun hh e
    simpa [Y,e] using this
  obtain ⟨f,hf,law⟩ := h 1 Y hY hn
  apply hf
  ext z
  have hz := law j (z.2,-z.1)
  simpa [act, j, Y] using hz

import OMAStatements.S_mo_490379
import Mathlib
open OMA.S_mo_490379

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490379.main) := by
  intro h
  let f : Polynomial ℤ := Polynomial.X + Polynomial.C 1
  let g : Polynomial ℤ := Polynomial.C 2 * Polynomial.X
  have hf : 0 < f.natDegree := by rw [show f.natDegree = 1 from Polynomial.natDegree_X_add_C (1:ℤ)]; decide
  have hg : 0 < g.natDegree := by
    simp [g, Polynomial.natDegree_mul, show (2:ℤ) ≠ 0 by decide]
  obtain ⟨R, hR, hn, hc⟩ := h f g hf hg
  letI := hR
  letI : Nontrivial R := hn
  have hh := hc (0:R)
  have h12 : (1:R) = 2 := by
    simpa [realize, f, g, Polynomial.eval₂_mul_X] using hh
  have hcancel : (1:R) + 0 = 1 + 1 := by simpa only [add_zero, one_add_one_eq_two] using h12
  aesop

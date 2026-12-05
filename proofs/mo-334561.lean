import OMAStatements.S_mo_334561
import Mathlib

open OMA.S_mo_334561

theorem OMA.solution : type_of% @OMA.S_mo_334561.main := by
  refine ⟨by decide, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have elim : ∀ u v w x y : G, 0 = u - v → 0 = w - x + y - w → 1 = x - u + v - y → False := by decide
    have h0 := hf 1 0 1
    norm_num [twist] at h0
    exact elim (f 0 1) (f 1 0) (f 1 1) (f 2 1) (f 1 2) h0 (hf 1 1 1) (hf 1 2 1)
  · have h : ∀ a c : G, (∑ j : G, twist a (c + (j-1)*a) a) = if a = 0 then 0 else 1 := by decide
    simp only [lensDW, h, Fin.sum_univ_three]
    simp [phase, Complex.mul_im, Complex.inv_re, Complex.inv_im]
    ring_nf
    positivity

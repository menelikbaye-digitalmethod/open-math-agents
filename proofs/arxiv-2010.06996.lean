import OMAStatements.S_arxiv_2010_06996
import Mathlib

open OMA.S_arxiv_2010_06996 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06996.main := by
  intro n i C r q a hi hr hj h1 hq
  funext j
  have hc : C j = 2 ∨ C j = 0 ∨ C j = -1 ∨ C j = -2 ∨ C j = -3 := by
    by_cases h : j = i
    · subst h; exact Or.inl hi
    · exact Or.inr (hj j h)
  rcases hc with hc | hc | hc | hc | hc
  · simp only [rootMonomial, cartanDrinfeld, hc, if_pos]
    congr 1
    have e1 : -r - r = -(r*2) := by ring
    have e2 : -r + r = 0 := by ring
    have e3 : r - r = 0 := by ring
    have e4 : r + r = r*2 := by ring
    rw [e1, e2, e3, e4]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel
  · simp [rootMonomial, cartanDrinfeld, hc]
  · simp only [rootMonomial, cartanDrinfeld, hc]
    norm_num
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel
  · have r1 : r = 1 := h1 j (Or.inl hc)
    subst r1
    simp only [rootMonomial, cartanDrinfeld, hc]
    norm_num
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel
  · have r1 : r = 1 := h1 j (Or.inr hc)
    subst r1
    simp only [rootMonomial, cartanDrinfeld, hc]
    norm_num
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel

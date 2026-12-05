import OMAStatements.S_mo_231719
import Mathlib
open OMA.S_mo_231719
private lemma hzero (N k : ℕ) (z : ℂ) : H N k 0 z = 1 := by
  rw [H]
  simp
private lemma hone (k : ℕ) (z : ℂ) : H 2 k 1 z = z - 1/2 := by
  rw [H]
  norm_num [Fin.sum_univ_succ, D]
private lemma htwo (k : ℕ) (z : ℂ) : H 2 k 2 z = (z - 1/2)^2 - 2 * D 2 k 2 := by
  rw [H]
  norm_num [Fin.sum_univ_succ, hzero, D]
private lemma impossible (k : ℕ) (c a b : ℂ) :
    ¬ (∀ z : ℂ, H 2 0 1 z = c * H 2 k 2 (a*z+b)) := by
  intro h
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  simp only [hone, htwo] at h0 h1 hm
  have ha : c * a^2 = 0 := by linear_combination (2*h0 - h1 - hm) / 2
  rcases mul_eq_zero.mp ha with hc | ha
  · subst c; norm_num at h0
  · have az : a = 0 := sq_eq_zero_iff.mp ha
    subst a
    have bad : (1 : ℂ) = 0 := by linear_combination h1 - h0
    exact one_ne_zero bad

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231719.main) := by
  intro h
  rcases h 2 (by omega) 1 (by omega) with ⟨f,a,b,h⟩ | ⟨k,hk,f,a,b,h⟩
  · apply impossible 1 (f 2) (a 0) (b 0)
    simpa using h 2 (by omega)
  · apply impossible k (f 2) (a 0) (b 0)
    simpa using h 2 (by omega)

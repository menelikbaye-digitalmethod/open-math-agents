import OMAStatements.S_mo_182446
import Mathlib

/-!
The claimed convexity fails already for the example generating function given in the question,
g(x) = 0.3 x + 0.1 x^2 + 0.6 x^4, with b1 = 1/10, b2 = 1, gamma = 1 and n = 4:
f(3/10) + f(1/2) < 2 f(2/5), which contradicts convexity at the midpoint 2/5.

Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
-/

namespace OMA.S_mo_182446

/-- The example in the question: `g(x) = 0.3 x + 0.1 x^2 + 0.6 x^4`. -/
noncomputable def pEx : ℕ → ℝ := fun k =>
  if k = 1 then 3 / 10 else if k = 2 then 1 / 10 else if k = 4 then 6 / 10 else 0

lemma g_pEx (x : ℝ) : g 4 pEx x = 3 / 10 * x + 1 / 10 * x ^ 2 + 6 / 10 * x ^ 4 := by
  simp [g, pEx, Finset.sum_range_succ]

lemma gd_pEx (x : ℝ) : gd 4 pEx x = 3 / 10 + 2 / 10 * x + 24 / 10 * x ^ 3 := by
  simp [gd, pEx, Finset.sum_range_succ]
  ring

lemma gd_pEx_one : gd 4 pEx 1 = 29 / 10 := by
  rw [gd_pEx]; norm_num

lemma f_pEx_a : f 4 pEx (1 / 10) 1 1 4 (3 / 10) = 143930793340889 / 150568000000000 := by
  simp only [f, f1, g_pEx, gd_pEx]
  norm_num

lemma f_pEx_b : f 4 pEx (1 / 10) 1 1 4 (2 / 5) = 1904391161 / 1976562500 := by
  simp only [f, f1, g_pEx, gd_pEx]
  norm_num

lemma f_pEx_c : f 4 pEx (1 / 10) 1 1 4 (1 / 2) = 218874489 / 228659200 := by
  simp only [f, f1, g_pEx, gd_pEx]
  norm_num

end OMA.S_mo_182446

open OMA.S_mo_182446 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182446.main) := by
  intro h
  have hp : ∀ k, 0 ≤ pEx k ∧ pEx k ≤ 1 := by
    intro k
    simp only [pEx]
    split_ifs <;> norm_num
  have hsum : ∑ k ∈ Finset.range (4 + 1), pEx k = 1 := by
    simp [pEx, Finset.sum_range_succ]
    norm_num
  have hc := h 4 pEx (1 / 10) 1 1 4 hp hsum (by simp [pEx]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx : (3 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hy : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hmid := hc.2 hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at hmid
  have e : (1 / 2 : ℝ) * (3 / 10) + 1 / 2 * (1 / 2) = 2 / 5 := by norm_num
  rw [e, f_pEx_a, f_pEx_b, f_pEx_c] at hmid
  norm_num at hmid

import OMAStatements.S_mo_225024
import Mathlib
open OMA.S_mo_225024
private lemma movePt (a x y d : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hn : x^2 ≠ a) (h : cubic a x = d*y^2) : ∃ u v : ℚ, v ≠ 0 ∧ cubic (-4*a) u = d*v^2 := by
  refine ⟨x+a/x, y*((x^2-a)/x^2), mul_ne_zero hy (div_ne_zero (sub_ne_zero.mpr hn) (pow_ne_zero _ hx)), ?_⟩
  unfold cubic at *
  field_simp
  linear_combination (x^2-a)^2 * h
private lemma eqs : specs 2 = specs (-8) := by
  ext d
  constructor <;> rintro ⟨hd,hs | ⟨x,y,hy,h⟩⟩
  · exact ⟨hd,Or.inl hs⟩
  · have hx : x ≠ 0 := by rintro rfl; simp [cubic,hd,hy] at h
    have hn : x^2 ≠ 2 := by
      intro he
      have hi := irrational_sqrt_two
      apply hi ⟨|x|, ?_⟩
      have he' : (x:ℝ)^2 = 2 := by exact_mod_cast he
      rw [← he', Real.sqrt_sq_eq_abs]; norm_cast
    exact ⟨hd,Or.inr (by convert movePt 2 x y d hx hy hn h using 1 <;> norm_num)⟩
  · exact ⟨hd,Or.inl hs⟩
  · have hx : x ≠ 0 := by rintro rfl; simp [cubic,hd,hy] at h
    obtain ⟨u,v,hv,H⟩ := movePt (-8) x y d hx hy (by nlinarith [sq_nonneg x]) h
    refine ⟨hd,Or.inr ⟨u/4,v/8,div_ne_zero hv (by norm_num),?_⟩⟩
    unfold cubic at *
    linear_combination H/64

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225024.main) := by
  intro h
  obtain ⟨p,q,r,s,hd,H⟩ := h 2 (-8) (by norm_num) (by norm_num) eqs
  have det : (p:ℝ)*s-q*r ≠ 0 := by exact_mod_cast hd
  have lines (x z : ℝ) (hz : branch 2 x z = 0) : x = 0 ∨ z = 0 := by
    unfold branch at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact mul_eq_zero.mp h
    · left; nlinarith [sq_nonneg z, sq_nonneg x]
  have h1 := lines _ _ ((H 1 0).mp (by norm_num [branch]))
  have h2 := lines _ _ ((H 0 1).mp (by norm_num [branch]))
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)
  have h3 := lines _ _ ((H (Real.sqrt 8) 1).mp (by simp [branch,hh]))
  simp only [mul_one,mul_zero,zero_add,add_zero] at h1 h2 h3
  rcases h1 with hp|hr <;> rcases h2 with hq|hs <;> rcases h3 with h|h <;> simp_all <;> nlinarith

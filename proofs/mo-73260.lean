import OMAStatements.S_mo_73260
import Mathlib

-- Proof: a vanishing row combination a + b t^m1 + c t^m2 would have three distinct positive
-- roots; Rolle gives two positive roots y1 < y2 of the derivative, so b m1 + c m2 y^(m2-m1) = 0
-- at both, forcing c = 0, then b = 0, then a = 0.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_73260
open OMA.S_mo_73260
/-- Rolle step: a nonzero derivative-root forces `b * m1 + c * m2 * y ^ (m2 - m1) = 0`. -/
lemma deriv_root (m1 m2 : ℕ) (h1 : 0 < m1) (h12 : m1 < m2) (b c y : ℝ) (hy : 0 < y)
    (h : b * (m1 * y ^ (m1 - 1)) + c * (m2 * y ^ (m2 - 1)) = 0) :
    b * m1 + c * m2 * y ^ (m2 - m1) = 0 := by
  have hsplit : y ^ (m2 - 1) = y ^ (m1 - 1) * y ^ (m2 - m1) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit] at h
  have hne : y ^ (m1 - 1) ≠ 0 := pow_ne_zero _ hy.ne'
  have : y ^ (m1 - 1) * (b * m1 + c * m2 * y ^ (m2 - m1)) = 0 := by
    rw [← h]; ring
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hne
  · exact h'

lemma key (m1 m2 : ℕ) (h1 : 0 < m1) (h12 : m1 < m2) (a b c p q r : ℝ) (hp : 0 < p)
    (hpq : p < q) (hqr : q < r)
    (hfp : a + b * p ^ m1 + c * p ^ m2 = 0) (hfq : a + b * q ^ m1 + c * q ^ m2 = 0)
    (hfr : a + b * r ^ m1 + c * r ^ m2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  set f : ℝ → ℝ := fun t => a + b * t ^ m1 + c * t ^ m2 with hfdef
  set f' : ℝ → ℝ := fun t => b * (m1 * t ^ (m1 - 1)) + c * (m2 * t ^ (m2 - 1)) with hf'def
  have hd : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    have := (((hasDerivAt_pow m1 t).const_mul b).const_add a).add
      ((hasDerivAt_pow m2 t).const_mul c)
    exact this
  have hcont : Continuous f := by
    simp only [hfdef]; fun_prop
  obtain ⟨y1, hy1, hy1z⟩ := exists_hasDerivAt_eq_zero hpq hcont.continuousOn
    (by simp only [hfdef]; rw [hfp, hfq]) (fun t _ => hd t)
  obtain ⟨y2, hy2, hy2z⟩ := exists_hasDerivAt_eq_zero hqr hcont.continuousOn
    (by simp only [hfdef]; rw [hfq, hfr]) (fun t _ => hd t)
  have hy1p : 0 < y1 := lt_trans hp hy1.1
  have hy12 : y1 < y2 := lt_trans hy1.2 hy2.1
  have e1 := deriv_root m1 m2 h1 h12 b c y1 hy1p hy1z
  have e2 := deriv_root m1 m2 h1 h12 b c y2 (lt_trans hy1p hy12) hy2z
  have hpow : y1 ^ (m2 - m1) < y2 ^ (m2 - m1) :=
    pow_lt_pow_left₀ hy12 hy1p.le (by omega)
  have hm2 : (0 : ℝ) < m2 := by exact_mod_cast (lt_trans h1 h12)
  have hm1 : (0 : ℝ) < m1 := by exact_mod_cast h1
  have hc : c = 0 := by
    have : c * m2 * (y2 ^ (m2 - m1) - y1 ^ (m2 - m1)) = 0 := by linear_combination e2 - e1
    rcases mul_eq_zero.mp this with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact h''
      · exact absurd h'' hm2.ne'
    · exact absurd h' (by linarith)
  have hb : b = 0 := by
    rw [hc] at e1
    have : b * m1 = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · exact absurd h' hm1.ne'
  refine ⟨?_, hb, hc⟩
  rw [hb, hc] at hfp
  linarith

theorem solution : ∀ (m₁ m₂ : ℕ), 0 < m₁ → m₁ < m₂ → ∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) →
    Function.Injective x →
      (Matrix.of fun i j : Fin 3 => x j ^ (![0, m₁, m₂] i)).det ≠ 0 := by
  intro m1 m2 h1 h12 x hpos hinj hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hf : ∀ j, v 0 + v 1 * x j ^ m1 + v 2 * x j ^ m2 = 0 := by
    intro j
    have := congrFun hv j
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have h01 : x 0 ≠ x 1 := fun h => by have := hinj h; simp at this
  have h12' : x 1 ≠ x 2 := fun h => by have := hinj h; simp at this
  have h02 : x 0 ≠ x 2 := fun h => by have := hinj h; simp at this
  have hall : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
    rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h12' with b | b <;>
      rcases lt_or_gt_of_ne h02 with c | c
    · exact key m1 m2 h1 h12 _ _ _ _ _ _ (hpos 0) a b (hf 0) (hf 1) (hf 2)
    · exact absurd (lt_trans a b) (not_lt.mpr c.le)
    · exact key m1 m2 h1 h12 _ _ _ _ _ _ (hpos 0) c b (hf 0) (hf 2) (hf 1)
    · exact key m1 m2 h1 h12 _ _ _ _ _ _ (hpos 2) c a (hf 2) (hf 0) (hf 1)
    · exact key m1 m2 h1 h12 _ _ _ _ _ _ (hpos 1) a c (hf 1) (hf 0) (hf 2)
    · exact key m1 m2 h1 h12 _ _ _ _ _ _ (hpos 1) b c (hf 1) (hf 2) (hf 0)
    · exact absurd (lt_trans b a) (not_lt.mpr c.le)
    · exact key m1 m2 h1 h12 _ _ _ _ _ _ (hpos 2) b a (hf 2) (hf 1) (hf 0)
  apply hv0
  ext i
  fin_cases i
  · exact hall.1
  · exact hall.2.1
  · exact hall.2.2

end OMA.P_mo_73260

theorem OMA.solution : type_of% @OMA.S_mo_73260.main := OMA.P_mo_73260.solution

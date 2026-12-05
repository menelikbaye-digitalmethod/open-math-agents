import OMAStatements.S_mo_141185
import Mathlib

open OMA.S_mo_141185

namespace OMA.P_mo_141185

/-- Termwise differentiation: on `|z| < 1` the dilogarithm has derivative `∑ z ^ k / (k + 1)`. -/
theorem li2_hasDerivAt (z : ℝ) (hz : |z| < 1) :
    HasDerivAt Li2 (∑' k : ℕ, z ^ k / ((k : ℝ) + 1)) z := by
  set r := (|z| + 1) / 2 with hr
  have r1 : r < 1 := by rw [hr]; linarith
  have zr : |z| < r := by rw [hr]; linarith
  have r0 : 0 < r := lt_of_le_of_lt (abs_nonneg z) zr
  have key := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r)
    (g := fun (k : ℕ) (y : ℝ) => y ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
    (g' := fun (k : ℕ) (y : ℝ) => y ^ k / ((k : ℝ) + 1)) (u := fun k : ℕ => r ^ k)
    (y₀ := 0) (y := z)
    (summable_geometric_of_lt_one r0.le r1) isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => by
      have := (hasDerivAt_pow (k + 1) y).div_const (((k : ℝ) + 1) ^ 2)
      refine this.congr_deriv ?_
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp)
    (fun k y hy => by
      have hy' : |y| < r := abs_lt.mpr ⟨hy.1, hy.2⟩
      rw [Real.norm_eq_abs, abs_div, abs_pow]
      have h1 : (1 : ℝ) ≤ |(k : ℝ) + 1| := by
        rw [abs_of_pos (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      calc |y| ^ k / |(k : ℝ) + 1| ≤ |y| ^ k := div_le_self (by positivity) h1
        _ ≤ r ^ k := pow_le_pow_left₀ (abs_nonneg y) hy'.le k)
    (by simp [r0]) (by simp) (abs_lt.mp zr)
  exact key

theorem tsum_eq_log (z : ℝ) (hz : |z| < 1) (h0 : z ≠ 0) :
    ∑' k : ℕ, z ^ k / ((k : ℝ) + 1) = -Real.log (1 - z) / z := by
  have := (Real.hasSum_pow_div_log_of_abs_lt_one hz).div_const z
  have h2 : (fun k : ℕ => z ^ k / ((k : ℝ) + 1)) = fun i : ℕ => z ^ (i + 1) / ((i : ℝ) + 1) / z := by
    funext k; field_simp; ring
  rw [h2]
  exact this.tsum_eq

theorem li2_deriv (z : ℝ) (hz : |z| < 1) (h0 : z ≠ 0) :
    HasDerivAt Li2 (-Real.log (1 - z) / z) z := by
  rw [← tsum_eq_log z hz h0]; exact li2_hasDerivAt z hz

theorem li2_zero : Li2 0 = 0 := by simp [Li2]

/-- The ladder as a function of `a = 1 / x`. -/
noncomputable def F (a : ℝ) : ℝ :=
  Li2 ((2 * a - 1) ^ 2) - 4 * Li2 (2 * a - 1) + 4 * Li2 (2 - 1 / a) - Li2 ((2 * a - 1) / a ^ 2)

theorem args (a : ℝ) (h1 : 1 / 2 ≤ a) (h2 : a < 1) :
    |(2 * a - 1) ^ 2| < 1 ∧ |2 * a - 1| < 1 ∧ |2 - 1 / a| < 1 ∧ |(2 * a - 1) / a ^ 2| < 1 := by
  have ha : 0 < a := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]; nlinarith
  · rw [abs_lt]; constructor <;> linarith
  · have i1 : 1 / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith
    have i2 : 1 < 1 / a := by rw [lt_div_iff₀ ha]; linarith
    rw [abs_lt]; constructor <;> linarith
  · rw [abs_div, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * a - 1), abs_of_pos (by positivity),
      div_lt_one (by positivity)]
    nlinarith [sq_nonneg (a - 1), mul_pos (sub_pos.2 h2) (sub_pos.2 h2)]

theorem F_cont (a : ℝ) (h1 : 1 / 2 ≤ a) (h2 : a < 1) : ContinuousAt F a := by
  have ha : a ≠ 0 := by intro h; linarith
  obtain ⟨c1, c2, c3, c4⟩ := args a h1 h2
  have L : ∀ z : ℝ, |z| < 1 → ContinuousAt Li2 z := fun z hz =>
    (li2_hasDerivAt z hz).continuousAt
  unfold F
  have g3 : ContinuousAt (fun a : ℝ => 2 - 1 / a) a := by fun_prop (disch := exact ha)
  have g4 : ContinuousAt (fun a : ℝ => (2 * a - 1) / a ^ 2) a := by
    fun_prop (disch := exact pow_ne_zero 2 ha)
  have g1 : ContinuousAt (fun a : ℝ => (2 * a - 1) ^ 2) a := by fun_prop
  have g2 : ContinuousAt (fun a : ℝ => 2 * a - 1) a := by fun_prop
  exact ((((L _ c1).comp (f := fun a : ℝ => (2 * a - 1) ^ 2) g1).sub
    (((L _ c2).comp (f := fun a : ℝ => 2 * a - 1) g2).const_mul 4)).add
    (((L _ c3).comp (f := fun a : ℝ => 2 - 1 / a) g3).const_mul 4)).sub
    ((L _ c4).comp (f := fun a : ℝ => (2 * a - 1) / a ^ 2) g4)

theorem F_deriv (a : ℝ) (h1 : 1 / 2 < a) (h2 : a < 1) : HasDerivAt F 0 a := by
  have ha : 0 < a := by linarith
  have ha' : a ≠ 0 := ha.ne'
  have hb : 0 < 2 * a - 1 := by linarith
  have hc : 0 < 1 - a := by linarith
  obtain ⟨c1, c2, c3, c4⟩ := args a h1.le h2
  have n1 : (2 * a - 1) ^ 2 ≠ 0 := by positivity
  have n2 : 2 * a - 1 ≠ 0 := hb.ne'
  have n3 : 2 - 1 / a ≠ 0 := by
    rw [sub_ne_zero]; intro h; rw [eq_div_iff ha'] at h; linarith
  have n4 : (2 * a - 1) / a ^ 2 ≠ 0 := by positivity
  have hg2 : HasDerivAt (fun a : ℝ => 2 * a - 1) 2 a := by
    simpa using ((hasDerivAt_id a).const_mul (2 : ℝ)).sub_const 1
  have hg1 : HasDerivAt (fun a : ℝ => (2 * a - 1) ^ 2) (2 * (2 * a - 1) * 2) a := by
    have := hg2.pow 2
    exact this.congr_deriv (by push_cast; ring)
  have hsq : HasDerivAt (fun a : ℝ => a ^ 2) (2 * a) a := by simpa using hasDerivAt_pow 2 a
  have hg4 : HasDerivAt (fun a : ℝ => (2 * a - 1) / a ^ 2)
      ((2 * a ^ 2 - (2 * a - 1) * (2 * a)) / (a ^ 2) ^ 2) a := hg2.div hsq (pow_ne_zero 2 ha')
  have hg3 : HasDerivAt (fun a : ℝ => 2 - 1 / a) (1 / a ^ 2) a := by
    have := (hasDerivAt_inv ha').const_sub 2
    simpa [one_div] using this
  have d1 := HasDerivAt.comp a (h₂ := Li2) (h := fun a : ℝ => (2 * a - 1) ^ 2) (li2_deriv _ c1 n1) hg1
  have d2 := HasDerivAt.comp a (h₂ := Li2) (h := fun a : ℝ => 2 * a - 1) (li2_deriv _ c2 n2) hg2
  have d3 := HasDerivAt.comp a (h₂ := Li2) (h := fun a : ℝ => 2 - 1 / a) (li2_deriv _ c3 n3) hg3
  have d4 := HasDerivAt.comp a (h₂ := Li2) (h := fun a : ℝ => (2 * a - 1) / a ^ 2)
    (li2_deriv _ c4 n4) hg4
  have D := ((d1.sub (d2.const_mul 4)).add (d3.const_mul 4)).sub d4
  refine HasDerivAt.congr_deriv D ?_
  · have l1 : Real.log (1 - (2 * a - 1) ^ 2) = 2 * Real.log 2 + Real.log a + Real.log (1 - a) := by
      rw [show 1 - (2 * a - 1) ^ 2 = 2 * 2 * a * (1 - a) by ring, Real.log_mul (by positivity)
        hc.ne', Real.log_mul (by positivity) ha', Real.log_mul (by norm_num) (by norm_num)]
      ring
    have l2 : Real.log (1 - (2 * a - 1)) = Real.log 2 + Real.log (1 - a) := by
      rw [show 1 - (2 * a - 1) = 2 * (1 - a) by ring, Real.log_mul (by norm_num) hc.ne']
    have l3 : Real.log (1 - (2 - 1 / a)) = Real.log (1 - a) - Real.log a := by
      rw [show 1 - (2 - 1 / a) = (1 - a) / a by field_simp; ring, Real.log_div hc.ne' ha']
    have l4 : Real.log (1 - (2 * a - 1) / a ^ 2) = 2 * Real.log (1 - a) - 2 * Real.log a := by
      rw [show 1 - (2 * a - 1) / a ^ 2 = (1 - a) ^ 2 / a ^ 2 by field_simp; ring,
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [l1, l2, l3, l4]
    field_simp
    ring

theorem F_zero (a : ℝ) (h1 : 1 / 2 < a) (h2 : a < 1) : F a = 0 := by
  have F0 : F (1 / 2) = 0 := by
    unfold F; norm_num [li2_zero]
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ => (0 : ℝ)) h1
    (fun x hx => (F_cont x hx.1 (lt_of_le_of_lt hx.2 h2)).continuousWithinAt)
    (fun x hx => F_deriv x hx.1 (lt_trans hx.2 h2))
  have : F a - F (1 / 2) = 0 := by
    have hne : a - 1 / 2 ≠ 0 := by intro h; linarith
    exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
  linarith

end OMA.P_mo_141185

open OMA.P_mo_141185 in
theorem OMA.solution : type_of% @OMA.S_mo_141185.main := by
  intro n hn x hx1 hx2 h
  set a := 1 / x with ha
  have hx0 : x ≠ 0 := by linarith
  have hax : a * x = 1 := by rw [ha]; field_simp
  have a1 : 1 / 2 < a := by rw [ha]; rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have a2 : a < 1 := by rw [ha, div_lt_one (by linarith)]; exact hx1
  have a0 : a ≠ 0 := by intro h0; linarith
  have key : a ^ (n + 1) = 2 * a - 1 := by
    calc a ^ (n + 1) = a ^ (n + 1) * (x ^ n * (2 - x)) := by rw [h, mul_one]
      _ = a * (a * x) ^ n * (2 - x) := by ring
      _ = 2 * a - 1 := by rw [hax, one_pow]; linear_combination -hax
  have e1 : 1 / x ^ (2 * n + 2) = (2 * a - 1) ^ 2 := by
    rw [← key, ← pow_mul, ha, one_div_pow]; ring_nf
  have e2 : 1 / x ^ (n + 1) = 2 * a - 1 := by rw [← key, ha, one_div_pow]
  have e3 : 1 / x ^ n = 2 - 1 / a := by
    rw [← one_div_pow, ← ha]
    field_simp
    linear_combination key
  have e4 : 1 / x ^ (n - 1) = (2 * a - 1) / a ^ 2 := by
    rw [← one_div_pow, ← ha, eq_div_iff (pow_ne_zero 2 a0), ← key, ← pow_add]
    congr 1
    omega
  rw [e1, e2, e3, e4]
  exact F_zero a a1 a2

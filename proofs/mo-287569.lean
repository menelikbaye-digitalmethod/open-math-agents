import OMAStatements.S_mo_287569

open Filter Set MeasureTheory Asymptotics
open scoped Topology

namespace OMA.P287569

noncomputable def F (x : ℝ) : ℝ :=
  Real.exp (-1 * x) - 3 * Real.exp (-2 * x) + 2 * Real.exp (-4 * x)

noncomputable def K (x : ℝ) : ℝ :=
  Real.exp (-x) * (1 - Real.exp (-x)) / ((1 + Real.exp (-x)) * (1 + Real.exp (-x) ^ 2))

lemma geo (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => r ^ (n + 1)) (r / (1 - r)) := by
  have := (hasSum_geometric_of_lt_one h0 h1).mul_left r
  rw [div_eq_mul_inv]
  have e : (fun n : ℕ => r ^ (n + 1)) = fun i => r * r ^ i := by funext n; ring
  rw [e]
  exact this

lemma term (a : ℝ) (c : ℕ) (ha : a = c) (n : ℕ) (x : ℝ) :
    Real.exp (-a * (((n : ℝ) + 1) * x)) = (Real.exp (-x) ^ c) ^ (n + 1) := by
  rw [← pow_mul, ← Real.exp_nat_mul, ha]
  congr 1
  push_cast
  ring

lemma hsum (x : ℝ) (hx : 0 < x) :
    HasSum (fun n : ℕ => F (((n : ℝ) + 1) * x)) (K x) := by
  set u := Real.exp (-x) with hu
  have u0 : 0 < u := Real.exp_pos _
  have u1 : u < 1 := by rw [hu]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have e1 := geo (u ^ 1) (by positivity) (by simpa using u1)
  have e2 := geo (u ^ 2) (by positivity) (pow_lt_one₀ u0.le u1 (by norm_num))
  have e4 := geo (u ^ 4) (by positivity) (pow_lt_one₀ u0.le u1 (by norm_num))
  have hs := (e1.sub (e2.mul_left 3)).add (e4.mul_left 2)
  have hK : K x = u ^ 1 / (1 - u ^ 1) - 3 * (u ^ 2 / (1 - u ^ 2)) + 2 * (u ^ 4 / (1 - u ^ 4)) := by
    unfold K
    rw [← hu]
    have a1 : (1 - u) ≠ 0 := by linarith
    have a2 : (1 - u ^ 2) ≠ 0 := by nlinarith
    have a4 : (1 - u ^ 4) ≠ 0 := by
      have : u ^ 4 < 1 := pow_lt_one₀ u0.le u1 (by norm_num)
      linarith
    have b1 : (1 + u) ≠ 0 := by linarith
    have b2 : (1 + u ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  have hfun : (fun n : ℕ => F (((n : ℝ) + 1) * x)) =
      fun n => ((u ^ 1) ^ (n + 1) - 3 * (u ^ 2) ^ (n + 1)) + 2 * (u ^ 4) ^ (n + 1) := by
    funext n
    unfold F
    rw [term 1 1 (by norm_num), term 2 2 (by norm_num), term 4 4 (by norm_num)]
  rw [hfun, hK]
  exact hs

lemma K_pos (x : ℝ) (hx : 0 < x) : 0 < K x := by
  unfold K
  have u0 : 0 < Real.exp (-x) := Real.exp_pos _
  have u1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have : 0 < 1 - Real.exp (-x) := by linarith
  positivity

lemma K_le (x : ℝ) (hx : 0 < x) : K x ≤ Real.exp (-1 * x) := by
  unfold K
  have u0 : 0 < Real.exp (-x) := Real.exp_pos _
  have u1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [div_le_iff₀ (by positivity), show -1 * x = -x by ring]
  nlinarith [mul_pos u0 u0, mul_pos (mul_pos u0 u0) u0]

lemma K_cont : Continuous K := by
  unfold K
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  intro x
  have u0 : 0 < Real.exp (-x) := Real.exp_pos _
  positivity

lemma K_int : IntegrableOn K (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 one_pos).mono' K_cont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (K_pos x hx)]
  simpa using K_le x hx

lemma hA (m : ℕ) : F =O[atTop] (fun x : ℝ => x ^ (-(m : ℝ))) := by
  have h1 := (isLittleO_exp_neg_mul_rpow_atTop (one_pos : (0:ℝ) < 1) (-(m : ℝ))).isBigO
  have h2 := (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0:ℝ) < 2) (-(m : ℝ))).isBigO
  have h4 := (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0:ℝ) < 4) (-(m : ℝ))).isBigO
  have := (h1.sub (h2.const_mul_left 3)).add (h4.const_mul_left 2)
  exact this

lemma hB : ∃ a : ℝ, 0 < a ∧ F =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ a) := by
  refine ⟨1, one_pos, IsBigO.of_bound 3 ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx]
  unfold F
  set u := Real.exp (-x) with hu
  have u0 : 0 < u := Real.exp_pos _
  have u1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx1 : 1 - x ≤ u := by have := Real.add_one_le_exp (-x); linarith
  have e1 : Real.exp (-1 * x) = u := by rw [hu]; congr 1; ring
  have e2 : Real.exp (-2 * x) = u ^ 2 := by
    rw [hu, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e4 : Real.exp (-4 * x) = u ^ 4 := by
    rw [hu, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e1, e2, e4]
  have key : u - 3 * u ^ 2 + 2 * u ^ 4 = (1 - u) * (u * (1 - 2 * u - 2 * u ^ 2)) := by ring
  rw [key, abs_mul, abs_of_pos (by linarith : 0 < 1 - u)]
  have hb : |u * (1 - 2 * u - 2 * u ^ 2)| ≤ 3 := by
    rw [abs_le]; constructor <;> nlinarith [mul_pos u0 u0, mul_pos (mul_pos u0 u0) u0]
  have h1u : 0 ≤ 1 - u := by linarith
  calc (1 - u) * |u * (1 - 2 * u - 2 * u ^ 2)| ≤ (1 - u) * 3 := by gcongr
    _ ≤ 3 * x := by linarith

lemma hC : IntegrableOn F (Ioi 0) := by
  have h1 := exp_neg_integrableOn_Ioi 0 (one_pos : (0:ℝ) < 1)
  have h2 := exp_neg_integrableOn_Ioi 0 (by norm_num : (0:ℝ) < 2)
  have h4 := exp_neg_integrableOn_Ioi 0 (by norm_num : (0:ℝ) < 4)
  exact (h1.sub (h2.const_mul 3)).add (h4.const_mul 2)

lemma hD : (∫ x in Ioi 0, F x) = 0 := by
  have h1 := exp_neg_integrableOn_Ioi 0 (one_pos : (0:ℝ) < 1)
  have h2 := exp_neg_integrableOn_Ioi 0 (by norm_num : (0:ℝ) < 2)
  have h4 := exp_neg_integrableOn_Ioi 0 (by norm_num : (0:ℝ) < 4)
  unfold F
  rw [integral_add (f := fun x => Real.exp (-1 * x) - 3 * Real.exp (-2 * x))
    (g := fun x => 2 * Real.exp (-4 * x)) (h1.sub (h2.const_mul 3)) (h4.const_mul 2),
    integral_sub (f := fun x => Real.exp (-1 * x)) (g := fun x => 3 * Real.exp (-2 * x))
      h1 (h2.const_mul 3),
    integral_const_mul, integral_const_mul]
  rw [integral_exp_mul_Ioi (by norm_num) 0, integral_exp_mul_Ioi (by norm_num) 0,
    integral_exp_mul_Ioi (by norm_num) 0]
  norm_num

end OMA.P287569

open OMA.P287569 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287569.main) := by
  intro h
  obtain ⟨h1, h2⟩ := h F hA hB hC hD
  rw [h2] at h1
  have e : (∫ x in Ioi (0:ℝ), ∑' n : ℕ, F (((n : ℝ) + 1) * x)) = ∫ x in Ioi (0:ℝ), K x :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => (hsum x hx).tsum_eq)
  rw [e] at h1
  have hpos : 0 < ∫ x in Ioi (0:ℝ), K x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ K_int]
    · have : Function.support K ∩ Ioi 0 = Ioi 0 := by
        ext x
        simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
        exact ⟨fun h => h.2, fun h => ⟨(K_pos x h).ne', h⟩⟩
      rw [this]
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (K_pos x hx).le
  linarith

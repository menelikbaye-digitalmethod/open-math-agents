import OMAStatements.S_mo_245041
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

namespace OMA.S_mo_245041

private lemma B_eq (x y b s : ℝ) :
    B x y b s =
      (2 * (x + s) - Real.sqrt ((x + s) ^ 2 + (s ^ 2 + (y + b * s) ^ 2))) *
        Real.sqrt ((x + s) + Real.sqrt ((x + s) ^ 2 + (s ^ 2 + (y + b * s) ^ 2))) := by
  unfold B M
  rw [Real.sq_sqrt (by positivity)]

private lemma continuous_B (x y b : ℝ) : Continuous (B x y b) := by
  have h : B x y b = fun s =>
      (2 * (x + s) - Real.sqrt ((x + s) ^ 2 + (s ^ 2 + (y + b * s) ^ 2))) *
        Real.sqrt ((x + s) + Real.sqrt ((x + s) ^ 2 + (s ^ 2 + (y + b * s) ^ 2))) := by
    ext s
    exact B_eq x y b s
  rw [h]
  fun_prop

private lemma rad_pos (x y b s : ℝ) (hs : s ≠ 0) :
    0 < (x + s) ^ 2 + (s ^ 2 + (y + b * s) ^ 2) := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  positivity

private lemma add_sqrt_pos (x y b s : ℝ) (hs : s ≠ 0) :
    0 < (x + s) + Real.sqrt ((x + s) ^ 2 + (s ^ 2 + (y + b * s) ^ 2)) := by
  have hq : 0 < s ^ 2 + (y + b * s) ^ 2 := by
    have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    positivity
  have hlt : (x + s) ^ 2 < (x + s) ^ 2 + (s ^ 2 + (y + b * s) ^ 2) := by linarith
  have h1 : |x + s| < Real.sqrt ((x + s) ^ 2 + (s ^ 2 + (y + b * s) ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have h2 : -(x + s) ≤ |x + s| := neg_le_abs (x + s)
  linarith

private lemma sub_sqrt_pos (x y b s : ℝ) (hs : s ≠ 0) :
    0 < Real.sqrt ((x + s) ^ 2 + (s ^ 2 + (y + b * s) ^ 2)) - (x + s) := by
  have hq : 0 < s ^ 2 + (y + b * s) ^ 2 := by
    have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    positivity
  have hlt : (x + s) ^ 2 < (x + s) ^ 2 + (s ^ 2 + (y + b * s) ^ 2) := by linarith
  have h1 : |x + s| < Real.sqrt ((x + s) ^ 2 + (s ^ 2 + (y + b * s) ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have h2 : x + s ≤ |x + s| := le_abs_self (x + s)
  linarith

private lemma hasDerivAt_sqrt_pos {a : ℝ} (ha : 0 < a) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt a)) a := by
  have h : Real.sqrt = fun x => x ^ ((1 : ℝ) / 2) := by
    ext x
    exact Real.sqrt_eq_rpow x
  rw [h]
  have h1 := Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl (ne_of_gt ha))
  refine h1.congr_deriv ?_
  have hpow : a ^ ((1 : ℝ) / 2 - 1) = (a ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg (le_of_lt ha)]
    norm_num
  rw [hpow]
  ring

private lemma deriv_alg_id (x y b s r u : ℝ) (hr : r ≠ 0) (hu : u ≠ 0) (hu_sq : u ^ 2 = x + s + r) :
    (2 * 1 - 1 / (2 * r) * (2 * (x + s) + (2 * s + 2 * (y + b * s) * b))) * u +
      (2 * (x + s) - r) *
        (1 / (2 * u) * (1 + 1 / (2 * r) * (2 * (x + s) + (2 * s + 2 * (y + b * s) * b)))) =
      3 / 2 * (r + x - b * y - b ^ 2 * s) / u := by
  field_simp [hr, hu]
  rw [hu_sq]
  ring

private lemma hasDerivAt_B (x y b s : ℝ) (hs : s ≠ 0) :
    HasDerivAt (B x y b)
      (3 / 2 * (Real.sqrt ((x + s) ^ 2 + (s ^ 2 + (y + b * s) ^ 2)) + x - b * y - b ^ 2 * s) /
        Real.sqrt ((x + s) + Real.sqrt ((x + s) ^ 2 + (s ^ 2 + (y + b * s) ^ 2)))) s := by
  have hEq : B x y b = fun t =>
      (2 * (x + t) - Real.sqrt ((x + t) ^ 2 + (t ^ 2 + (y + b * t) ^ 2))) *
        Real.sqrt ((x + t) + Real.sqrt ((x + t) ^ 2 + (t ^ 2 + (y + b * t) ^ 2))) := by
    ext t
    exact B_eq x y b t
  rw [hEq]
  set g : ℝ → ℝ := fun t => (x + t) ^ 2 + (t ^ 2 + (y + b * t) ^ 2)
  have hg_pos : 0 < g s := rad_pos x y b s hs
  have hr_pos : 0 < Real.sqrt (g s) := Real.sqrt_pos.mpr hg_pos
  have ha_pos : 0 < (x + s) + Real.sqrt (g s) := add_sqrt_pos x y b s hs
  have hu_pos : 0 < Real.sqrt ((x + s) + Real.sqrt (g s)) := Real.sqrt_pos.mpr ha_pos
  have hxp : HasDerivAt (fun t => x + t) 1 s := by
    simpa using (hasDerivAt_id s).const_add x
  have hyb : HasDerivAt (fun t => y + b * t) b s := by
    have hbt : HasDerivAt (fun t => b * t) b s := by
      simpa using (hasDerivAt_id s).const_mul b
    simpa using hbt.const_add y
  have hg : HasDerivAt g (2 * (x + s) + (2 * s + 2 * (y + b * s) * b)) s := by
    have h1 : HasDerivAt (fun t => (x + t) ^ 2) (2 * (x + s)) s := by
      simpa using hxp.fun_pow 2
    have h2 : HasDerivAt (fun t => t ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_id s).fun_pow 2
    have h3 : HasDerivAt (fun t => (y + b * t) ^ 2) (2 * (y + b * s) * b) s := by
      simpa using hyb.fun_pow 2
    exact h1.fun_add (h2.fun_add h3)
  have hr : HasDerivAt (fun t => Real.sqrt (g t))
      (1 / (2 * Real.sqrt (g s)) * (2 * (x + s) + (2 * s + 2 * (y + b * s) * b))) s :=
    (hasDerivAt_sqrt_pos hg_pos).comp s hg
  have h1 : HasDerivAt (fun t => 2 * (x + t) - Real.sqrt (g t))
      (2 * 1 - 1 / (2 * Real.sqrt (g s)) * (2 * (x + s) + (2 * s + 2 * (y + b * s) * b))) s :=
    (hxp.const_mul 2).fun_sub hr
  have ha : HasDerivAt (fun t => (x + t) + Real.sqrt (g t))
      (1 + 1 / (2 * Real.sqrt (g s)) * (2 * (x + s) + (2 * s + 2 * (y + b * s) * b))) s :=
    hxp.fun_add hr
  have h2 : HasDerivAt (fun t => Real.sqrt ((x + t) + Real.sqrt (g t)))
      (1 / (2 * Real.sqrt ((x + s) + Real.sqrt (g s))) *
        (1 + 1 / (2 * Real.sqrt (g s)) * (2 * (x + s) + (2 * s + 2 * (y + b * s) * b)))) s :=
    (hasDerivAt_sqrt_pos ha_pos).comp s ha
  exact (h1.fun_mul h2).congr_deriv
    (deriv_alg_id x y b s (Real.sqrt (g s)) (Real.sqrt ((x + s) + Real.sqrt (g s)))
      (ne_of_gt hr_pos) (ne_of_gt hu_pos) (Real.sq_sqrt (le_of_lt ha_pos)))

private lemma deriv_pair_nonpos_alg (x y b t r1 r2 u1 u2 v1 v2 : ℝ)
    (ht : 0 < t) (hu1_pos : 0 < u1) (hu2_pos : 0 < u2) (hv1_pos : 0 < v1) (hv2_pos : 0 < v2)
    (hu1_sq : u1 ^ 2 = (x + t) + r1) (hu2_sq : u2 ^ 2 = (x + -t) + r2)
    (hv1_sq : v1 ^ 2 = r1 - (x + t)) (hv2_sq : v2 ^ 2 = r2 - (x + -t))
    (hr1_sq : r1 ^ 2 = (x + t) ^ 2 + (t ^ 2 + (y + b * t) ^ 2))
    (hr2_sq : r2 ^ 2 = (x + -t) ^ 2 + ((-t) ^ 2 + (y + b * -t) ^ 2)) :
    3 / 2 * (r1 + x - b * y - b ^ 2 * t) / u1 -
    3 / 2 * (r2 + x - b * y - b ^ 2 * -t) / u2 ≤ 0 := by
  have h4t : 4 * t = u1 ^ 2 - u2 ^ 2 - v1 ^ 2 + v2 ^ 2 := by
    linarith only [hu1_sq, hu2_sq, hv1_sq, hv2_sq]
  have hq1 : u1 ^ 2 * v1 ^ 2 = t ^ 2 + (y + b * t) ^ 2 := by
    have : u1 ^ 2 * v1 ^ 2 = r1 ^ 2 - (x + t) ^ 2 := by nlinarith only [hu1_sq, hv1_sq]
    linarith only [this, hr1_sq]
  have hq2 : u2 ^ 2 * v2 ^ 2 = t ^ 2 + (y - b * t) ^ 2 := by
    have : u2 ^ 2 * v2 ^ 2 = r2 ^ 2 - (x + -t) ^ 2 := by nlinarith only [hu2_sq, hv2_sq]
    have hneg : ((-t) ^ 2 + (y + b * -t) ^ 2) = t ^ 2 + (y - b * t) ^ 2 := by ring
    linarith only [this, hr2_sq, hneg]
  have huv1_pos : 0 < u1 * v1 := mul_pos hu1_pos hv1_pos
  have huv2_pos : 0 < u2 * v2 := mul_pos hu2_pos hv2_pos
  have huv1_ge : t ≤ u1 * v1 := by
    have hsq : t ^ 2 ≤ (u1 * v1) ^ 2 := by nlinarith only [hq1, sq_nonneg (y + b * t)]
    nlinarith only [hsq, ht, huv1_pos]
  have huv2_ge : t ≤ u2 * v2 := by
    have hsq : t ^ 2 ≤ (u2 * v2) ^ 2 := by nlinarith only [hq2, sq_nonneg (y - b * t)]
    nlinarith only [hsq, ht, huv2_pos]
  have hprod_ge : t ^ 2 ≤ u1 * v1 * (u2 * v2) := by
    have h1 : 0 ≤ (u1 * v1 - t) * (u2 * v2 - t) := mul_nonneg (by linarith only [huv1_ge]) (by linarith only [huv2_ge])
    nlinarith only [h1, ht, huv1_ge, huv2_ge]
  have hs1s2 : (y + b * t) * (y - b * t) ≤ u1 * v1 * (u2 * v2) - t ^ 2 := by
    have hdiff : (u1 * v1 * (u2 * v2) - t ^ 2) ^ 2 - ((y + b * t) * (y - b * t)) ^ 2 =
        t ^ 2 * (u1 * v1 - u2 * v2) ^ 2 := by
      have hsq1 : (y + b * t) ^ 2 = u1 ^ 2 * v1 ^ 2 - t ^ 2 := by linarith only [hq1]
      have hsq2 : (y - b * t) ^ 2 = u2 ^ 2 * v2 ^ 2 - t ^ 2 := by linarith only [hq2]
      calc
        (u1 * v1 * (u2 * v2) - t ^ 2) ^ 2 - ((y + b * t) * (y - b * t)) ^ 2
            = (u1 * v1 * (u2 * v2) - t ^ 2) ^ 2 - (y + b * t) ^ 2 * (y - b * t) ^ 2 := by ring
        _ = (u1 * v1 * (u2 * v2) - t ^ 2) ^ 2 -
              (u1 ^ 2 * v1 ^ 2 - t ^ 2) * (u2 ^ 2 * v2 ^ 2 - t ^ 2) := by rw [hsq1, hsq2]
        _ = t ^ 2 * (u1 * v1 - u2 * v2) ^ 2 := by ring
    have hnn : 0 ≤ t ^ 2 * (u1 * v1 - u2 * v2) ^ 2 := by positivity
    have hge : ((y + b * t) * (y - b * t)) ^ 2 ≤ (u1 * v1 * (u2 * v2) - t ^ 2) ^ 2 := by
      linarith only [hdiff, hnn]
    nlinarith only [hge, hprod_ge]
  have hlower : (u1 * v1 - u2 * v2) ^ 2 + 4 * t ^ 2 ≤ 4 * (t ^ 2 + b ^ 2 * t ^ 2) := by
    have hid : 4 * (t ^ 2 + b ^ 2 * t ^ 2) =
        u1 ^ 2 * v1 ^ 2 + u2 ^ 2 * v2 ^ 2 + 2 * t ^ 2 - 2 * ((y + b * t) * (y - b * t)) := by
      have hring : 4 * (t ^ 2 + b ^ 2 * t ^ 2) =
          (t ^ 2 + (y + b * t) ^ 2) + (t ^ 2 + (y - b * t) ^ 2) + 2 * t ^ 2 -
            2 * ((y + b * t) * (y - b * t)) := by ring
      linarith only [hring, hq1, hq2]
    nlinarith only [hid, hs1s2]
  have hsos : (u1 - u2) * (4 * t * u1 * u2 + u1 ^ 2 * v1 ^ 2 - u2 ^ 2 * v2 ^ 2) ≤
      ((u1 * v1 - u2 * v2) ^ 2 + 4 * t ^ 2) * (u1 + u2) := by
    have hid : 4 * (((u1 * v1 - u2 * v2) ^ 2 + 4 * t ^ 2) * (u1 + u2) -
        (u1 - u2) * (4 * t * u1 * u2 + u1 ^ 2 * v1 ^ 2 - u2 ^ 2 * v2 ^ 2)) =
        u1 * ((u1 - u2) ^ 2 - (v1 ^ 2 - v2 ^ 2)) ^ 2 +
        u2 * ((u1 - u2) ^ 2 + (v1 ^ 2 - v2 ^ 2)) ^ 2 +
        4 * u1 * u2 * (u1 + u2) * (v1 - v2) ^ 2 := by
      have ht_val : t = (u1 ^ 2 - u2 ^ 2 - v1 ^ 2 + v2 ^ 2) / 4 := by linarith only [h4t]
      rw [ht_val]
      ring
    have hnn : 0 ≤ u1 * ((u1 - u2) ^ 2 - (v1 ^ 2 - v2 ^ 2)) ^ 2 +
        u2 * ((u1 - u2) ^ 2 + (v1 ^ 2 - v2 ^ 2)) ^ 2 +
        4 * u1 * u2 * (u1 + u2) * (v1 - v2) ^ 2 := by
      positivity
    linarith only [hid, hnn]
  have hqdiff : u1 ^ 2 * v1 ^ 2 - u2 ^ 2 * v2 ^ 2 = 4 * b * y * t := by
    have hring : (t ^ 2 + (y + b * t) ^ 2) - (t ^ 2 + (y - b * t) ^ 2) = 4 * b * y * t := by ring
    linarith only [hring, hq1, hq2]
  have hmain4t : (u1 - u2) * (4 * t * u1 * u2 + 4 * b * y * t) ≤
      4 * (t ^ 2 + b ^ 2 * t ^ 2) * (u1 + u2) := by
    have hmul : ((u1 * v1 - u2 * v2) ^ 2 + 4 * t ^ 2) * (u1 + u2) ≤
        4 * (t ^ 2 + b ^ 2 * t ^ 2) * (u1 + u2) :=
      mul_le_mul_of_nonneg_right hlower (by linarith only [hu1_pos, hu2_pos])
    have heq : 4 * t * u1 * u2 + 4 * b * y * t =
        4 * t * u1 * u2 + u1 ^ 2 * v1 ^ 2 - u2 ^ 2 * v2 ^ 2 := by
      linarith only [hqdiff]
    rw [heq]
    linarith only [hsos, hmul]
  have hmain : (u1 - u2) * (u1 * u2 + b * y) ≤ (1 + b ^ 2) * t * (u1 + u2) := by
    have hfac : 4 * t * ((1 + b ^ 2) * t * (u1 + u2) - (u1 - u2) * (u1 * u2 + b * y)) =
        4 * (t ^ 2 + b ^ 2 * t ^ 2) * (u1 + u2) - (u1 - u2) * (4 * t * u1 * u2 + 4 * b * y * t) := by
      ring
    have hnn : 0 ≤ 4 * t * ((1 + b ^ 2) * t * (u1 + u2) - (u1 - u2) * (u1 * u2 + b * y)) := by
      linarith only [hfac, hmain4t]
    nlinarith only [hnn, ht]
  have hnum : (r1 + x - b * y - b ^ 2 * t) * u2 ≤ (r2 + x - b * y - b ^ 2 * -t) * u1 := by
    have hr1_eq : r1 + x = u1 ^ 2 - t := by linarith only [hu1_sq]
    have hr2_eq : r2 + x = u2 ^ 2 + t := by linarith only [hu2_sq]
    have hdiff : (r2 + x - b * y - b ^ 2 * -t) * u1 - (r1 + x - b * y - b ^ 2 * t) * u2 =
        (1 + b ^ 2) * t * (u1 + u2) - (u1 - u2) * (u1 * u2 + b * y) := by
      rw [hr1_eq, hr2_eq]
      ring
    linarith only [hdiff, hmain]
  have hdiv : (r1 + x - b * y - b ^ 2 * t) / u1 ≤ (r2 + x - b * y - b ^ 2 * -t) / u2 := by
    rw [div_le_div_iff₀ hu1_pos hu2_pos]
    exact hnum
  have hdiv' : 3 / 2 * ((r1 + x - b * y - b ^ 2 * t) / u1) ≤
      3 / 2 * ((r2 + x - b * y - b ^ 2 * -t) / u2) := by
    linarith only [hdiv]
  have h1 : 3 / 2 * (r1 + x - b * y - b ^ 2 * t) / u1 =
      3 / 2 * ((r1 + x - b * y - b ^ 2 * t) / u1) := by ring
  have h2 : 3 / 2 * (r2 + x - b * y - b ^ 2 * -t) / u2 =
      3 / 2 * ((r2 + x - b * y - b ^ 2 * -t) / u2) := by ring
  linarith only [hdiv', h1, h2]

private lemma deriv_pair_nonpos (x y b t : ℝ) (ht : 0 < t) :
    3 / 2 * (Real.sqrt ((x + t) ^ 2 + (t ^ 2 + (y + b * t) ^ 2)) + x - b * y - b ^ 2 * t) /
      Real.sqrt ((x + t) + Real.sqrt ((x + t) ^ 2 + (t ^ 2 + (y + b * t) ^ 2))) -
    3 / 2 * (Real.sqrt ((x + -t) ^ 2 + ((-t) ^ 2 + (y + b * -t) ^ 2)) + x - b * y - b ^ 2 * -t) /
      Real.sqrt ((x + -t) + Real.sqrt ((x + -t) ^ 2 + ((-t) ^ 2 + (y + b * -t) ^ 2))) ≤ 0 := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hnt_ne : -t ≠ 0 := neg_ne_zero.mpr ht_ne
  have ha1 := add_sqrt_pos x y b t ht_ne
  have ha2 := add_sqrt_pos x y b (-t) hnt_ne
  have hb1 := sub_sqrt_pos x y b t ht_ne
  have hb2 := sub_sqrt_pos x y b (-t) hnt_ne
  exact deriv_pair_nonpos_alg x y b t
    (Real.sqrt ((x + t) ^ 2 + (t ^ 2 + (y + b * t) ^ 2)))
    (Real.sqrt ((x + -t) ^ 2 + ((-t) ^ 2 + (y + b * -t) ^ 2)))
    (Real.sqrt ((x + t) + Real.sqrt ((x + t) ^ 2 + (t ^ 2 + (y + b * t) ^ 2))))
    (Real.sqrt ((x + -t) + Real.sqrt ((x + -t) ^ 2 + ((-t) ^ 2 + (y + b * -t) ^ 2))))
    (Real.sqrt (Real.sqrt ((x + t) ^ 2 + (t ^ 2 + (y + b * t) ^ 2)) - (x + t)))
    (Real.sqrt (Real.sqrt ((x + -t) ^ 2 + ((-t) ^ 2 + (y + b * -t) ^ 2)) - (x + -t)))
    ht
    (Real.sqrt_pos.mpr ha1) (Real.sqrt_pos.mpr ha2)
    (Real.sqrt_pos.mpr hb1) (Real.sqrt_pos.mpr hb2)
    (Real.sq_sqrt (le_of_lt ha1)) (Real.sq_sqrt (le_of_lt ha2))
    (Real.sq_sqrt (le_of_lt hb1)) (Real.sq_sqrt (le_of_lt hb2))
    (Real.sq_sqrt (le_of_lt (rad_pos x y b t ht_ne)))
    (Real.sq_sqrt (le_of_lt (rad_pos x y b (-t) hnt_ne)))

end OMA.S_mo_245041

theorem OMA.solution : type_of% @OMA.S_mo_245041.main := by
  intro x y b
  let f : ℝ → ℝ := fun t => OMA.S_mo_245041.B x y b t + OMA.S_mo_245041.B x y b (-t)
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    ((OMA.S_mo_245041.continuous_B x y b).add
      ((OMA.S_mo_245041.continuous_B x y b).comp continuous_neg)).continuousOn
  have hf_hasDeriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt f
        (3 / 2 * (Real.sqrt ((x + t) ^ 2 + (t ^ 2 + (y + b * t) ^ 2)) + x - b * y - b ^ 2 * t) /
          Real.sqrt ((x + t) + Real.sqrt ((x + t) ^ 2 + (t ^ 2 + (y + b * t) ^ 2))) -
        3 / 2 * (Real.sqrt ((x + -t) ^ 2 + ((-t) ^ 2 + (y + b * -t) ^ 2)) + x - b * y - b ^ 2 * -t) /
          Real.sqrt ((x + -t) + Real.sqrt ((x + -t) ^ 2 + ((-t) ^ 2 + (y + b * -t) ^ 2)))) t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht
    have h1 := OMA.S_mo_245041.hasDerivAt_B x y b t (ne_of_gt ht_pos)
    have h2 : HasDerivAt (fun s => OMA.S_mo_245041.B x y b (-s))
        (3 / 2 * (Real.sqrt ((x + -t) ^ 2 + ((-t) ^ 2 + (y + b * -t) ^ 2)) + x - b * y - b ^ 2 * -t) /
          Real.sqrt ((x + -t) + Real.sqrt ((x + -t) ^ 2 + ((-t) ^ 2 + (y + b * -t) ^ 2))) * (-1)) t :=
      (OMA.S_mo_245041.hasDerivAt_B x y b (-t) (neg_ne_zero.mpr (ne_of_gt ht_pos))).comp
        t (hasDerivAt_neg t)
    exact (h1.fun_add h2).congr_deriv (by ring)
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Ici 0)) := fun t ht =>
    (hf_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hf_deriv_nonpos : ∀ t ∈ interior (Set.Ici (0 : ℝ)), deriv f t ≤ 0 := by
    intro t ht
    rw [(hf_hasDeriv t ht).deriv]
    rw [interior_Ici] at ht
    exact OMA.S_mo_245041.deriv_pair_nonpos x y b t ht
  exact antitoneOn_of_deriv_nonpos (convex_Ici 0) hf_cont hf_diff hf_deriv_nonpos

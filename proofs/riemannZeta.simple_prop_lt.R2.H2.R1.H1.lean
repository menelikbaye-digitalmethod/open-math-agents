import OMAReductions.R_riemannZeta_simple_prop_lt_R2_H2_R1

-- Step riemannZeta.simple_prop_lt.R2.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `riemannZeta.simple_prop_lt.R2.H2.R1.H1`

Certifies `2 - ZetaZeros.montgomeryTaylorConst⁻¹ ≤ 3559 / 5292` from elementary Calculus:
1. Establishes the alternating Taylor polynomial bounds on `[0, ∞)` via
   `monotoneOn_of_hasDerivWithinAt_nonneg`:
   - `t - t ^ 3 / 6 ≤ Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120`,
   - `1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t`.
2. Specializing to `x = 1 / √2` where `x ^ 2 = 1 / 2` is exact rational gives
   `0 < x * (11 / 12) ≤ Real.sin x ≤ x * (147 / 160)` and `4379 / 5760 ≤ Real.cos x`.
3. Rewriting `montgomeryTaylorConst⁻¹ = 1 / 2 + (x * Real.cos x) / Real.sin x` gives
   `montgomeryTaylorConst⁻¹ ≥ 1 / 2 + (4379 / 5760) / (147 / 160) = 7025 / 5292`, hence
   `2 - montgomeryTaylorConst⁻¹ ≤ 3559 / 5292`.
4. Combining with `3559 * b < 5292 * a` and `a * N ≤ b * Ns` yields `2 - c_MT⁻¹ < a / b` and
   `j * a * N ≤ j * b * Ns + b * N` for all `j ≥ 1`.
-/

namespace OMA.MontgomeryTaylorCertH1

open ZetaZeros

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (h0 : 0 ≤ f 0)
    (hderiv : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt)
      (fun x hx => hderiv x (interior_subset hx))
  exact h0.trans (hmono Set.self_mem_Ici ht ht)

private lemma sin_le_self {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun u => u - Real.sin u) (f' := fun u => 1 - Real.cos u)
    (fun u => (hasDerivAt_id u).sub (Real.hasDerivAt_sin u))
    (by simp) (fun u _ => by linarith [Real.cos_le_one u]) ht
  linarith

private lemma one_sub_sq_div_two_le_cos {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun u => Real.cos u - (1 - u ^ 2 / 2)) (f' := fun u => -Real.sin u + u)
    (fun u => by
      have hd1 := Real.hasDerivAt_cos u
      have hd2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2) (-u) u := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u :=
          ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
        exact ((hasDerivAt_const u (1 : ℝ)).sub hp).congr_deriv (by ring)
      exact (hd1.sub hd2).congr_deriv (by ring))
    (by simp) (fun u hu => by linarith [sin_le_self hu]) ht
  linarith

private lemma taylor_sin_lower {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun u => Real.sin u - (u - u ^ 3 / 6)) (f' := fun u => Real.cos u - (1 - u ^ 2 / 2))
    (fun u => by
      have hd1 := Real.hasDerivAt_sin u
      have hd2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - u ^ 2 / 2) u := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (u ^ 2 / 2) u :=
          ((hasDerivAt_pow 3 u).div_const 6).congr_deriv (by ring)
        exact (hasDerivAt_id u).sub hp
      exact hd1.sub hd2)
    (by simp) (fun u hu => by linarith [one_sub_sq_div_two_le_cos hu]) ht
  linarith

private lemma taylor_cos_upper {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
    (f' := fun u => Real.sin u - (u - u ^ 3 / 6))
    (fun u => by
      have hd1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24) (-u + u ^ 3 / 6) u := by
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u :=
          ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
        have h4 : HasDerivAt (fun x : ℝ => x ^ 4 / 24) (u ^ 3 / 6) u :=
          ((hasDerivAt_pow 4 u).div_const 24).congr_deriv (by ring)
        exact (((hasDerivAt_const u (1 : ℝ)).sub h2).add h4).congr_deriv (by ring)
      exact (hd1.sub (Real.hasDerivAt_cos u)).congr_deriv (by ring))
    (by simp) (fun u hu => by linarith [taylor_sin_lower hu]) ht
  linarith

private lemma taylor_sin_upper {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
    (f' := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
    (fun u => by
      have hd1 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120)
          (1 - u ^ 2 / 2 + u ^ 4 / 24) u := by
        have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (u ^ 2 / 2) u :=
          ((hasDerivAt_pow 3 u).div_const 6).congr_deriv (by ring)
        have h5 : HasDerivAt (fun x : ℝ => x ^ 5 / 120) (u ^ 4 / 24) u :=
          ((hasDerivAt_pow 5 u).div_const 120).congr_deriv (by ring)
        exact ((hasDerivAt_id u).sub h3).add h5
      exact hd1.sub (Real.hasDerivAt_sin u))
    (by simp) (fun u hu => by linarith [taylor_cos_upper hu]) ht
  linarith

private lemma taylor_cos_lower {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
    (f' := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
    (fun u => by
      have hd2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)
          (-(u - u ^ 3 / 6 + u ^ 5 / 120)) u := by
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u :=
          ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
        have h4 : HasDerivAt (fun x : ℝ => x ^ 4 / 24) (u ^ 3 / 6) u :=
          ((hasDerivAt_pow 4 u).div_const 24).congr_deriv (by ring)
        have h6 : HasDerivAt (fun x : ℝ => x ^ 6 / 720) (u ^ 5 / 120) u :=
          ((hasDerivAt_pow 6 u).div_const 720).congr_deriv (by ring)
        exact ((((hasDerivAt_const u (1 : ℝ)).sub h2).add h4).sub h6).congr_deriv (by ring)
      exact ((Real.hasDerivAt_cos u).sub hd2).congr_deriv (by ring))
    (by simp) (fun u hu => by linarith [taylor_sin_upper hu]) ht
  linarith

private lemma montgomeryTaylor_bound :
    2 - montgomeryTaylorConst⁻¹ ≤ (3559 : ℝ) / 5292 := by
  let x : ℝ := 1 / √2
  have hsq2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hx_pos : 0 < x := by positivity
  have hx_nonneg : 0 ≤ x := le_of_lt hx_pos
  have hx2 : x ^ 2 = 1 / 2 := by
    dsimp only [x]
    rw [div_pow, one_pow, hsq2]
  have hx3 : x ^ 3 = x / 2 := by
    calc x ^ 3 = x ^ 2 * x := by ring
      _ = (1 / 2) * x := by rw [hx2]
      _ = x / 2 := by ring
  have hx4 : x ^ 4 = 1 / 4 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (1 / 2) ^ 2 := by rw [hx2]
      _ = 1 / 4 := by norm_num
  have hx5 : x ^ 5 = x / 4 := by
    calc x ^ 5 = x ^ 4 * x := by ring
      _ = (1 / 4) * x := by rw [hx4]
      _ = x / 4 := by ring
  have hx6 : x ^ 6 = 1 / 8 := by
    calc x ^ 6 = (x ^ 2) ^ 3 := by ring
      _ = (1 / 2) ^ 3 := by rw [hx2]
      _ = 1 / 8 := by norm_num
  have hsin_lo : x * (11 / 12) ≤ Real.sin x := by
    have h := taylor_sin_lower hx_nonneg
    rw [hx3] at h
    linarith
  have hsin_pos : 0 < Real.sin x := by linarith [mul_pos hx_pos (by norm_num : (0 : ℝ) < 11 / 12)]
  have hsin_hi : Real.sin x ≤ x * (147 / 160) := by
    have h := taylor_sin_upper hx_nonneg
    rw [hx3, hx5] at h
    linarith
  have hcos_lo : (4379 : ℝ) / 5760 ≤ Real.cos x := by
    have h := taylor_cos_lower hx_nonneg
    rw [hx2, hx4, hx6] at h
    linarith
  have hcos_pos : 0 < Real.cos x := by linarith
  have htan_eq : x.tan = Real.sin x / Real.cos x := Real.tan_eq_sin_div_cos x
  have htan_pos : 0 < x.tan := by rw [htan_eq]; exact div_pos hsin_pos hcos_pos
  have hinv_eq : montgomeryTaylorConst⁻¹ = 1 / 2 + (x * Real.cos x) / Real.sin x := by
    unfold montgomeryTaylorConst
    change (√2 * x.tan / (1 + x.tan / √2))⁻¹ = 1 / 2 + (x * Real.cos x) / Real.sin x
    rw [htan_eq, inv_div]
    have hr : √2 ≠ 0 := ne_of_gt hsqrt2_pos
    have hs : Real.sin x ≠ 0 := ne_of_gt hsin_pos
    have hc : Real.cos x ≠ 0 := ne_of_gt hcos_pos
    have hsplit : (1 + Real.sin x / Real.cos x / √2) / (√2 * (Real.sin x / Real.cos x)) =
        1 / (√2 * (Real.sin x / Real.cos x)) +
          (Real.sin x / Real.cos x / √2) / (√2 * (Real.sin x / Real.cos x)) :=
      add_div _ _ _
    rw [hsplit]
    have hleft : 1 / (√2 * (Real.sin x / Real.cos x)) = (x * Real.cos x) / Real.sin x := by
      have hs' : Real.sin (1 / √2) ≠ 0 := hs
      have hc' : Real.cos (1 / √2) ≠ 0 := hc
      dsimp only [x]
      field_simp [hr, hs', hc']
    have hright : (Real.sin x / Real.cos x / √2) / (√2 * (Real.sin x / Real.cos x)) = 1 / 2 := by
      have hden : √2 * (Real.sin x / Real.cos x) ≠ 0 := mul_ne_zero hr (div_ne_zero hs hc)
      rw [div_eq_iff hden]
      have h1 : Real.sin x / Real.cos x / √2 = (1 / 2) * (√2 * (Real.sin x / Real.cos x)) := by
        field_simp [hr, hc]
        ring_nf
        rw [hsq2]
      exact h1
    linarith
  have hratio : (4379 : ℝ) / 5292 ≤ (x * Real.cos x) / Real.sin x := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5292) hsin_pos]
    have h1 : 4379 * Real.sin x ≤ 4379 * (x * (147 / 160)) := by linarith
    have h2 : 5292 * (x * (4379 / 5760)) ≤ 5292 * (x * Real.cos x) := by
      have : x * (4379 / 5760) ≤ x * Real.cos x := mul_le_mul_of_nonneg_left hcos_lo hx_nonneg
      linarith
    have h3 : 4379 * (x * (147 / 160)) = 5292 * (x * (4379 / 5760)) := by ring
    linarith
  linarith

end OMA.MontgomeryTaylorCertH1

open OMA.MontgomeryTaylorCertH1 in
theorem OMA.solution : OMA.R_riemannZeta_simple_prop_lt_R2_H2_R1.H1 := by
  refine ⟨montgomeryTaylor_bound, fun a b hb hab hT => ?_⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hfrac : (3559 : ℝ) / 5292 < (a : ℝ) / (b : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5292) hb_pos, mul_comm (a : ℝ) 5292]
    exact_mod_cast hab
  refine ⟨lt_of_le_of_lt montgomeryTaylor_bound hfrac, ?_⟩
  obtain ⟨T₀, hT₀⟩ := hT
  intro j _
  refine ⟨T₀, fun T hTT₀ => ?_⟩
  have h1 := hT₀ T hTT₀
  have h2 : j * (a * ZetaZeros.N riemannZeta T (2 * T)) ≤
      j * (b * ZetaZeros.Ns riemannZeta T (2 * T)) := Nat.mul_le_mul_left j h1
  calc j * a * ZetaZeros.N riemannZeta T (2 * T)
      = j * (a * ZetaZeros.N riemannZeta T (2 * T)) := by ring
    _ ≤ j * (b * ZetaZeros.Ns riemannZeta T (2 * T)) := h2
    _ = j * b * ZetaZeros.Ns riemannZeta T (2 * T) := by ring
    _ ≤ j * b * ZetaZeros.Ns riemannZeta T (2 * T) + b * ZetaZeros.N riemannZeta T (2 * T) :=
        Nat.le_add_right _ _

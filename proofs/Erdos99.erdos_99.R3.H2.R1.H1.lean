import OMAReductions.R_Erdos99_erdos_99_R3_H2_R1

-- Problem: Erdős Problem 99 (Step R3.H2.R1.H1)
-- Credit: @Stratkoss

/-!
# Fejes Toth Local Truncated Voronoi Hexagon Bound (`Erdos99.erdos_99.R3.H2.R1.H1`)

Credit: `@Stratkoss`

Proves `OMA.R_Erdos99_erdos_99_R3_H2_R1.H1`: in any `1`-separated finite point set `A` in `ℝ²`,
every vertex `p` has truncated Voronoi cell
`V(p) = ball(p, 1 / sqrt(3)) ∩ ⋂_{q ∈ A \ {p}} {x | dist x p < dist x q}`
of area at least `sqrt(3) / 2` (the area of a regular unit-inradius hexagon).

Proof strategy:
1. Let `N_{<}(p)` be the set of near-neighbors `q ∈ A \ {p}` with `dist p q < 2 / sqrt(3)`.
2. If `|N_{<}(p)| <= 6`, `fejes_toth_cap_voronoi_bound` directly gives
   `vol(V(p)) >= pi / 3 - 6 * (pi / 18 - sqrt(3) / 12) = sqrt(3) / 2`.
3. By biconcave corner bounds on the law of cosines and a 6th-order Taylor lower bound on `cos`,
   every cyclic angular gap around `p` in `N_{<}(p)` exceeds `0.895` rad (`> 2*pi / 8`), ruling out
   `|N_{<}(p)| >= 8`.
4. When `|N_{<}(p)| = 7`, any point with `dist p q < 11 / 10` forces its two incident cyclic angular
   gaps to exceed `0.917` rad, giving total angle `> 2 * 0.917 + 5 * 0.895 = 6.309 > 2 * pi`, a
   contradiction. Thus all `7` points satisfy `dist p q >= 11 / 10`, so each cap fits inside a
   `0.03 x 0.36` rectangle of area `0.0108`, and `vol(V(p)) >= pi / 3 - 7 * 0.0108 > sqrt(3) / 2`.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace Erdos99FejesTothLocal

/- ### Part 1: Elementary 6th-order Taylor lower bound for `Real.cos` -/

lemma nonneg_of_deriv_nonneg (f f' : ℝ → ℝ) (h0 : 0 ≤ f 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact hpos y (interior_subset hy))
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

lemma hasDerivAt_congr_deriv {f : ℝ → ℝ} {d d' x : ℝ} (h : HasDerivAt f d x) (heq : d = d') :
    HasDerivAt f d' x :=
  heq ▸ h

lemma cos_ge_poly6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => z - Real.sin z) (fun z => 1 - Real.cos z) (by simp)
      (fun y => (hasDerivAt_id y).sub (Real.hasDerivAt_sin y))
      (fun y _ => sub_nonneg.mpr (Real.cos_le_one y)) ht
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => Real.cos z - (1 - z ^ 2 / 2))
      (fun z => z - Real.sin z) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((Real.hasDerivAt_cos y).sub
          (((hasDerivAt_pow 2 y).div_const (2 : ℝ)).const_sub (1 : ℝ)))
        (by norm_num; ring))
      (fun y hy => h1 y hy) ht
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => Real.sin z - (z - z ^ 3 / 6))
      (fun z => Real.cos z - (1 - z ^ 2 / 2)) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((Real.hasDerivAt_sin y).sub
          ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const (6 : ℝ))))
        (by norm_num; ring))
      (fun y hy => h2 y hy) ht
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => (1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z)
      (fun z => Real.sin z - (z - z ^ 3 / 6)) (by simp)
      (fun y => hasDerivAt_congr_deriv
        (((((hasDerivAt_pow 2 y).div_const (2 : ℝ)).const_sub (1 : ℝ)).add
          ((hasDerivAt_pow 4 y).div_const (24 : ℝ))).sub (Real.hasDerivAt_cos y))
        (by norm_num; ring))
      (fun y hy => h3 y hy) ht
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => (z - z ^ 3 / 6 + z ^ 5 / 120) - Real.sin z)
      (fun z => (1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const (6 : ℝ))).add
          ((hasDerivAt_pow 5 y).div_const (120 : ℝ))).sub (Real.hasDerivAt_sin y))
        (by norm_num; ring))
      (fun y hy => h4 y hy) ht
  have h6 : 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    nonneg_of_deriv_nonneg (fun z => Real.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720))
      (fun z => (z - z ^ 3 / 6 + z ^ 5 / 120) - Real.sin z) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((Real.hasDerivAt_cos y).sub
          (((((hasDerivAt_pow 2 y).div_const (2 : ℝ)).const_sub (1 : ℝ)).add
            ((hasDerivAt_pow 4 y).div_const (24 : ℝ))).sub
            ((hasDerivAt_pow 6 y).div_const (720 : ℝ))))
        (by norm_num; ring))
      (fun y hy => h5 y hy) hx
  linarith

lemma cos_895_gt : (5 : ℝ) / 8 < Real.cos (895 / 1000) := by
  have h := cos_ge_poly6 (by norm_num : (0 : ℝ) ≤ 895 / 1000)
  norm_num at h ⊢
  linarith

lemma cos_917_gt : (608 : ℝ) / 1000 < Real.cos (917 / 1000) := by
  have h := cos_ge_poly6 (by norm_num : (0 : ℝ) ≤ 917 / 1000)
  norm_num at h ⊢
  linarith

/- ### Part 2: Biconcave law-of-cosines bounds on normalized direction vectors -/

lemma biconcave_box_nonneg {c d A B a b : ℝ} (hd : 0 ≤ d)
    (ha1 : 1 ≤ a) (haA : a ≤ A) (hb1 : 1 ≤ b) (hbB : b ≤ B)
    (hc11 : 0 ≤ c * 1 * 1 - d * (1 ^ 2 + 1 ^ 2 - 1))
    (hcA1 : 0 ≤ c * A * 1 - d * (A ^ 2 + 1 ^ 2 - 1))
    (hc1B : 0 ≤ c * 1 * B - d * (1 ^ 2 + B ^ 2 - 1))
    (hcAB : 0 ≤ c * A * B - d * (A ^ 2 + B ^ 2 - 1)) :
    0 ≤ c * a * b - d * (a ^ 2 + b ^ 2 - 1) := by
  let f : ℝ → ℝ → ℝ := fun x y => c * x * y - d * (x ^ 2 + y ^ 2 - 1)
  have hlin_y : ∀ x : ℝ, 0 ≤ f x 1 → 0 ≤ f x B → 0 ≤ f x b := by
    intro x hx1 hxB
    by_cases hB1 : B = 1
    · have hb_eq : b = 1 := by linarith
      rwa [hb_eq]
    · have hB_gt : 0 < B - 1 := by
        have : 1 ≤ B := hb1.trans hbB
        exact lt_of_le_of_ne (sub_nonneg.mpr this) (sub_ne_zero.mpr hB1).symm
      let s : ℝ := (b - 1) / (B - 1)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hb1) hB_gt.le
      have hs1 : 0 ≤ 1 - s := by
        dsimp only [s]; rw [sub_nonneg, div_le_one hB_gt]; linarith
      have hb_comb : (1 - s) * 1 + s * B = b := by
        dsimp only [s]; field_simp [hB_gt.ne']; ring
      have h_quad : (1 - s) * 1 ^ 2 + s * B ^ 2 - b ^ 2 = (b - 1) * (B - b) := by
        dsimp only [s]; field_simp [hB_gt.ne']; ring
      have h_lin : (1 - s) * 1 + s * B - b = 0 := by linarith [hb_comb]
      have hdiff : f x b = (1 - s) * f x 1 + s * f x B + d * ((1 - s) * 1 ^ 2 + s * B ^ 2 - b ^ 2) -
          c * x * ((1 - s) * 1 + s * B - b) - d * (x ^ 2 - 1) * ((1 - s) + s - 1) := by
        dsimp only [f]; ring
      rw [hdiff, h_quad, h_lin]
      have h1s : (1 - s) + s - 1 = 0 := by ring
      rw [h1s, mul_zero, mul_zero, sub_zero, sub_zero]
      have hnonneg_quad : 0 ≤ d * ((b - 1) * (B - b)) :=
        mul_nonneg hd (mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hbB))
      nlinarith [mul_nonneg hs1 hx1, mul_nonneg hs0 hxB]
  have hf1b : 0 ≤ f 1 b := hlin_y 1 hc11 hc1B
  have hfAb : 0 ≤ f A b := hlin_y A hcA1 hcAB
  by_cases hA1 : A = 1
  · have ha_eq : a = 1 := by linarith
    change 0 ≤ f a b; rwa [ha_eq]
  · have hA_gt : 0 < A - 1 := by
      have : 1 ≤ A := ha1.trans haA
      exact lt_of_le_of_ne (sub_nonneg.mpr this) (sub_ne_zero.mpr hA1).symm
    let t : ℝ := (a - 1) / (A - 1)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha1) hA_gt.le
    have ht1 : 0 ≤ 1 - t := by
      dsimp only [t]; rw [sub_nonneg, div_le_one hA_gt]; linarith
    have h_quad : (1 - t) * 1 ^ 2 + t * A ^ 2 - a ^ 2 = (a - 1) * (A - a) := by
      dsimp only [t]; field_simp [hA_gt.ne']; ring
    have h_lin : (1 - t) * 1 + t * A - a = 0 := by
      dsimp only [t]; field_simp [hA_gt.ne']; ring
    have hdiff : f a b = (1 - t) * f 1 b + t * f A b + d * ((1 - t) * 1 ^ 2 + t * A ^ 2 - a ^ 2) -
        c * b * ((1 - t) * 1 + t * A - a) - d * (b ^ 2 - 1) * ((1 - t) + t - 1) := by
      dsimp only [f]; ring
    change 0 ≤ f a b
    rw [hdiff, h_quad, h_lin]
    have h1t : (1 - t) + t - 1 = 0 := by ring
    rw [h1t, mul_zero, mul_zero, sub_zero, sub_zero]
    have hnonneg_quad : 0 ≤ d * ((a - 1) * (A - a)) :=
      mul_nonneg hd (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr haA))
    nlinarith [mul_nonneg ht1 hf1b, mul_nonneg ht0 hfAb]

lemma dir_inner_le_five_eighths {p q r : ℝ²}
    (hpq1 : 1 ≤ dist p q) (hpq_hi : dist p q ≤ 2 / Real.sqrt 3)
    (hpr1 : 1 ≤ dist p r) (hpr_hi : dist p r ≤ 2 / Real.sqrt 3)
    (hqr1 : 1 ≤ dist q r) :
    ⟪(dist p q)⁻¹ • (q - p), (dist p r)⁻¹ • (r - p)⟫_ℝ ≤ 5 / 8 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let a : ℝ := dist p q
  let b : ℝ := dist p r
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one hpq1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hpr1
  have hbox : 0 ≤ 5 * a * b - 4 * (a ^ 2 + b ^ 2 - 1) := by
    have hB2 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by rw [div_pow, hs3_sq]; norm_num
    have h10 : 16 / 3 < 10 / Real.sqrt 3 := by
      have hm : (16 : ℝ) / 3 * Real.sqrt 3 < 10 := by
        have : ((16 : ℝ) / 3 * Real.sqrt 3) ^ 2 < 10 ^ 2 := by nlinarith [hs3_sq]
        nlinarith
      have hd := div_lt_div_of_pos_right hm hs3_pos
      rwa [mul_div_cancel_right₀ _ hs3_pos.ne'] at hd
    refine biconcave_box_nonneg (c := 5) (d := 4) (A := 2 / Real.sqrt 3) (B := 2 / Real.sqrt 3)
      (by norm_num) hpq1 hpq_hi hpr1 hpr_hi (by norm_num) ?_ ?_ ?_
    · rw [hB2]
      have heq : 5 * (2 / Real.sqrt 3) * 1 - 4 * (4 / 3 + 1 ^ 2 - 1) =
          10 / Real.sqrt 3 - 16 / 3 := by ring
      linarith
    · rw [hB2]
      have heq : 5 * 1 * (2 / Real.sqrt 3) - 4 * (1 ^ 2 + 4 / 3 - 1) =
          10 / Real.sqrt 3 - 16 / 3 := by ring
      linarith
    · have hp2 : 5 * (2 / Real.sqrt 3) * (2 / Real.sqrt 3) = 20 / 3 := by
        calc 5 * (2 / Real.sqrt 3) * (2 / Real.sqrt 3) = 5 * (2 / Real.sqrt 3) ^ 2 := by ring
          _ = 20 / 3 := by rw [hB2]; norm_num
      rw [hp2, hB2]; norm_num
  have hcos_law : 2 * ⟪q - p, r - p⟫_ℝ ≤ a ^ 2 + b ^ 2 - 1 := by
    have hqr_sq : 1 ≤ dist q r ^ 2 := by nlinarith [dist_nonneg (x := q) (y := r)]
    have hsub : q - r = (q - p) - (r - p) := by abel
    rw [dist_eq_norm, hsub, norm_sub_sq_real] at hqr_sq
    have ha2 : ‖q - p‖ ^ 2 = a ^ 2 := by rw [← dist_eq_norm, dist_comm]
    have hb2 : ‖r - p‖ ^ 2 = b ^ 2 := by rw [← dist_eq_norm, dist_comm]
    linarith
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have h8 : 8 * ⟪q - p, r - p⟫_ℝ ≤ 5 * a * b := by linarith
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have hdiv : ⟪q - p, r - p⟫_ℝ / (a * b) ≤ 5 / 8 := by
    rw [div_le_iff₀ hab_pos]; linarith
  calc a⁻¹ * (b⁻¹ * ⟪q - p, r - p⟫_ℝ) = ⟪q - p, r - p⟫_ℝ / (a * b) := by ring
    _ ≤ 5 / 8 := hdiv

lemma dir_inner_le_608_of_short {p q r : ℝ²}
    (hpq1 : 1 ≤ dist p q) (hpq_hi : dist p q ≤ 11 / 10)
    (hpr1 : 1 ≤ dist p r) (hpr_hi : dist p r ≤ 2 / Real.sqrt 3)
    (hqr1 : 1 ≤ dist q r) :
    ⟪(dist p q)⁻¹ • (q - p), (dist p r)⁻¹ • (r - p)⟫_ℝ ≤ 608 / 1000 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let a : ℝ := dist p q
  let b : ℝ := dist p r
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one hpq1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hpr1
  have hbox : 0 ≤ 608 * a * b - 500 * (a ^ 2 + b ^ 2 - 1) := by
    have hB2 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by rw [div_pow, hs3_sq]; norm_num
    refine biconcave_box_nonneg (c := 608) (d := 500) (A := 11 / 10) (B := 2 / Real.sqrt 3)
      (by norm_num) hpq1 hpq_hi hpr1 hpr_hi (by norm_num) (by norm_num) ?_ ?_
    · rw [hB2]
      have hm : (2000 : ℝ) / 3 * Real.sqrt 3 < 1216 := by
        have : ((2000 : ℝ) / 3 * Real.sqrt 3) ^ 2 < 1216 ^ 2 := by nlinarith [hs3_sq]
        nlinarith
      have hd := div_lt_div_of_pos_right hm hs3_pos
      rw [mul_div_cancel_right₀ _ hs3_pos.ne'] at hd
      have heq : 608 * 1 * (2 / Real.sqrt 3) - 500 * (1 ^ 2 + 4 / 3 - 1) =
          1216 / Real.sqrt 3 - 2000 / 3 := by ring
      linarith
    · rw [hB2]
      have hm : (2315 : ℝ) / 3 * Real.sqrt 3 < 6688 / 5 := by
        have : ((2315 : ℝ) / 3 * Real.sqrt 3) ^ 2 < (6688 / 5) ^ 2 := by nlinarith [hs3_sq]
        nlinarith
      have hd := div_lt_div_of_pos_right hm hs3_pos
      rw [mul_div_cancel_right₀ _ hs3_pos.ne'] at hd
      have heq : 608 * (11 / 10) * (2 / Real.sqrt 3) - 500 * ((11 / 10) ^ 2 + 4 / 3 - 1) =
          6688 / 5 / Real.sqrt 3 - 2315 / 3 := by ring
      linarith
  have hcos_law : 2 * ⟪q - p, r - p⟫_ℝ ≤ a ^ 2 + b ^ 2 - 1 := by
    have hqr_sq : 1 ≤ dist q r ^ 2 := by nlinarith [dist_nonneg (x := q) (y := r)]
    have hsub : q - r = (q - p) - (r - p) := by abel
    rw [dist_eq_norm, hsub, norm_sub_sq_real] at hqr_sq
    have ha2 : ‖q - p‖ ^ 2 = a ^ 2 := by rw [← dist_eq_norm, dist_comm]
    have hb2 : ‖r - p‖ ^ 2 = b ^ 2 := by rw [← dist_eq_norm, dist_comm]
    linarith
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have h1000 : 1000 * ⟪q - p, r - p⟫_ℝ ≤ 608 * a * b := by linarith
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have hdiv : ⟪q - p, r - p⟫_ℝ / (a * b) ≤ 608 / 1000 := by
    rw [div_le_iff₀ hab_pos]; linarith
  calc a⁻¹ * (b⁻¹ * ⟪q - p, r - p⟫_ℝ) = ⟪q - p, r - p⟫_ℝ / (a * b) := by ring
    _ ≤ 608 / 1000 := hdiv

/- ### Part 3: Cyclic angular gap bounds, `|N_{<}(p)| <= 7`, and `dist >= 11/10` for `|N_{<}| = 7` -/

lemma arg_gap_gt_of_inner_le {u v : ℝ²} {c α : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hinner : ⟪u, v⟫_ℝ ≤ c)
    (_hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hcos : c < Real.cos α) :
    let θu := (⟨u 0, u 1⟩ : ℂ).arg
    let θv := (⟨v 0, v 1⟩ : ℂ).arg
    (θu < θv → α < θv - θu) ∧ (θu < θv → α < (θu + 2 * Real.pi) - θv) := by
  dsimp only
  set θu := (⟨u 0, u 1⟩ : ℂ).arg
  set θv := (⟨v 0, v 1⟩ : ℂ).arg
  have hcos_uv : ⟪u, v⟫_ℝ = Real.cos (θu - θv) :=
    OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff hu hv rfl rfl
  constructor
  · intro hlt
    by_contra! hle
    have hdiff_nonneg : 0 ≤ θv - θu := sub_nonneg.mpr hlt.le
    have hc_ge : Real.cos α ≤ Real.cos (θv - θu) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hdiff_nonneg hαpi hle
    have hsymm : Real.cos (θv - θu) = Real.cos (θu - θv) := by
      rw [← Real.cos_neg]; congr 1; ring
    linarith [hcos_uv]
  · intro hlt
    by_contra! hle
    have hbd_u : -Real.pi < θu ∧ θu ≤ Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have hbd_v : -Real.pi < θv ∧ θv ≤ Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have hwrap_nonneg : 0 ≤ (θu + 2 * Real.pi) - θv := by linarith
    have hc_ge : Real.cos α ≤ Real.cos ((θu + 2 * Real.pi) - θv) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hwrap_nonneg hαpi hle
    have hper : Real.cos ((θu + 2 * Real.pi) - θv) = Real.cos (θu - θv) := by
      rw [show (θu + 2 * Real.pi) - θv = (θu - θv) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    linarith [hcos_uv]

lemma near_degree_le_seven (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (p : ℝ²) (hp : p ∈ A) :
    ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card ≤ 7 := by
  classical
  let N : Finset ℝ² := (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)
  by_contra! hgt
  have h8 : 8 ≤ N.card := by dsimp only [N] at hgt ⊢; omega
  let dir : ℝ² → ℝ² := fun q => (dist p q)⁻¹ • (q - p)
  let ang : ℝ² → ℝ := fun q => (⟨(dir q) 0, (dir q) 1⟩ : ℂ).arg
  have hdir_norm : ∀ q ∈ N, ‖dir q‖ = 1 := by
    intro q hq
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
    have hd1 : 1 ≤ dist p q := hsep p hp q hqA hq_ne.symm
    have hd_pos : 0 < dist p q := lt_of_lt_of_le zero_lt_one hd1
    dsimp only [dir]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_comm q p,
      inv_mul_cancel₀ hd_pos.ne']
  have hinner_pair : ∀ q ∈ N, ∀ r ∈ N, q ≠ r → ⟪dir q, dir r⟫_ℝ ≤ 5 / 8 := by
    intro q hq r hr hqr
    obtain ⟨hq_er, hq_hi⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp hq_er
    obtain ⟨hr_er, hr_hi⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr_ne, hrA⟩ := Finset.mem_erase.mp hr_er
    exact dir_inner_le_five_eighths (hsep p hp q hqA hq_ne.symm) hq_hi.le
      (hsep p hp r hrA hr_ne.symm) hr_hi.le (hsep q hqA r hrA hqr)
  have hang_inj : Set.InjOn ang N := by
    intro q hq r hr heq
    by_contra hne
    have hc := OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff
      (hdir_norm q hq) (hdir_norm r hr) rfl rfl
    change ⟪dir q, dir r⟫_ℝ = Real.cos (ang q - ang r) at hc
    rw [heq, sub_self, Real.cos_zero] at hc
    linarith [hinner_pair q hq r hr hne]
  let θs : Finset ℝ := N.image ang
  have hθcard : 8 ≤ θs.card := by rwa [Finset.card_image_of_injOn hang_inj]
  let L : List ℝ := θs.sort (· ≤ ·)
  have hLlen : 8 ≤ L.length := by simpa [L, Finset.length_sort] using hθcard
  have hLle : L.Pairwise (· ≤ ·) := θs.pairwise_sort (· ≤ ·)
  have hLnodup : L.Nodup := θs.sort_nodup (· ≤ ·)
  let x : Fin 8 → ℝ := fun i => L[i.val]'(lt_of_lt_of_le i.isLt hLlen)
  have hLmem : ∀ i : Fin 8, x i ∈ θs := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hLlt : ∀ (i j : Fin 8), i < j → x i < x j := by
    intro i j hij
    have hi : i.val < L.length := lt_of_lt_of_le i.isLt hLlen
    have hj : j.val < L.length := lt_of_lt_of_le j.isLt hLlen
    have hle' : x i ≤ x j := List.pairwise_iff_getElem.mp hLle i.val j.val hi hj hij
    have hne' : x i ≠ x j := fun heq => by
      have hinj := List.nodup_iff_injective_getElem.mp hLnodup
      have := hinj (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) heq
      have hval : i.val = j.val := congrArg (fun t : Fin L.length => t.val) this
      omega
    exact lt_of_le_of_ne hle' hne'
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx_gap : ∀ (i j : Fin 8), i < j → (895 : ℝ) / 1000 < x j - x i := by
    intro i j hij
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem i)
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem j)
    have hlt := hLlt i j hij
    have hqr : q ≠ r := fun h => by rw [← hxq, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm r hr)
      (hinner_pair q hq r hr hqr) (by norm_num) (by linarith) cos_895_gt).1
    change (ang q < ang r → 895 / 1000 < ang r - ang q) at hg
    rw [hxq, hxr] at hg
    exact hg hlt
  have hwrap : (895 : ℝ) / 1000 < (x 0 + 2 * Real.pi) - x 7 := by
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem 0)
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem 7)
    have hlt : x 0 < x 7 := hLlt 0 7 (by decide)
    have hqr : q ≠ r := fun h => by rw [← hxq, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm r hr)
      (hinner_pair q hq r hr hqr) (by norm_num) (by linarith) cos_895_gt).2
    change (ang q < ang r → 895 / 1000 < (ang q + 2 * Real.pi) - ang r) at hg
    rw [hxq, hxr] at hg
    exact hg hlt
  have g0 := hx_gap 0 1 (by decide)
  have g1 := hx_gap 1 2 (by decide)
  have g2 := hx_gap 2 3 (by decide)
  have g3 := hx_gap 3 4 (by decide)
  have g4 := hx_gap 4 5 (by decide)
  have g5 := hx_gap 5 6 (by decide)
  have g6 := hx_gap 6 7 (by decide)
  linarith

lemma seven_near_neighbors_ge_11_div_10 (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (p : ℝ²) (hp : p ∈ A)
    (hcard7 : ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card = 7) :
    ∀ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3),
      (11 : ℝ) / 10 ≤ dist p q := by
  classical
  let N : Finset ℝ² := (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)
  intro q_star hq_star
  by_contra! hshort
  let dir : ℝ² → ℝ² := fun q => (dist p q)⁻¹ • (q - p)
  let ang : ℝ² → ℝ := fun q => (⟨(dir q) 0, (dir q) 1⟩ : ℂ).arg
  have hdir_norm : ∀ q ∈ N, ‖dir q‖ = 1 := by
    intro q hq
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
    have hd1 : 1 ≤ dist p q := hsep p hp q hqA hq_ne.symm
    have hd_pos : 0 < dist p q := lt_of_lt_of_le zero_lt_one hd1
    dsimp only [dir]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_comm q p,
      inv_mul_cancel₀ hd_pos.ne']
  have hinner_pair : ∀ q ∈ N, ∀ r ∈ N, q ≠ r → ⟪dir q, dir r⟫_ℝ ≤ 5 / 8 := by
    intro q hq r hr hqr
    obtain ⟨hq_er, hq_hi⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp hq_er
    obtain ⟨hr_er, hr_hi⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr_ne, hrA⟩ := Finset.mem_erase.mp hr_er
    exact dir_inner_le_five_eighths (hsep p hp q hqA hq_ne.symm) hq_hi.le
      (hsep p hp r hrA hr_ne.symm) hr_hi.le (hsep q hqA r hrA hqr)
  have hinner_short : ∀ r ∈ N, q_star ≠ r → ⟪dir q_star, dir r⟫_ℝ ≤ 608 / 1000 := by
    intro r hr hqr
    obtain ⟨hq_er, _⟩ := Finset.mem_filter.mp hq_star
    obtain ⟨hq_ne, hqA⟩ := Finset.mem_erase.mp hq_er
    obtain ⟨hr_er, hr_hi⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr_ne, hrA⟩ := Finset.mem_erase.mp hr_er
    exact dir_inner_le_608_of_short (hsep p hp q_star hqA hq_ne.symm) hshort.le
      (hsep p hp r hrA hr_ne.symm) hr_hi.le (hsep q_star hqA r hrA hqr)
  have hang_inj : Set.InjOn ang N := by
    intro q hq r hr heq
    by_contra hne
    have hc := OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff
      (hdir_norm q hq) (hdir_norm r hr) rfl rfl
    change ⟪dir q, dir r⟫_ℝ = Real.cos (ang q - ang r) at hc
    rw [heq, sub_self, Real.cos_zero] at hc
    linarith [hinner_pair q hq r hr hne]
  let θs : Finset ℝ := N.image ang
  have hθcard : θs.card = 7 := (Finset.card_image_of_injOn hang_inj).trans hcard7
  let L : List ℝ := θs.sort (· ≤ ·)
  have hLlen : L.length = 7 := by simpa [L, Finset.length_sort] using hθcard
  have hLle : L.Pairwise (· ≤ ·) := θs.pairwise_sort (· ≤ ·)
  have hLnodup : L.Nodup := θs.sort_nodup (· ≤ ·)
  let x : Fin 7 → ℝ := fun i => L[i.val]'(by omega)
  have hLmem : ∀ i : Fin 7, x i ∈ θs := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hLlt : ∀ (i j : Fin 7), i < j → x i < x j := by
    intro i j hij
    have hi : i.val < L.length := by omega
    have hj : j.val < L.length := by omega
    have hle' : x i ≤ x j := List.pairwise_iff_getElem.mp hLle i.val j.val hi hj hij
    have hne' : x i ≠ x j := fun heq => by
      have hinj := List.nodup_iff_injective_getElem.mp hLnodup
      have := hinj (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) heq
      have hval : i.val = j.val := congrArg (fun t : Fin L.length => t.val) this
      omega
    exact lt_of_le_of_ne hle' hne'
  have hq_star_θ : ang q_star ∈ θs := Finset.mem_image_of_mem ang hq_star
  have hq_star_L : ang q_star ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hq_star_θ
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hq_star_L
  obtain ⟨k0, hk0_ang⟩ : ∃ k0 : Fin 7, ang q_star = x k0 := ⟨⟨idx, by omega⟩, hidx_eq.symm⟩
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx_gap_base : ∀ (i j : Fin 7), i < j → (895 : ℝ) / 1000 < x j - x i := by
    intro i j hij
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem i)
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem j)
    have hlt := hLlt i j hij
    have hqr : q ≠ r := fun h => by rw [← hxq, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm r hr)
      (hinner_pair q hq r hr hqr) (by norm_num) (by linarith) cos_895_gt).1
    change (ang q < ang r → 895 / 1000 < ang r - ang q) at hg
    rw [hxq, hxr] at hg
    exact hg hlt
  have hwrap_base : (895 : ℝ) / 1000 < (x 0 + 2 * Real.pi) - x 6 := by
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem 0)
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem 6)
    have hlt : x 0 < x 6 := hLlt 0 6 (by decide)
    have hqr : q ≠ r := fun h => by rw [← hxq, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm r hr)
      (hinner_pair q hq r hr hqr) (by norm_num) (by linarith) cos_895_gt).2
    change (ang q < ang r → 895 / 1000 < (ang q + 2 * Real.pi) - ang r) at hg
    rw [hxq, hxr] at hg
    exact hg hlt
  have hx_gap_short_left : ∀ (j : Fin 7), k0 < j → (917 : ℝ) / 1000 < x j - x k0 := by
    intro j hj
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem j)
    have hlt : x k0 < x j := hLlt k0 j hj
    have hqr : q_star ≠ r := fun h => by rw [← hk0_ang, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q_star hq_star) (hdir_norm r hr)
      (hinner_short r hr hqr) (by norm_num) (by linarith) cos_917_gt).1
    change (ang q_star < ang r → 917 / 1000 < ang r - ang q_star) at hg
    rw [hk0_ang, hxr] at hg
    exact hg hlt
  have hx_gap_short_right : ∀ (i : Fin 7), i < k0 → (917 : ℝ) / 1000 < x k0 - x i := by
    intro i hi
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem i)
    have hlt : x i < x k0 := hLlt i k0 hi
    have hqr : q_star ≠ q := fun h => by rw [← hxq, ← hk0_ang, h] at hlt; exact lt_irrefl _ hlt
    have hcomm_in : ⟪dir q, dir q_star⟫_ℝ ≤ 608 / 1000 := by
      rw [real_inner_comm]; exact hinner_short q hq hqr
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm q_star hq_star)
      hcomm_in (by norm_num) (by linarith) cos_917_gt).1
    change (ang q < ang q_star → 917 / 1000 < ang q_star - ang q) at hg
    rw [hxq, hk0_ang] at hg
    exact hg hlt
  have hwrap_short_0 : k0 = 0 → (917 : ℝ) / 1000 < (x 0 + 2 * Real.pi) - x 6 := by
    intro hk0
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem 6)
    have hlt : x 0 < x 6 := hLlt 0 6 (by decide)
    have hx0 : ang q_star = x 0 := by rwa [hk0] at hk0_ang
    have hqr : q_star ≠ r := fun h => by rw [← hx0, ← hxr, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q_star hq_star) (hdir_norm r hr)
      (hinner_short r hr hqr) (by norm_num) (by linarith) cos_917_gt).2
    change (ang q_star < ang r → 917 / 1000 < (ang q_star + 2 * Real.pi) - ang r) at hg
    rw [hx0, hxr] at hg
    exact hg hlt
  have hwrap_short_6 : k0 = 6 → (917 : ℝ) / 1000 < (x 0 + 2 * Real.pi) - x 6 := by
    intro hk6
    obtain ⟨q, hq, hxq⟩ := Finset.mem_image.mp (hLmem 0)
    have hlt : x 0 < x 6 := hLlt 0 6 (by decide)
    have hx6 : ang q_star = x 6 := by rwa [hk6] at hk0_ang
    have hqr : q_star ≠ q := fun h => by rw [← hxq, ← hx6, h] at hlt; exact lt_irrefl _ hlt
    have hcomm_in : ⟪dir q, dir q_star⟫_ℝ ≤ 608 / 1000 := by
      rw [real_inner_comm]; exact hinner_short q hq hqr
    have hg := (arg_gap_gt_of_inner_le (hdir_norm q hq) (hdir_norm q_star hq_star)
      hcomm_in (by norm_num) (by linarith) cos_917_gt).2
    change (ang q < ang q_star → 917 / 1000 < (ang q + 2 * Real.pi) - ang q_star) at hg
    rw [hxq, hx6] at hg
    exact hg hlt
  have g0 := hx_gap_base 0 1 (by decide)
  have g1 := hx_gap_base 1 2 (by decide)
  have g2 := hx_gap_base 2 3 (by decide)
  have g3 := hx_gap_base 3 4 (by decide)
  have g4 := hx_gap_base 4 5 (by decide)
  have g5 := hx_gap_base 5 6 (by decide)
  fin_cases k0
  · have s1 := hx_gap_short_left 1 (by decide)
    have s2 := hwrap_short_0 rfl
    linarith
  · have s1 := hx_gap_short_right 0 (by decide)
    have s2 := hx_gap_short_left 2 (by decide)
    linarith
  · have s1 := hx_gap_short_right 1 (by decide)
    have s2 := hx_gap_short_left 3 (by decide)
    linarith
  · have s1 := hx_gap_short_right 2 (by decide)
    have s2 := hx_gap_short_left 4 (by decide)
    linarith
  · have s1 := hx_gap_short_right 3 (by decide)
    have s2 := hx_gap_short_left 5 (by decide)
    linarith
  · have s1 := hx_gap_short_right 4 (by decide)
    have s2 := hx_gap_short_left 6 (by decide)
    linarith
  · have s1 := hx_gap_short_right 5 (by decide)
    have s2 := hwrap_short_6 rfl
    linarith

/- ### Part 4: Rectangular cap volume bound for `dist p q >= 11 / 10` -/

lemma far_neighbor_cap_volume_le {p q : ℝ²} (hd : (11 : ℝ) / 10 ≤ dist p q) :
    volume (Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p}) ≤
      ENNReal.ofReal (108 / 10000) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let d : ℝ := dist p q
  have hd_pos : 0 < d := by linarith
  let u : ℝ² := d⁻¹ • (q - p)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_comm q p,
      inv_mul_cancel₀ hd_pos.ne']
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  let rotInvLin : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun z => WithLp.toLp 2 ![u 0 * z 0 + u 1 * z 1, -u 1 * z 0 + u 0 * z 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let rotLin : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun y => WithLp.toLp 2 ![u 0 * y 0 - u 1 * y 1, u 1 * y 0 + u 0 * y 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let rotInv : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
    { rotInvLin with
      invFun := rotLin
      left_inv := fun z => by
        ext i; fin_cases i <;> simp [rotInvLin, rotLin]
        · linear_combination z 0 * hu_sq
        · linear_combination z 1 * hu_sq
      right_inv := fun y => by
        ext i; fin_cases i <;> simp [rotInvLin, rotLin]
        · linear_combination y 0 * hu_sq
        · linear_combination y 1 * hu_sq
      norm_map' := fun z => by
        change ‖rotInvLin z‖ = ‖z‖
        have hsq : ‖rotInvLin z‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [rotInvLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          linear_combination (z 0 ^ 2 + z 1 ^ 2) * hu_sq
        nlinarith [norm_nonneg (rotInvLin z), norm_nonneg z] }
  let fromEuc : ℝ² → ℝ × ℝ :=
    MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp ∘ rotInv ∘ (fun x : ℝ² => x - p)
  have hmp : MeasurePreserving fromEuc volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      ((PiLp.volume_preserving_ofLp (Fin 2)).comp
        (rotInv.measurePreserving.comp (measurePreserving_sub_right volume p)))
  let rect : Set (ℝ × ℝ) := Set.Icc (11 / 20 : ℝ) (58 / 100) ×ˢ Set.Icc (-18 / 100 : ℝ) (18 / 100)
  have hrect_meas : MeasurableSet rect := measurableSet_Icc.prod measurableSet_Icc
  have hsub : Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p} ⊆ fromEuc ⁻¹' rect := by
    intro x ⟨hxb, hxd⟩
    change fromEuc x ∈ rect
    have hnorm_lt : ‖x - p‖ < 1 / Real.sqrt 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hxb
    have hrot_norm : ‖rotInv (x - p)‖ = ‖x - p‖ := rotInv.norm_map (x - p)
    have hw_sq : (fromEuc x).1 ^ 2 + (fromEuc x).2 ^ 2 < 1 / 3 := by
      have h1 : (fromEuc x).1 ^ 2 + (fromEuc x).2 ^ 2 = ‖rotInv (x - p)‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        simp [fromEuc, Real.norm_eq_abs, sq_abs]
      have h13 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
      rw [h1, hrot_norm]
      nlinarith [norm_nonneg (x - p)]
    have hw1_lo : (11 : ℝ) / 20 ≤ (fromEuc x).1 := by
      have hdsq : dist x q ^ 2 ≤ dist x p ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]) hxd
      have hsplit : x - q = (x - p) - (q - p) := by abel
      rw [dist_eq_norm, dist_eq_norm, hsplit, norm_sub_sq_real] at hdsq
      have hqp_sq : ‖q - p‖ ^ 2 = d ^ 2 := by rw [← dist_eq_norm, dist_comm]
      have hinner_ge : d ^ 2 ≤ 2 * ⟪x - p, q - p⟫_ℝ := by linarith
      have hqp_eq : q - p = d • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [hqp_eq, inner_smul_right] at hinner_ge
      have hdot_ge : d / 2 ≤ ⟪x - p, u⟫_ℝ := by nlinarith
      have h_w1 : (fromEuc x).1 = ⟪x - p, u⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [fromEuc, rotInv, rotInvLin, dotProduct, Fin.sum_univ_two, mul_comm]
      linarith
    have hw1_hi : (fromEuc x).1 ≤ 58 / 100 := by
      have h1 : (fromEuc x).1 ^ 2 < (58 / 100 : ℝ) ^ 2 := by
        have : (1 / 3 : ℝ) < (58 / 100) ^ 2 := by norm_num
        nlinarith [sq_nonneg (fromEuc x).2]
      nlinarith
    have hw2_sq : (fromEuc x).2 ^ 2 ≤ (18 / 100 : ℝ) ^ 2 := by
      have h11 : (11 / 20 : ℝ) ^ 2 ≤ (fromEuc x).1 ^ 2 := by nlinarith
      nlinarith
    have hw2_abs : |(fromEuc x).2| ≤ 18 / 100 := by
      have h := Real.sqrt_le_sqrt hw2_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num)] at h
    have hw2_bds := abs_le.mp hw2_abs
    exact ⟨⟨hw1_lo, hw1_hi⟩, ⟨by linarith [hw2_bds.1], hw2_bds.2⟩⟩
  have hvol_rect : volume rect = ENNReal.ofReal (108 / 10000) := by
    dsimp only [rect]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  calc volume (Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p})
      ≤ volume (fromEuc ⁻¹' rect) := measure_mono hsub
    _ = volume rect := hmp.measure_preimage hrect_meas.nullMeasurableSet
    _ = ENNReal.ofReal (108 / 10000) := hvol_rect

end Erdos99FejesTothLocal

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H2_R1.H1 := by
  classical
  intro A hsep p hp
  let Nlt : Finset ℝ² := (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)
  by_cases hle6 : Nlt.card ≤ 6
  · have hft := OMA.R_Erdos99_erdos_99_R3_H2_R1.fejes_toth_cap_voronoi_bound A hsep p hp
    have hcap_nonneg : 0 ≤ Real.pi / 18 - Real.sqrt 3 / 12 := by
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hs3_lt : Real.sqrt 3 < 174 / 100 := by
        have : (174 / 100 : ℝ) ^ 2 > 3 := by norm_num
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linarith
    have hc6 : (Nlt.card : ℝ) ≤ 6 := by exact_mod_cast hle6
    have hmul : (Nlt.card : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12) ≤
        6 * (Real.pi / 18 - Real.sqrt 3 / 12) :=
      mul_le_mul_of_nonneg_right hc6 hcap_nonneg
    change Real.pi / 3 - (Nlt.card : ℝ) * (Real.pi / 18 - Real.sqrt 3 / 12) ≤ _ at hft
    linarith
  · have hle7 : Nlt.card ≤ 7 := Erdos99FejesTothLocal.near_degree_le_seven A hsep p hp
    have hcard7 : Nlt.card = 7 := by omega
    have hall_far : ∀ q ∈ Nlt, (11 : ℝ) / 10 ≤ dist p q :=
      Erdos99FejesTothLocal.seven_near_neighbors_ge_11_div_10 A hsep p hp hcard7
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let B0 : Set ℝ² := Metric.ball p (1 / Real.sqrt 3)
    let Vp : Set ℝ² := B0 ∩ ⋂ q ∈ A.erase p, {x : ℝ² | dist x p < dist x q}
    let cap : ℝ² → Set ℝ² := fun q => B0 ∩ {x : ℝ² | dist x q ≤ dist x p}
    have hcover : B0 ⊆ Vp ∪ ⋃ q ∈ Nlt, cap q := by
      intro x hxB
      by_cases hxV : x ∈ Vp
      · exact Or.inl hxV
      · right
        have hxp : dist x p < 1 / Real.sqrt 3 := Metric.mem_ball.mp hxB
        have hnot_all : ¬ ∀ q ∈ A.erase p, dist x p < dist x q := fun hall =>
          hxV ⟨hxB, Set.mem_iInter₂.mpr (fun q hq => hall q hq)⟩
        push Not at hnot_all
        obtain ⟨q, hq_er, hq_le⟩ := hnot_all
        have hpq_lt : dist p q < 2 / Real.sqrt 3 := by
          have htri : dist p q ≤ dist p x + dist x q := dist_triangle p x q
          rw [dist_comm p x] at htri
          have htwo : 1 / Real.sqrt 3 + 1 / Real.sqrt 3 = 2 / Real.sqrt 3 := by ring
          linarith
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hq_er, hpq_lt⟩) ⟨hxB, hq_le⟩
    have hVp_fin : volume Vp ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
    have hB0_vol : volume B0 = ENNReal.ofReal (Real.pi / 3) := by
      rw [OMA.R_Erdos99_erdos_99_R3.planar_ball_volume (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 3)]
      congr 1
      have : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
      rw [this]; ring
    have hcap_le : ∀ q ∈ Nlt, volume (cap q) ≤ ENNReal.ofReal (108 / 10000) := fun q hq =>
      Erdos99FejesTothLocal.far_neighbor_cap_volume_le (hall_far q hq)
    have hvol_le : ENNReal.ofReal (Real.pi / 3) ≤
        volume Vp + ENNReal.ofReal (7 * (108 / 10000 : ℝ)) := by
      calc ENNReal.ofReal (Real.pi / 3)
          = volume B0 := hB0_vol.symm
        _ ≤ volume (Vp ∪ ⋃ q ∈ Nlt, cap q) := measure_mono hcover
        _ ≤ volume Vp + volume (⋃ q ∈ Nlt, cap q) := measure_union_le _ _
        _ ≤ volume Vp + ∑ q ∈ Nlt, volume (cap q) := by
            gcongr; exact MeasureTheory.measure_biUnion_finset_le Nlt cap
        _ ≤ volume Vp + ∑ _q ∈ Nlt, ENNReal.ofReal (108 / 10000) := by
            gcongr with q hq; exact hcap_le q hq
        _ = volume Vp + ENNReal.ofReal (7 * (108 / 10000 : ℝ)) := by
            rw [Finset.sum_const, hcard7, nsmul_eq_mul]
            congr 1
            rw [Nat.cast_ofNat, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    have hrhs_fin : volume Vp + ENNReal.ofReal (7 * (108 / 10000 : ℝ)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hVp_fin, ENNReal.ofReal_ne_top⟩
    have htr := ENNReal.toReal_mono hrhs_fin hvol_le
    rw [ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add hVp_fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)] at htr
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hs3_lt : Real.sqrt 3 < 174 / 100 := by
      have : (174 / 100 : ℝ) ^ 2 > 3 := by norm_num
      nlinarith
    change Real.sqrt 3 / 2 ≤ (volume Vp).toReal
    linarith

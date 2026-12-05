import OMAStatements.S_oeis_a225919

open OMA.S_oeis_a225919

namespace A225919Proof

/-- Shifted sequence `u n = a 4 n + 4`, satisfying a 3-term inhomogeneous recurrence. -/
private def u : ℕ → ℤ
  | 0 => 5
  | 1 => 15
  | 2 => 44
  | n + 3 => 3 * u (n + 2) - u (n + 1) + 2 * u n + 1

private lemma u_rec (n : ℕ) : u (n + 3) = 3 * u (n + 2) - u (n + 1) + 2 * u n + 1 := rfl

private lemma u_rec4 (n : ℕ) :
    u (n + 4) = 4 * u (n + 3) - 4 * u (n + 2) + 3 * u (n + 1) - 2 * u n := by
  have h1 : u (n + 4) = 3 * u (n + 3) - u (n + 2) + 2 * u (n + 1) + 1 := u_rec (n + 1)
  have h0 : u (n + 3) = 3 * u (n + 2) - u (n + 1) + 2 * u n + 1 := u_rec n
  omega

private lemma u_grow (n : ℕ) : 5 ≤ u n ∧ 2 * u n ≤ u (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨by decide, by decide⟩
    | 1 => exact ⟨by decide, by decide⟩
    | 2 => exact ⟨by decide, by decide⟩
    | k + 3 =>
      have h0 : 5 ≤ u k ∧ 2 * u k ≤ u (k + 1) := ih k (by omega)
      have h1 : 5 ≤ u (k + 1) ∧ 2 * u (k + 1) ≤ u (k + 2) := ih (k + 1) (by omega)
      have h2 : 5 ≤ u (k + 2) ∧ 2 * u (k + 2) ≤ u (k + 3) := ih (k + 2) (by omega)
      have hr3 : u (k + 3) = 3 * u (k + 2) - u (k + 1) + 2 * u k + 1 := u_rec k
      have hr4 : u (k + 3 + 1) = 3 * u (k + 3) - u (k + 2) + 2 * u (k + 1) + 1 := u_rec (k + 1)
      constructor <;> omega

private lemma u_ge_five (n : ℕ) : 5 ≤ u n := (u_grow n).1

private lemma u_strictMono (n : ℕ) : u n < u (n + 1) := by
  have h := u_grow n
  omega

private lemma u_ge_15 {n : ℕ} (hn : 1 ≤ n) : 15 ≤ u n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have h1 := ih (by omega)
      have h2 := u_strictMono (m + 1)
      omega

private def xSeq (n : ℕ) : ℕ := (u n - 4).toNat

private lemma xSeq_add_four (n : ℕ) : (xSeq n : ℤ) + 4 = u n := by
  unfold xSeq
  have h := u_ge_five n
  omega

private lemma xSeq_pos (n : ℕ) : 1 ≤ xSeq n := by
  have h1 := xSeq_add_four n
  have h2 := u_ge_five n
  omega

private lemma xSeq_zero : xSeq 0 = 1 := by decide
private lemma xSeq_one : xSeq 1 = 11 := by decide
private lemma xSeq_two : xSeq 2 = 40 := by decide

private lemma xSeq_rec4 (n : ℕ) :
    (xSeq (n + 4) : ℚ) =
      4 * (xSeq (n + 3) : ℚ) - 4 * (xSeq (n + 2) : ℚ) +
        3 * (xSeq (n + 1) : ℚ) - 2 * (xSeq n : ℚ) := by
  have h4 : (xSeq (n + 4) : ℤ) + 4 = u (n + 4) := xSeq_add_four (n + 4)
  have h3 : (xSeq (n + 3) : ℤ) + 4 = u (n + 3) := xSeq_add_four (n + 3)
  have h2 : (xSeq (n + 2) : ℤ) + 4 = u (n + 2) := xSeq_add_four (n + 2)
  have h1 : (xSeq (n + 1) : ℤ) + 4 = u (n + 1) := xSeq_add_four (n + 1)
  have h0 : (xSeq n : ℤ) + 4 = u n := xSeq_add_four n
  have hrec := u_rec4 n
  have hz : (xSeq (n + 4) : ℤ) =
      4 * (xSeq (n + 3) : ℤ) - 4 * (xSeq (n + 2) : ℤ) +
        3 * (xSeq (n + 1) : ℤ) - 2 * (xSeq n : ℤ) := by omega
  exact_mod_cast hz

/-- Auxiliary real sequence `vR n = 3 * u n + 1`, satisfying a homogeneous 3-term recurrence. -/
private def vR (n : ℕ) : ℝ := 3 * (u n : ℝ) + 1

private lemma vR_rec (n : ℕ) :
    vR (n + 3) = 3 * vR (n + 2) - vR (n + 1) + 2 * vR n := by
  unfold vR
  have h : (u (n + 3) : ℝ) = 3 * (u (n + 2) : ℝ) - (u (n + 1) : ℝ) + 2 * (u n : ℝ) + 1 := by
    exact_mod_cast u_rec n
  linarith

private lemma vR_ge_46 {n : ℕ} (hn : 1 ≤ n) : (46 : ℝ) ≤ vR n := by
  unfold vR
  have h : (15 : ℝ) ≤ (u n : ℝ) := by exact_mod_cast u_ge_15 hn
  linarith

private lemma exists_root :
    ∃ r : ℝ, (289328 / 100000 : ℝ) ≤ r ∧ r ≤ (289330 / 100000 : ℝ) ∧
      r ^ 3 - 3 * r ^ 2 + r - 2 = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 3 - 3 * x ^ 2 + x - 2
  have hcont : ContinuousOn f (Set.Icc (289328 / 100000 : ℝ) (289330 / 100000 : ℝ)) := by
    fun_prop
  have ha : f (289328 / 100000 : ℝ) ≤ 0 := by
    dsimp [f]; norm_num
  have hb : 0 ≤ f (289330 / 100000 : ℝ) := by
    dsimp [f]; norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (f (289328 / 100000 : ℝ)) (f (289330 / 100000 : ℝ)) := ⟨ha, hb⟩
  have hle : (289328 / 100000 : ℝ) ≤ (289330 / 100000 : ℝ) := by norm_num
  obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := intermediate_value_Icc hle hcont h0
  exact ⟨r, hr1, hr2, hr0⟩

private lemma err_rec (r : ℝ) (hr_ne : r ≠ 0) (hr_root : r ^ 3 - 3 * r ^ 2 + r - 2 = 0)
    (n : ℕ) :
    (vR (n + 3) - r * vR (n + 2)) =
      (3 - r) * (vR (n + 2) - r * vR (n + 1)) - (2 / r) * (vR (n + 1) - r * vR n) := by
  have hv := vR_rec n
  field_simp [hr_ne]
  linear_combination r * hv - vR (n + 1) * hr_root

private lemma err_bound (r : ℝ)
    (hr1 : (289328 / 100000 : ℝ) ≤ r) (hr2 : r ≤ (289330 / 100000 : ℝ))
    (hr_root : r ^ 3 - 3 * r ^ 2 + r - 2 = 0) :
    ∀ n : ℕ, 1 ≤ n → |vR (n + 1) - r * vR n| ≤ 1 / 5 := by
  have hr_pos : 0 < r := by linarith
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hsum : (3 - r) + 2 / r ≤ 1 := by
    have h1 : 2 ≤ r * (r - 2) := by nlinarith only [hr1]
    have h2 : 2 / r ≤ r - 2 := (div_le_iff₀ hr_pos).2 (by linarith)
    linarith
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 =>
      have hv1 : vR 1 = 46 := by unfold vR; norm_num [u]
      have hv2 : vR 2 = 133 := by unfold vR; norm_num [u]
      rw [hv1, hv2, abs_le]
      constructor <;> linarith
    | 2 =>
      have hv2 : vR 2 = 133 := by unfold vR; norm_num [u]
      have hv3 : vR 3 = 385 := by unfold vR; norm_num [u]
      rw [hv2, hv3, abs_le]
      constructor <;> linarith
    | k + 3 =>
      have h1 := ih (k + 2) (by omega) (by omega)
      have h0 := ih (k + 1) (by omega) (by omega)
      have hrec := err_rec r hr_ne hr_root (k + 1)
      have h3r : 0 ≤ 3 - r := by linarith
      have h2r : 0 ≤ 2 / r := by positivity
      calc
        |vR (k + 4) - r * vR (k + 3)|
            = |(3 - r) * (vR (k + 3) - r * vR (k + 2)) -
                (2 / r) * (vR (k + 2) - r * vR (k + 1))| := by
              simpa [Nat.add_assoc] using congrArg abs hrec
        _ ≤ |(3 - r) * (vR (k + 3) - r * vR (k + 2))| +
              |(2 / r) * (vR (k + 2) - r * vR (k + 1))| := abs_sub _ _
        _ = (3 - r) * |vR (k + 3) - r * vR (k + 2)| +
              (2 / r) * |vR (k + 2) - r * vR (k + 1)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h3r, abs_of_nonneg h2r]
        _ ≤ (3 - r) * (1 / 5) + (2 / r) * (1 / 5) := by
              nlinarith only [h3r, h2r, h1, h0]
        _ = ((3 - r) + 2 / r) * (1 / 5) := by ring
        _ ≤ 1 * (1 / 5) := by nlinarith only [hsum]
        _ = 1 / 5 := by ring

/-- Elementary bounds on `log ((1 + t) / (1 - t))` for `0 < t ≤ 1 / 4`. -/
private lemma log_ratio_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    2 * t < Real.log ((1 + t) / (1 - t)) ∧
      Real.log ((1 + t) / (1 - t)) ≤ 2 * t + 4 / 5 * t ^ 3 := by
  have h1 : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 4),
      HasDerivAt (fun x => Real.log ((1 + x) / (1 - x)) - 2 * x)
        (2 * s ^ 2 / (1 - s ^ 2)) s := by
    intro s hs
    have hs1 : 0 < 1 + s := by linarith [hs.1]
    have hs2 : 0 < 1 - s := by linarith [hs.2]
    have hlog1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s := by
      simpa using (hasDerivAt_id s |>.const_add 1).log (ne_of_gt hs1)
    have hlog2 : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - s)) s := by
      simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).log (ne_of_gt hs2)
    have heq : (fun x => Real.log ((1 + x) / (1 - x)) - 2 * x) =ᶠ[nhds s]
        (fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x) := by
      filter_upwards [eventually_lt_nhds (show s < 1 by linarith [hs.2]),
        eventually_gt_nhds (show (-1 : ℝ) < s by linarith [hs.1])] with x hx1 hx2
      rw [Real.log_div (by linarith) (by linarith)]
    have hsub := (hlog1.sub hlog2).sub ((hasDerivAt_id s).const_mul 2)
    have hval : 1 / (1 + s) - (-1) / (1 - s) - 2 * 1 = 2 * s ^ 2 / (1 - s ^ 2) := by
      have h12 : 1 - s ^ 2 ≠ 0 := by nlinarith only [hs.1, hs.2]
      field_simp [ne_of_gt hs1, ne_of_gt hs2, h12]
      ring
    rw [hval] at hsub
    exact hsub.congr_of_eventuallyEq heq
  have h2 : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 4),
      HasDerivAt (fun x => 2 * x + 4 / 5 * x ^ 3 - Real.log ((1 + x) / (1 - x)))
        (s ^ 2 * (2 / 5 - 12 / 5 * s ^ 2) / (1 - s ^ 2)) s := by
    intro s hs
    have hd1 := h1 s hs
    have hd_poly : HasDerivAt (fun x => 4 / 5 * x ^ 3) (12 / 5 * s ^ 2) s := by
      have hp := (hasDerivAt_pow 3 s).const_mul (4 / 5 : ℝ)
      have heq : (4 / 5 : ℝ) * (↑(3 : ℕ) * s ^ (3 - 1)) = 12 / 5 * s ^ 2 := by
        norm_num; ring
      rwa [heq] at hp
    have hd := hd_poly.sub hd1
    have hval : 12 / 5 * s ^ 2 - 2 * s ^ 2 / (1 - s ^ 2) =
        s ^ 2 * (2 / 5 - 12 / 5 * s ^ 2) / (1 - s ^ 2) := by
      have h12 : 1 - s ^ 2 ≠ 0 := by nlinarith only [hs.1, hs.2]
      field_simp [h12]
      ring
    rw [hval] at hd
    have heq : (fun x => 2 * x + 4 / 5 * x ^ 3 - Real.log ((1 + x) / (1 - x))) =
        (fun x => 4 / 5 * x ^ 3 - (Real.log ((1 + x) / (1 - x)) - 2 * x)) := by
      ext x; ring
    rw [heq]
    exact hd
  constructor
  · have hstrict : StrictMonoOn (fun x => Real.log ((1 + x) / (1 - x)) - 2 * x)
        (Set.Icc (0 : ℝ) (1 / 4)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 4))
      · intro s hs
        exact (h1 s hs).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(h1 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv]
        have hs0 : 0 < s := hs.1
        have hden : 0 < 1 - s ^ 2 := by nlinarith only [hs.1, hs.2]
        have hnum : 0 < 2 * s ^ 2 := by positivity
        exact div_pos hnum hden
    have h0lt := hstrict ⟨le_refl 0, by norm_num⟩ ⟨le_of_lt ht0, ht1⟩ ht0
    simp only [add_zero, sub_zero, div_one, Real.log_one, mul_zero] at h0lt
    linarith
  · have hmono : MonotoneOn (fun x => 2 * x + 4 / 5 * x ^ 3 - Real.log ((1 + x) / (1 - x)))
        (Set.Icc (0 : ℝ) (1 / 4)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
      · intro s hs
        exact (h2 s hs).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (h2 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(h2 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv]
        have hden : 0 < 1 - s ^ 2 := by nlinarith only [hs.1, hs.2]
        have hnum : 0 ≤ s ^ 2 * (2 / 5 - 12 / 5 * s ^ 2) := by
          have : 0 ≤ 2 / 5 - 12 / 5 * s ^ 2 := by nlinarith only [hs.1, hs.2]
          positivity
        exact div_nonneg hnum (le_of_lt hden)
    have h0le := hmono ⟨le_refl 0, by norm_num⟩ ⟨le_of_lt ht0, ht1⟩ (le_of_lt ht0)
    simp only [mul_zero, zero_pow (by norm_num : 3 ≠ 0), add_zero, sub_zero, div_one,
      Real.log_one] at h0le
    linarith

private lemma step_log_bound (k : ℕ) (hk : 2 ≤ k) :
    (1 : ℝ) / (k : ℝ) < Real.log (((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2)) ∧
      Real.log (((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2)) ≤
        (1 : ℝ) / (k : ℝ) + 1 / (10 * (k : ℝ) ^ 3) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  let t : ℝ := 1 / (2 * (k : ℝ))
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 4 := by
    dsimp [t]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hrat : (1 + t) / (1 - t) = ((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2) := by
    dsimp [t]
    have h1 : (k : ℝ) - 1 / 2 ≠ 0 := by linarith
    have h2 : 1 - 1 / (2 * (k : ℝ)) ≠ 0 := by
      have : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := ht1
      linarith
    field_simp [ne_of_gt hk_pos, h1, h2]
  have h2t : 2 * t = 1 / (k : ℝ) := by
    dsimp [t]; field_simp [ne_of_gt hk_pos]
  have h45 : 4 / 5 * t ^ 3 = 1 / (10 * (k : ℝ) ^ 3) := by
    dsimp [t]; field_simp [ne_of_gt hk_pos]; ring
  have hb := log_ratio_bounds ht0 ht1
  rw [hrat, h2t, h45] at hb
  exact hb

private lemma inv_ten_cube_le_diff_sq (k : ℕ) (hk : 2 ≤ k) :
    (1 : ℝ) / (10 * (k : ℝ) ^ 3) ≤
      1 / (10 * ((k : ℝ) - 1) ^ 2) - 1 / (10 * (k : ℝ) ^ 2) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hkR]

/-- Two-sided bound on `harmonic b - harmonic a` via `log ((b + 1/2) / (a + 1/2))`. -/
private lemma harmonic_diff_bounds (a b : ℕ) (ha : 2 ≤ a) (hab : a < b) :
    Real.log (((b : ℝ) + 1 / 2) / ((a : ℝ) + 1 / 2)) - 1 / (10 * (a : ℝ) ^ 2) ≤
        ((harmonic b : ℚ) : ℝ) - ((harmonic a : ℚ) : ℝ) ∧
      ((harmonic b : ℚ) : ℝ) - ((harmonic a : ℚ) : ℝ) <
        Real.log (((b : ℝ) + 1 / 2) / ((a : ℝ) + 1 / 2)) := by
  suffices h : ∀ d : ℕ, 1 ≤ d →
      Real.log ((((a + d : ℕ) : ℝ) + 1 / 2) / ((a : ℝ) + 1 / 2)) -
          (1 / (10 * (a : ℝ) ^ 2) - 1 / (10 * ((a + d : ℕ) : ℝ) ^ 2)) ≤
        ((harmonic (a + d) : ℚ) : ℝ) - ((harmonic a : ℚ) : ℝ) ∧
      ((harmonic (a + d) : ℚ) : ℝ) - ((harmonic a : ℚ) : ℝ) <
        Real.log ((((a + d : ℕ) : ℝ) + 1 / 2) / ((a : ℝ) + 1 / 2)) by
    have hd : 1 ≤ b - a := by omega
    have hba : a + (b - a) = b := by omega
    have res := h (b - a) hd
    rw [hba] at res
    have hpos : (0 : ℝ) ≤ 1 / (10 * (b : ℝ) ^ 2) := by positivity
    exact ⟨by linarith [res.1], res.2⟩
  intro d hd
  induction d with
  | zero => omega
  | succ m ih =>
    have hstep := step_log_bound (a + m + 1) (by omega)
    have hcube := inv_ten_cube_le_diff_sq (a + m + 1) (by omega)
    have hharm : ((harmonic (a + (m + 1)) : ℚ) : ℝ) =
        ((harmonic (a + m) : ℚ) : ℝ) + 1 / ((a + m + 1 : ℕ) : ℝ) := by
      have hs : a + (m + 1) = (a + m) + 1 := by omega
      rw [hs, harmonic_succ]
      push_cast
      rw [one_div]
    have hcast1 : (((a + m + 1 : ℕ) : ℝ) - 1) = ((a + m : ℕ) : ℝ) := by
      push_cast; ring
    have hcast2 : (((a + m + 1 : ℕ) : ℝ) - 1 / 2) = (((a + m : ℕ) : ℝ) + 1 / 2) := by
      push_cast; ring
    have hcast3 : (((a + (m + 1) : ℕ) : ℝ)) = ((a + m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast1] at hcube
    cases m with
    | zero =>
      simp only [Nat.add_zero] at hstep hcube hharm hcast2 ⊢
      rw [hharm]
      have hsub : ((harmonic a : ℚ) : ℝ) + 1 / ((a + 1 : ℕ) : ℝ) - ((harmonic a : ℚ) : ℝ) =
          1 / ((a + 1 : ℕ) : ℝ) := by ring
      rw [hsub]
      rw [hcast2] at hstep
      constructor
      · linarith [hstep.2, hcube]
      · exact hstep.1
    | succ k =>
      have ih' := ih (by omega)
      have hlog_add :
          Real.log ((((a + (k + 1 + 1) : ℕ) : ℝ) + 1 / 2) / ((a : ℝ) + 1 / 2)) =
            Real.log ((((a + (k + 1) : ℕ) : ℝ) + 1 / 2) / ((a : ℝ) + 1 / 2)) +
              Real.log ((((a + (k + 1) + 1 : ℕ) : ℝ) + 1 / 2) /
                (((a + (k + 1) + 1 : ℕ) : ℝ) - 1 / 2)) := by
        rw [hcast2, hcast3, ← Real.log_mul]
        · congr 1
          have hne : ((a + (k + 1) : ℕ) : ℝ) + 1 / 2 ≠ 0 := by positivity
          have hne2 : (a : ℝ) + 1 / 2 ≠ 0 := by positivity
          field_simp [hne, hne2]
        · positivity
        · positivity
      rw [hharm, hlog_add, hcast3]
      constructor
      · linarith [ih'.1, hstep.2, hcube]
      · linarith [ih'.2, hstep.1]

/-- Elementary two-sided bound on `log (1 - q)` for `q ≤ 1 / 2`. -/
private lemma log_one_sub_bounds {q : ℝ} (hq1 : q ≤ 1 / 2) :
    -q - 2 * q ^ 2 ≤ Real.log (1 - q) ∧ Real.log (1 - q) ≤ -q := by
  have hpos : 0 < 1 - q := by linarith
  constructor
  · have hinv : 0 < (1 - q)⁻¹ := inv_pos.mpr hpos
    have hle := Real.log_le_sub_one_of_pos hinv
    rw [Real.log_inv] at hle
    have hfrac : (1 - q)⁻¹ - 1 ≤ q + 2 * q ^ 2 := by
      have : (1 - q)⁻¹ - 1 = q / (1 - q) := by
        field_simp [ne_of_gt hpos]
        ring
      rw [this, div_le_iff₀ hpos]
      nlinarith only [hq1]
    linarith
  · have hle := Real.log_le_sub_one_of_pos hpos
    linarith

/-- Main analytic step: for `m ≥ 1`, `xSeq (m + 2)` is the exact greedy endpoint after `xSeq (m + 1)`. -/
private lemma main_step_ge_two (r : ℝ)
    (hr1 : (289328 / 100000 : ℝ) ≤ r) (hr2 : r ≤ (289330 / 100000 : ℝ))
    (hr_root : r ^ 3 - 3 * r ^ 2 + r - 2 = 0)
    (m : ℕ) (hm : 1 ≤ m) :
    ((harmonic (xSeq (m + 1) + 4) : ℚ) : ℝ) - ((harmonic (xSeq m + 4) : ℚ) : ℝ) <
        ((harmonic (xSeq (m + 2) + 4) : ℚ) : ℝ) - ((harmonic (xSeq (m + 1) + 4) : ℚ) : ℝ) ∧
      ((harmonic (xSeq (m + 2) + 4) : ℚ) : ℝ) - ((harmonic (xSeq (m + 1) + 4) : ℚ) : ℝ) -
          (((harmonic (xSeq (m + 1) + 4) : ℚ) : ℝ) - ((harmonic (xSeq m + 4) : ℚ) : ℝ)) ≤
        1 / ((xSeq (m + 2) + 4 : ℕ) : ℝ) := by
  have hr_pos : 0 < r := by linarith
  set v0 : ℝ := vR m
  set v1 : ℝ := vR (m + 1)
  set v2 : ℝ := vR (m + 2)
  set e0 : ℝ := v1 - r * v0
  set e1 : ℝ := v2 - r * v1
  have hv0_ge : (46 : ℝ) ≤ v0 := vR_ge_46 hm
  have hv0_pos : (0 : ℝ) < v0 := by linarith
  have he0 : |e0| ≤ 1 / 5 := err_bound r hr1 hr2 hr_root m hm
  have he1 : |e1| ≤ 1 / 5 := err_bound r hr1 hr2 hr_root (m + 1) (by omega)
  have he0_lo : -(1 / 5 : ℝ) ≤ e0 := (abs_le.mp he0).1
  have he0_hi : e0 ≤ 1 / 5 := (abs_le.mp he0).2
  have he1_lo : -(1 / 5 : ℝ) ≤ e1 := (abs_le.mp he1).1
  have he1_hi : e1 ≤ 1 / 5 := (abs_le.mp he1).2
  have hv1_eq : v1 = r * v0 + e0 := by dsimp [e0]; ring
  have hv2_eq : v2 = r * v1 + e1 := by dsimp [e1]; ring
  have hu0_eq : ((xSeq m + 4 : ℕ) : ℝ) = (v0 - 1) / 3 := by
    have h : ((xSeq m + 4 : ℕ) : ℝ) = (u m : ℝ) := by exact_mod_cast xSeq_add_four m
    rw [h]; dsimp [v0, vR]; ring
  have hu1_eq : ((xSeq (m + 1) + 4 : ℕ) : ℝ) = (v1 - 1) / 3 := by
    have h : ((xSeq (m + 1) + 4 : ℕ) : ℝ) = (u (m + 1) : ℝ) := by
      exact_mod_cast xSeq_add_four (m + 1)
    rw [h]; dsimp [v1, vR]; ring
  have hu2_eq : ((xSeq (m + 2) + 4 : ℕ) : ℝ) = (v2 - 1) / 3 := by
    have h : ((xSeq (m + 2) + 4 : ℕ) : ℝ) = (u (m + 2) : ℝ) := by
      exact_mod_cast xSeq_add_four (m + 2)
    rw [h]; dsimp [v2, vR]; ring
  have hv1_lo : (2888 / 1000 : ℝ) * v0 ≤ v1 := by nlinarith only [hv1_eq, hr1, he0_lo, hv0_ge]
  have hv1_hi : v1 ≤ (2898 / 1000 : ℝ) * v0 := by nlinarith only [hv1_eq, hr2, he0_hi, hv0_ge]
  have hv1_pos : (0 : ℝ) < v1 := by nlinarith only [hv1_lo, hv0_pos]
  have hv2_hi : v2 ≤ (840 / 100 : ℝ) * v0 := by
    nlinarith only [hv2_eq, hr2, hr_pos, hv1_hi, hv1_pos, he1_hi, hv0_ge]
  have hu0_lo : (15 / 46 : ℝ) * v0 ≤ ((xSeq m + 4 : ℕ) : ℝ) := by
    rw [hu0_eq]; linarith
  have hu1_lo : (95 / 100 : ℝ) * v0 ≤ ((xSeq (m + 1) + 4 : ℕ) : ℝ) := by
    rw [hu1_eq]; linarith
  have hu2_hi : ((xSeq (m + 2) + 4 : ℕ) : ℝ) ≤ (280 / 100 : ℝ) * v0 := by
    rw [hu2_eq]; linarith
  have hu2_pos : (0 : ℝ) < ((xSeq (m + 2) + 4 : ℕ) : ℝ) := by
    have := xSeq_pos (m + 2); positivity
  have ha0 : 2 ≤ xSeq m + 4 := by have := xSeq_pos m; omega
  have hab0 : xSeq m + 4 < xSeq (m + 1) + 4 := by
    have h1 := xSeq_add_four m
    have h2 := xSeq_add_four (m + 1)
    have h3 : u m < u (m + 1) := u_strictMono m
    omega
  have ha1 : 2 ≤ xSeq (m + 1) + 4 := by have := xSeq_pos (m + 1); omega
  have hab1 : xSeq (m + 1) + 4 < xSeq (m + 2) + 4 := by
    have h1 := xSeq_add_four (m + 1)
    have h2 := xSeq_add_four (m + 2)
    have h3 : u (m + 1) < u (m + 2) := u_strictMono (m + 1)
    omega
  have hb0 := harmonic_diff_bounds (xSeq m + 4) (xSeq (m + 1) + 4) ha0 hab0
  have hb1 := harmonic_diff_bounds (xSeq (m + 1) + 4) (xSeq (m + 2) + 4) ha1 hab1
  set q0 : ℝ := (r - 1 - 2 * e0) / (r * (2 * v0 + 1))
  set q1 : ℝ := (r - 1 - 2 * e1) / (r * (2 * v1 + 1))
  have hrat0 :
      (((xSeq (m + 1) + 4 : ℕ) : ℝ) + 1 / 2) / (((xSeq m + 4 : ℕ) : ℝ) + 1 / 2) =
        r * (1 - q0) := by
    rw [hu0_eq, hu1_eq]
    have h1 : (v0 - 1) / 3 + 1 / 2 = (2 * v0 + 1) / 6 := by ring
    have h2 : (v1 - 1) / 3 + 1 / 2 = (2 * v1 + 1) / 6 := by ring
    rw [h1, h2]
    dsimp [q0]
    have hden1 : 2 * v0 + 1 ≠ 0 := by linarith
    have hden2 : r * (2 * v0 + 1) ≠ 0 := by positivity
    field_simp [hden1, hden2]
    linarith [hv1_eq]
  have hrat1 :
      (((xSeq (m + 2) + 4 : ℕ) : ℝ) + 1 / 2) / (((xSeq (m + 1) + 4 : ℕ) : ℝ) + 1 / 2) =
        r * (1 - q1) := by
    rw [hu1_eq, hu2_eq]
    have h1 : (v1 - 1) / 3 + 1 / 2 = (2 * v1 + 1) / 6 := by ring
    have h2 : (v2 - 1) / 3 + 1 / 2 = (2 * v2 + 1) / 6 := by ring
    rw [h1, h2]
    dsimp [q1]
    have hden1 : 2 * v1 + 1 ≠ 0 := by linarith
    have hden2 : r * (2 * v1 + 1) ≠ 0 := by positivity
    field_simp [hden1, hden2]
    linarith [hv2_eq]
  have hq0_lo : (255 / 1000 : ℝ) / v0 ≤ q0 := by
    dsimp [q0]
    rw [div_le_div_iff₀ hv0_pos (by positivity)]
    nlinarith only [hr1, hr2, he0_hi, hv0_ge]
  have hq0_hi : q0 ≤ (397 / 1000 : ℝ) / v0 := by
    dsimp [q0]
    rw [div_le_div_iff₀ (by positivity) hv0_pos]
    nlinarith only [hr1, hr2, he0_lo, hv0_ge]
  have hq1_lo : (88 / 1000 : ℝ) / v0 ≤ q1 := by
    dsimp [q1]
    rw [div_le_div_iff₀ hv0_pos (by positivity)]
    nlinarith only [hr1, hr2, he1_hi, hv1_hi, hv0_ge]
  have hq1_hi : q1 ≤ (138 / 1000 : ℝ) / v0 := by
    dsimp [q1]
    rw [div_le_div_iff₀ (by positivity) hv0_pos]
    nlinarith only [hr1, hr2, he1_lo, hv1_lo, hv0_ge]
  have hq0_nonneg : 0 ≤ q0 := le_trans (by positivity) hq0_lo
  have hq0_le_half : q0 ≤ 1 / 2 := by
    have : (397 / 1000 : ℝ) / v0 ≤ 1 / 2 := by
      rw [div_le_iff₀ hv0_pos]; linarith
    exact le_trans hq0_hi this
  have hq1_nonneg : 0 ≤ q1 := le_trans (by positivity) hq1_lo
  have hq1_le_half : q1 ≤ 1 / 2 := by
    have : (138 / 1000 : ℝ) / v0 ≤ 1 / 2 := by
      rw [div_le_iff₀ hv0_pos]; linarith
    exact le_trans hq1_hi this
  have hlog0 :
      Real.log ((((xSeq (m + 1) + 4 : ℕ) : ℝ) + 1 / 2) / (((xSeq m + 4 : ℕ) : ℝ) + 1 / 2)) =
        Real.log r + Real.log (1 - q0) := by
    rw [hrat0, Real.log_mul (ne_of_gt hr_pos) (by linarith)]
  have hlog1 :
      Real.log ((((xSeq (m + 2) + 4 : ℕ) : ℝ) + 1 / 2) / (((xSeq (m + 1) + 4 : ℕ) : ℝ) + 1 / 2)) =
        Real.log r + Real.log (1 - q1) := by
    rw [hrat1, Real.log_mul (ne_of_gt hr_pos) (by linarith)]
  rw [hlog0] at hb0
  rw [hlog1] at hb1
  have hl0 := log_one_sub_bounds hq0_le_half
  have hl1 := log_one_sub_bounds hq1_le_half
  have hq0_sq : 2 * q0 ^ 2 ≤ (7 / 1000 : ℝ) / v0 := by
    have h1 : q0 ^ 2 ≤ ((397 / 1000 : ℝ) / v0) ^ 2 := by
      nlinarith only [hq0_nonneg, hq0_hi]
    have h2 : 2 * ((397 / 1000 : ℝ) / v0) ^ 2 ≤ (7 / 1000 : ℝ) / v0 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) hv0_pos]
      nlinarith only [hv0_ge]
    linarith
  have hq1_sq : 2 * q1 ^ 2 ≤ (1 / 1000 : ℝ) / v0 := by
    have h1 : q1 ^ 2 ≤ ((138 / 1000 : ℝ) / v0) ^ 2 := by
      nlinarith only [hq1_nonneg, hq1_hi]
    have h2 : 2 * ((138 / 1000 : ℝ) / v0) ^ 2 ≤ (1 / 1000 : ℝ) / v0 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) hv0_pos]
      nlinarith only [hv0_ge]
    linarith
  have herr0 : 1 / (10 * ((xSeq m + 4 : ℕ) : ℝ) ^ 2) ≤ (21 / 1000 : ℝ) / v0 := by
    rw [div_le_div_iff₀ (by positivity) hv0_pos]
    have hsq : ((15 / 46 : ℝ) * v0) ^ 2 ≤ ((xSeq m + 4 : ℕ) : ℝ) ^ 2 := by
      nlinarith only [hu0_lo, hv0_pos]
    nlinarith only [hsq, hv0_ge]
  have herr1 : 1 / (10 * ((xSeq (m + 1) + 4 : ℕ) : ℝ) ^ 2) ≤ (3 / 1000 : ℝ) / v0 := by
    rw [div_le_div_iff₀ (by positivity) hv0_pos]
    have hsq : ((95 / 100 : ℝ) * v0) ^ 2 ≤ ((xSeq (m + 1) + 4 : ℕ) : ℝ) ^ 2 := by
      nlinarith only [hu1_lo, hv0_pos]
    nlinarith only [hsq, hv0_ge]
  have hinv_u2 : (357 / 1000 : ℝ) / v0 ≤ 1 / ((xSeq (m + 2) + 4 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hv0_pos hu2_pos]
    nlinarith only [hu2_hi, hv0_pos]
  constructor
  · have hpos_diff : (0 : ℝ) < (255 / 1000 - 138 / 1000 - 1 / 1000 - 3 / 1000 : ℝ) / v0 := by
      positivity
    have hstep : (255 / 1000 - 138 / 1000 - 1 / 1000 - 3 / 1000 : ℝ) / v0 ≤
        (q0 - q1) - 2 * q1 ^ 2 - 1 / (10 * ((xSeq (m + 1) + 4 : ℕ) : ℝ) ^ 2) := by
      have : (255 / 1000 - 138 / 1000 - 1 / 1000 - 3 / 1000 : ℝ) / v0 =
          (255 / 1000 : ℝ) / v0 - (138 / 1000 : ℝ) / v0 - (1 / 1000 : ℝ) / v0 -
            (3 / 1000 : ℝ) / v0 := by ring
      linarith
    linarith [hb0.2, hb1.1, hl0.2, hl1.1]
  · have hstep :
        (q0 - q1) + 2 * q0 ^ 2 + 1 / (10 * ((xSeq m + 4 : ℕ) : ℝ) ^ 2) ≤
          (357 / 1000 : ℝ) / v0 := by
      have h1 : (397 / 1000 : ℝ) / v0 - (88 / 1000 : ℝ) / v0 + (7 / 1000 : ℝ) / v0 +
          (21 / 1000 : ℝ) / v0 = (337 / 1000 : ℝ) / v0 := by ring
      have h2 : (337 / 1000 : ℝ) / v0 ≤ (357 / 1000 : ℝ) / v0 := by
        rw [div_le_div_iff₀ hv0_pos hv0_pos]; linarith
      linarith
    linarith [hb0.1, hb1.2, hl0.1, hl1.2, hinv_u2]

private lemma harmonic_mono {a b : ℕ} (h : a ≤ b) : harmonic a ≤ harmonic b := by
  induction h with
  | refl => exact le_refl _
  | @step m _ ih =>
    rw [harmonic_succ]
    have hpos : (0 : ℚ) ≤ ((m + 1 : ℕ) : ℚ)⁻¹ := by positivity
    linarith

private lemma mass_mono (x : ℕ) {a b : ℕ} (h : a ≤ b) : mass 4 x a ≤ mass 4 x b := by
  unfold mass
  have := harmonic_mono (Nat.add_le_add_right h 4)
  linarith

private def tSeq : ℕ → ℚ
  | 0 => 1
  | n + 1 => mass 4 (xSeq n) (xSeq (n + 1))

private lemma step_zero :
    tSeq 0 < mass 4 (xSeq 0) (xSeq 1) ∧ mass 4 (xSeq 0) (xSeq 1 - 1) ≤ tSeq 0 := by
  simp only [tSeq, mass]
  rw [xSeq_zero, xSeq_one]
  norm_num [harmonic_succ, harmonic_zero]

private lemma step_one :
    tSeq 1 < mass 4 (xSeq 1) (xSeq 2) ∧ mass 4 (xSeq 1) (xSeq 2 - 1) ≤ tSeq 1 := by
  have ht1 : tSeq 1 = mass 4 (xSeq 0) (xSeq 1) := rfl
  rw [ht1]
  simp only [mass]
  rw [xSeq_zero, xSeq_one, xSeq_two]
  norm_num [harmonic_succ, harmonic_zero]

private lemma step_all (r : ℝ)
    (hr1 : (289328 / 100000 : ℝ) ≤ r) (hr2 : r ≤ (289330 / 100000 : ℝ))
    (hr_root : r ^ 3 - 3 * r ^ 2 + r - 2 = 0)
    (n : ℕ) :
    tSeq n < mass 4 (xSeq n) (xSeq (n + 1)) ∧
      mass 4 (xSeq n) (xSeq (n + 1) - 1) ≤ tSeq n := by
  match n with
  | 0 => exact step_zero
  | 1 => exact step_one
  | m + 2 =>
    have hmain :
        ((harmonic (xSeq (m + 2) + 4) : ℚ) : ℝ) - ((harmonic (xSeq (m + 1) + 4) : ℚ) : ℝ) <
            ((harmonic (xSeq (m + 3) + 4) : ℚ) : ℝ) - ((harmonic (xSeq (m + 2) + 4) : ℚ) : ℝ) ∧
          ((harmonic (xSeq (m + 3) + 4) : ℚ) : ℝ) - ((harmonic (xSeq (m + 2) + 4) : ℚ) : ℝ) -
              (((harmonic (xSeq (m + 2) + 4) : ℚ) : ℝ) -
                ((harmonic (xSeq (m + 1) + 4) : ℚ) : ℝ)) ≤
            1 / ((xSeq (m + 3) + 4 : ℕ) : ℝ) :=
      main_step_ge_two r hr1 hr2 hr_root (m + 1) (by omega)
    have hxpos : 1 ≤ xSeq (m + 3) := xSeq_pos (m + 3)
    have hsub : xSeq (m + 3) - 1 + 4 + 1 = xSeq (m + 3) + 4 := by omega
    have hharm_sub :
        (mass 4 (xSeq (m + 2)) (xSeq (m + 3) - 1) : ℝ) =
          ((harmonic (xSeq (m + 3) + 4) : ℚ) : ℝ) -
            ((harmonic (xSeq (m + 2) + 4) : ℚ) : ℝ) -
            1 / ((xSeq (m + 3) + 4 : ℕ) : ℝ) := by
      unfold mass
      have hs : harmonic (xSeq (m + 3) + 4) =
          harmonic (xSeq (m + 3) - 1 + 4) + ((xSeq (m + 3) + 4 : ℕ) : ℚ)⁻¹ := by
        conv_lhs => rw [← hsub]
        rw [harmonic_succ]
        congr 2
        exact_mod_cast hsub
      have hsR : ((harmonic (xSeq (m + 3) + 4) : ℚ) : ℝ) =
          ((harmonic (xSeq (m + 3) - 1 + 4) : ℚ) : ℝ) +
            1 / ((xSeq (m + 3) + 4 : ℕ) : ℝ) := by
        have := congrArg (Rat.cast (K := ℝ)) hs
        simpa [one_div] using this
      rw [Rat.cast_sub]
      linarith
    have ht_eq : (tSeq (m + 2) : ℝ) =
        ((harmonic (xSeq (m + 2) + 4) : ℚ) : ℝ) - ((harmonic (xSeq (m + 1) + 4) : ℚ) : ℝ) := by
      change (mass 4 (xSeq (m + 1)) (xSeq (m + 2)) : ℝ) = _
      unfold mass
      rw [Rat.cast_sub]
    constructor
    · have hR : (tSeq (m + 2) : ℝ) < (mass 4 (xSeq (m + 2)) (xSeq (m + 3)) : ℝ) := by
        rw [ht_eq]
        unfold mass
        rw [Rat.cast_sub]
        exact hmain.1
      exact_mod_cast hR
    · have hR : (mass 4 (xSeq (m + 2)) (xSeq (m + 3) - 1) : ℝ) ≤ (tSeq (m + 2) : ℝ) := by
        rw [hharm_sub, ht_eq]
        linarith [hmain.2]
      exact_mod_cast hR

private lemma blocks_eq (r : ℝ)
    (hr1 : (289328 / 100000 : ℝ) ≤ r) (hr2 : r ≤ (289330 / 100000 : ℝ))
    (hr_root : r ^ 3 - 3 * r ^ 2 + r - 2 = 0)
    (n : ℕ) :
    blocks 4 n = (xSeq n, tSeq n) := by
  induction n with
  | zero =>
    simp [blocks, xSeq_zero, tSeq]
  | succ k ih =>
    simp only [blocks, ih]
    have hstep := step_all r hr1 hr2 hr_root k
    have hsInf : sInf {m : ℕ | tSeq k < mass 4 (xSeq k) m} = xSeq (k + 1) := by
      apply le_antisymm
      · exact Nat.sInf_le hstep.1
      · apply le_csInf ⟨xSeq (k + 1), hstep.1⟩
        intro m hm
        by_contra hlt
        have hle : m ≤ xSeq (k + 1) - 1 := by omega
        have hmono := mass_mono (xSeq k) hle
        exact not_lt_of_ge (le_trans hmono hstep.2) hm
    rw [hsInf]
    rfl

end A225919Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a225919.main := by
  obtain ⟨r, hr1, hr2, hr_root⟩ := A225919Proof.exists_root
  refine ⟨4, by norm_num, ![-2, 3, -4, 4], ?_⟩
  intro n
  have ha : ∀ k : ℕ, (OMA.S_oeis_a225919.a 4 k : ℚ) = (A225919Proof.xSeq k : ℚ) := by
    intro k
    unfold OMA.S_oeis_a225919.a
    rw [A225919Proof.blocks_eq r hr1 hr2 hr_root k]
    norm_cast
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [hval3, ha (n + 4), ha (n + 0), ha (n + 1), ha (n + 2), ha (n + 3)]
  have hrec := A225919Proof.xSeq_rec4 n
  simp only [Nat.add_zero]
  linarith

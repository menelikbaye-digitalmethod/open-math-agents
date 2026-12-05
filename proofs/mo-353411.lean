import OMAStatements.S_mo_353411

/-!
Proof that every bounded-above discrete subharmonic function on `ℤ × ℤ` is constant,
using the discrete logarithmic barrier `log (x^2 + y^2 + 1) - 3 / (x^2 + y^2 + 1)`.
-/

namespace OMA.P_mo_353411

private noncomputable def barrier (p : ℤ × ℤ) : ℝ :=
  Real.log ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + 1) - 3 / ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + 1)

private lemma barrier_ge (p : ℤ × ℤ) :
    Real.log ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + 1) - 3 ≤ barrier p := by
  dsimp [barrier]
  have hs : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + 1 := by
    linarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
  have hdiv : 3 / ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + 1) ≤ 3 :=
    div_le_self (by norm_num) hs
  linarith

private lemma barrier_superharmonic (x y : ℤ) (hxy : 6 ≤ x ^ 2 + y ^ 2) :
    barrier (x + 1, y) + barrier (x - 1, y) + barrier (x, y + 1) + barrier (x, y - 1) -
      4 * barrier (x, y) ≤ 0 := by
  let u : ℝ := (x : ℝ) ^ 2
  let v : ℝ := (y : ℝ) ^ 2
  let t : ℝ := u + v
  let s : ℝ := t + 1
  have hu0 : 0 ≤ u := sq_nonneg _
  have hv0 : 0 ≤ v := sq_nonneg _
  have ht6 : 6 ≤ t := by
    have : (6 : ℝ) ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by exact_mod_cast hxy
    exact this
  have hs0 : 0 < s := by dsimp [s]; linarith
  let sx1 : ℝ := ((x + 1 : ℤ) : ℝ) ^ 2 + ((y : ℤ) : ℝ) ^ 2 + 1
  let sx2 : ℝ := ((x - 1 : ℤ) : ℝ) ^ 2 + ((y : ℤ) : ℝ) ^ 2 + 1
  let sy1 : ℝ := ((x : ℤ) : ℝ) ^ 2 + ((y + 1 : ℤ) : ℝ) ^ 2 + 1
  let sy2 : ℝ := ((x : ℤ) : ℝ) ^ 2 + ((y - 1 : ℤ) : ℝ) ^ 2 + 1
  have hsx1_pos : 0 < sx1 := by dsimp [sx1]; positivity
  have hsx2_pos : 0 < sx2 := by dsimp [sx2]; positivity
  have hsy1_pos : 0 < sy1 := by dsimp [sy1]; positivity
  have hsy2_pos : 0 < sy2 := by dsimp [sy2]; positivity
  have hsx1_eq : sx1 = s + 2 * (x : ℝ) + 1 := by
    dsimp [sx1, s, t, u, v]; push_cast; ring
  have hsx2_eq : sx2 = s - 2 * (x : ℝ) + 1 := by
    dsimp [sx2, s, t, u, v]; push_cast; ring
  have hsy1_eq : sy1 = s + 2 * (y : ℝ) + 1 := by
    dsimp [sy1, s, t, u, v]; push_cast; ring
  have hsy2_eq : sy2 = s - 2 * (y : ℝ) + 1 := by
    dsimp [sy2, s, t, u, v]; push_cast; ring
  let dx : ℝ := sx1 * sx2
  let dy : ℝ := sy1 * sy2
  have hdx_pos : 0 < dx := mul_pos hsx1_pos hsx2_pos
  have hdy_pos : 0 < dy := mul_pos hsy1_pos hsy2_pos
  have hdx_eq : dx = (s + 1) ^ 2 - 4 * u := by
    dsimp [dx]
    rw [hsx1_eq, hsx2_eq]
    dsimp [u]
    ring
  have hdy_eq : dy = (s + 1) ^ 2 - 4 * v := by
    dsimp [dy]
    rw [hsy1_eq, hsy2_eq]
    dsimp [v]
    ring
  have hlog_x : Real.log sx1 + Real.log sx2 - 2 * Real.log s ≤ (2 * s + 1 - 4 * u) / s ^ 2 := by
    rw [← Real.log_mul hsx1_pos.ne' hsx2_pos.ne',
      show (2 : ℝ) * Real.log s = Real.log (s ^ 2) by rw [Real.log_pow]; norm_num,
      ← Real.log_div hdx_pos.ne' (pow_ne_zero 2 hs0.ne')]
    have hle := Real.log_le_sub_one_of_pos (div_pos hdx_pos (sq_pos_of_pos hs0))
    have heq : dx / s ^ 2 - 1 = (2 * s + 1 - 4 * u) / s ^ 2 := by
      rw [hdx_eq]
      field_simp [hs0.ne']
      ring
    linarith
  have hlog_y : Real.log sy1 + Real.log sy2 - 2 * Real.log s ≤ (2 * s + 1 - 4 * v) / s ^ 2 := by
    rw [← Real.log_mul hsy1_pos.ne' hsy2_pos.ne',
      show (2 : ℝ) * Real.log s = Real.log (s ^ 2) by rw [Real.log_pow]; norm_num,
      ← Real.log_div hdy_pos.ne' (pow_ne_zero 2 hs0.ne')]
    have hle := Real.log_le_sub_one_of_pos (div_pos hdy_pos (sq_pos_of_pos hs0))
    have heq : dy / s ^ 2 - 1 = (2 * s + 1 - 4 * v) / s ^ 2 := by
      rw [hdy_eq]
      field_simp [hs0.ne']
      ring
    linarith
  have hlog_sum :
      Real.log sx1 + Real.log sx2 + Real.log sy1 + Real.log sy2 - 4 * Real.log s ≤ 6 / s ^ 2 := by
    have hsum_eq : (2 * s + 1 - 4 * u) / s ^ 2 + (2 * s + 1 - 4 * v) / s ^ 2 = 6 / s ^ 2 := by
      have : s = u + v + 1 := rfl
      field_simp [hs0.ne']
      linarith
    linarith
  have hrat_x : 1 / sx1 + 1 / sx2 - 2 / s = (8 * u - 2 * s - 2) / (s * dx) := by
    dsimp [dx]
    rw [hsx1_eq, hsx2_eq]
    have hprod_ne : (s + 2 * (x : ℝ) + 1) * (s - 2 * (x : ℝ) + 1) ≠ 0 :=
      (hsx1_eq ▸ hsx1_pos).ne' |> fun h1 =>
        mul_ne_zero h1 (hsx2_eq ▸ hsx2_pos).ne'
    field_simp [hs0.ne', (hsx1_eq ▸ hsx1_pos).ne', (hsx2_eq ▸ hsx2_pos).ne']
    dsimp [u]
    ring
  have hrat_y : 1 / sy1 + 1 / sy2 - 2 / s = (8 * v - 2 * s - 2) / (s * dy) := by
    dsimp [dy]
    rw [hsy1_eq, hsy2_eq]
    field_simp [hs0.ne', (hsy1_eq ▸ hsy1_pos).ne', (hsy2_eq ▸ hsy2_pos).ne']
    dsimp [v]
    ring
  have hnum_nonneg :
      0 ≤ s * ((8 * u - 2 * s - 2) * dy + (8 * v - 2 * s - 2) * dx) - 2 * dx * dy := by
    have hpoly :
        s * ((8 * u - 2 * s - 2) * dy + (8 * v - 2 * s - 2) * dx) - 2 * dx * dy =
          2 * t ^ 4 + 12 * t ^ 3 - 64 * t * (u * v) - 96 * (u * v) - 64 * t - 64 := by
      rw [hdx_eq, hdy_eq]
      dsimp [s, t]
      ring
    have hdiff_nonneg : 0 ≤ (16 * t + 24) * (u - v) ^ 2 := by
      have ht0 : 0 ≤ t := by linarith
      exact mul_nonneg (by positivity) (sq_nonneg (u - v))
    have hge :
        2 * t ^ 4 - 4 * t ^ 3 - 24 * t ^ 2 - 64 * t - 64 ≤
          2 * t ^ 4 + 12 * t ^ 3 - 64 * t * (u * v) - 96 * (u * v) - 64 * t - 64 := by
      have heq_diff :
          (2 * t ^ 4 + 12 * t ^ 3 - 64 * t * (u * v) - 96 * (u * v) - 64 * t - 64) -
            (2 * t ^ 4 - 4 * t ^ 3 - 24 * t ^ 2 - 64 * t - 64) =
            (16 * t + 24) * (u - v) ^ 2 := by
        dsimp [t]
        ring
      linarith
    have hfac :
        2 * t ^ 4 - 4 * t ^ 3 - 24 * t ^ 2 - 64 * t - 64 =
          (t - 6) * (2 * t ^ 3 + 8 * t ^ 2 + 24 * t + 80) + 416 := by
      ring
    have ht0 : 0 ≤ t := by linarith
    have ht6' : 0 ≤ t - 6 := by linarith
    have hfac_nonneg : 0 ≤ (t - 6) * (2 * t ^ 3 + 8 * t ^ 2 + 24 * t + 80) + 416 := by
      positivity
    linarith
  have hrat_ge :
      2 / s ^ 2 ≤ (1 / sx1 + 1 / sx2 - 2 / s) + (1 / sy1 + 1 / sy2 - 2 / s) := by
    rw [hrat_x, hrat_y, ← sub_nonneg]
    have heq :
        (8 * u - 2 * s - 2) / (s * dx) + (8 * v - 2 * s - 2) / (s * dy) - 2 / s ^ 2 =
          (s * ((8 * u - 2 * s - 2) * dy + (8 * v - 2 * s - 2) * dx) - 2 * dx * dy) /
            (s ^ 2 * dx * dy) := by
      field_simp [hs0.ne', hdx_pos.ne', hdy_pos.ne']
    rw [heq]
    exact div_nonneg hnum_nonneg (by positivity)
  have hbar_eq :
      barrier (x + 1, y) + barrier (x - 1, y) + barrier (x, y + 1) + barrier (x, y - 1) -
        4 * barrier (x, y) =
        (Real.log sx1 + Real.log sx2 + Real.log sy1 + Real.log sy2 - 4 * Real.log s) -
          3 * ((1 / sx1 + 1 / sx2 - 2 / s) + (1 / sy1 + 1 / sy2 - 2 / s)) := by
    dsimp [barrier, sx1, sx2, sy1, sy2, s, t, u, v]
    ring
  have h6 : 6 / s ^ 2 = 3 * (2 / s ^ 2) := by ring
  rw [hbar_eq]
  linarith [h6]

private noncomputable def box (R : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R

private lemma mem_box_iff (R : ℕ) (p : ℤ × ℤ) :
    p ∈ box R ↔ p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R := by
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma box_nonempty (R : ℕ) : (box R).Nonempty :=
  ⟨(0, 0), (mem_box_iff R (0, 0)).mpr ⟨Nat.zero_le R, Nat.zero_le R⟩⟩

private noncomputable def boxMax (g : ℤ × ℤ → ℝ) (R : ℕ) : ℝ :=
  ((box R).image g).max' ((box_nonempty R).image g)

private lemma le_boxMax (g : ℤ × ℤ → ℝ) (R : ℕ) {p : ℤ × ℤ} (hp : p ∈ box R) :
    g p ≤ boxMax g R :=
  Finset.le_max' ((box R).image g) (g p) (Finset.mem_image_of_mem g hp)

private lemma exists_eq_boxMax (g : ℤ × ℤ → ℝ) (R : ℕ) :
    ∃ w ∈ box R, g w = boxMax g R := by
  obtain ⟨w, hw, hhw⟩ := Finset.mem_image.mp
    (Finset.max'_mem ((box R).image g) ((box_nonempty R).image g))
  exact ⟨w, hw, hhw⟩

end OMA.P_mo_353411

open OMA.S_mo_353411 OMA.P_mo_353411 in
theorem OMA.solution : type_of% @OMA.S_mo_353411.main := by
  intro f hsub_raw hbdd_raw
  obtain ⟨M, hf_le_M⟩ := hbdd_raw
  have hsub : ∀ m n : ℤ,
      (f (m + 1, n) + f (m - 1, n) + f (m, n + 1) + f (m, n - 1)) / 4 - f (m, n) ≥ 0 := by
    intro m n
    linarith [hsub_raw m n]
  obtain ⟨w₀, _, hw₀_box_max⟩ : ∃ w₀ ∈ box 2, ∀ w ∈ box 2, f w ≤ f w₀ := by
    obtain ⟨w₀, hw₀, heq⟩ := exists_eq_boxMax f 2
    exact ⟨w₀, hw₀, fun w hw => heq ▸ le_boxMax f 2 hw⟩
  let MB : ℝ := f w₀
  have hB_le : ∀ w ∈ box 2, f w ≤ MB := hw₀_box_max
  have hf_le_MB : ∀ z₀ : ℤ × ℤ, f z₀ ≤ MB := by
    intro z₀
    by_contra hgt
    push Not at hgt
    let ε : ℝ := (f z₀ - MB) / (2 * (3 + |barrier z₀| + 1))
    have hε_pos : 0 < ε := by positivity
    let h : ℤ × ℤ → ℝ := fun p => f p - ε * barrier p
    let T : ℝ := max 3 ((M - h z₀) / ε + 3)
    obtain ⟨R₀, hR₀⟩ := exists_nat_gt (Real.exp T + 1)
    let R : ℕ := max 3 (max R₀ (max z₀.1.natAbs z₀.2.natAbs))
    have hR3 : 3 ≤ R := le_max_left _ _
    have hRz1 : z₀.1.natAbs ≤ R :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hRz2 : z₀.2.natAbs ≤ R :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hz₀_in : z₀ ∈ box R := (mem_box_iff R z₀).mpr ⟨hRz1, hRz2⟩
    let maxH : ℝ := boxMax h R
    let Smax : Finset (ℤ × ℤ) := (box R).filter (fun p => h p = maxH)
    have hSmax_ne : Smax.Nonempty := by
      obtain ⟨w, hw, hhw⟩ := exists_eq_boxMax h R
      exact ⟨w, Finset.mem_filter.mpr ⟨hw, hhw⟩⟩
    obtain ⟨zstar, hzstar_mem, hzstar_min⟩ :=
      Finset.exists_min_image Smax (fun p : ℤ × ℤ => p.1.natAbs + p.2.natAbs) hSmax_ne
    have hzstar_box : zstar ∈ box R := (Finset.mem_filter.mp hzstar_mem).1
    have hzstar_eq : h zstar = maxH := (Finset.mem_filter.mp hzstar_mem).2
    have h_le_maxH : ∀ p ∈ box R, h p ≤ h zstar := by
      intro p hp
      rw [hzstar_eq]
      exact le_boxMax h R hp
    have hlog_R : T < Real.log ((R : ℝ) ^ 2 + 1) := by
      have hR_ge : Real.exp T + 1 < (R : ℝ) := by
        have h1 : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
        have h2 : (R₀ : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr h1
        linarith
      have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
      have hexp_lt : Real.exp T < (R : ℝ) ^ 2 + 1 := by
        have hsq : (R : ℝ) ≤ (R : ℝ) ^ 2 := le_self_pow₀ hR_ge1 (by norm_num)
        linarith
      exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_lt
    have hzstar_int1 : zstar.1.natAbs < R := by
      by_contra hge
      have hz1_R : R ≤ zstar.1.natAbs := Nat.le_of_not_lt hge
      have hsq : (R : ℝ) ^ 2 + 1 ≤ (zstar.1 : ℝ) ^ 2 + (zstar.2 : ℝ) ^ 2 + 1 := by
        have h1 : (R : ℤ) ^ 2 ≤ zstar.1 ^ 2 := by
          have hRz : (R : ℤ) ≤ (zstar.1.natAbs : ℤ) := Int.ofNat_le.mpr hz1_R
          nlinarith [Int.natAbs_sq zstar.1]
        have h1R : (R : ℝ) ^ 2 ≤ (zstar.1 : ℝ) ^ 2 := by exact_mod_cast h1
        linarith [sq_nonneg (zstar.2 : ℝ)]
      have hbar_big : T - 3 < barrier zstar := by
        have hlog_le : Real.log ((R : ℝ) ^ 2 + 1) ≤
            Real.log ((zstar.1 : ℝ) ^ 2 + (zstar.2 : ℝ) ^ 2 + 1) :=
          Real.log_le_log (by positivity) hsq
        have hbar := barrier_ge zstar
        linarith
      have hT_ge : (M - h z₀) / ε + 3 ≤ T := le_max_right _ _
      have hdiv : (M - h z₀) / ε < barrier zstar := by linarith
      have hmul : M - h z₀ < ε * barrier zstar := (div_lt_iff₀' hε_pos).mp hdiv
      have hzstar_lt : h zstar < h z₀ := by
        have := hf_le_M zstar
        dsimp [h] at *
        linarith
      linarith [h_le_maxH z₀ hz₀_in]
    have hzstar_int2 : zstar.2.natAbs < R := by
      by_contra hge
      have hz2_R : R ≤ zstar.2.natAbs := Nat.le_of_not_lt hge
      have hsq : (R : ℝ) ^ 2 + 1 ≤ (zstar.1 : ℝ) ^ 2 + (zstar.2 : ℝ) ^ 2 + 1 := by
        have h1 : (R : ℤ) ^ 2 ≤ zstar.2 ^ 2 := by
          have hRz : (R : ℤ) ≤ (zstar.2.natAbs : ℤ) := Int.ofNat_le.mpr hz2_R
          nlinarith [Int.natAbs_sq zstar.2]
        have h1R : (R : ℝ) ^ 2 ≤ (zstar.2 : ℝ) ^ 2 := by exact_mod_cast h1
        linarith [sq_nonneg (zstar.1 : ℝ)]
      have hbar_big : T - 3 < barrier zstar := by
        have hlog_le : Real.log ((R : ℝ) ^ 2 + 1) ≤
            Real.log ((zstar.1 : ℝ) ^ 2 + (zstar.2 : ℝ) ^ 2 + 1) :=
          Real.log_le_log (by positivity) hsq
        have hbar := barrier_ge zstar
        linarith
      have hT_ge : (M - h z₀) / ε + 3 ≤ T := le_max_right _ _
      have hdiv : (M - h z₀) / ε < barrier zstar := by linarith
      have hmul : M - h z₀ < ε * barrier zstar := (div_lt_iff₀' hε_pos).mp hdiv
      have hzstar_lt : h zstar < h z₀ := by
        have := hf_le_M zstar
        dsimp [h] at *
        linarith
      linarith [h_le_maxH z₀ hz₀_in]
    have hnb1 : (zstar.1 + 1, zstar.2) ∈ box R :=
      (mem_box_iff R _).mpr ⟨by omega, ((mem_box_iff R zstar).mp hzstar_box).2⟩
    have hnb2 : (zstar.1 - 1, zstar.2) ∈ box R :=
      (mem_box_iff R _).mpr ⟨by omega, ((mem_box_iff R zstar).mp hzstar_box).2⟩
    have hnb3 : (zstar.1, zstar.2 + 1) ∈ box R :=
      (mem_box_iff R _).mpr ⟨((mem_box_iff R zstar).mp hzstar_box).1, by omega⟩
    have hnb4 : (zstar.1, zstar.2 - 1) ∈ box R :=
      (mem_box_iff R _).mpr ⟨((mem_box_iff R zstar).mp hzstar_box).1, by omega⟩
    have hzstar_in_B : zstar ∈ box 2 := by
      by_contra hnotB
      have houtside : 6 ≤ zstar.1 ^ 2 + zstar.2 ^ 2 := by
        rw [mem_box_iff] at hnotB
        have h12 : 3 ≤ zstar.1.natAbs ∨ 3 ≤ zstar.2.natAbs := by omega
        rcases h12 with h1 | h2
        · have h1' : (3 : ℤ) ≤ (zstar.1.natAbs : ℤ) := Int.ofNat_le.mpr h1
          have hsq1 : (9 : ℤ) ≤ zstar.1 ^ 2 := by nlinarith [Int.natAbs_sq zstar.1]
          nlinarith [sq_nonneg zstar.2]
        · have h2' : (3 : ℤ) ≤ (zstar.2.natAbs : ℤ) := Int.ofNat_le.mpr h2
          have hsq2 : (9 : ℤ) ≤ zstar.2 ^ 2 := by nlinarith [Int.natAbs_sq zstar.2]
          nlinarith [sq_nonneg zstar.1]
      have hf_sub := hsub zstar.1 zstar.2
      have hbar_sub := barrier_superharmonic zstar.1 zstar.2 houtside
      have hh_sub : 4 * h zstar ≤ h (zstar.1 + 1, zstar.2) + h (zstar.1 - 1, zstar.2) +
          h (zstar.1, zstar.2 + 1) + h (zstar.1, zstar.2 - 1) := by
        dsimp [h]
        nlinarith
      have hle1 := h_le_maxH _ hnb1
      have hle2 := h_le_maxH _ hnb2
      have hle3 := h_le_maxH _ hnb3
      have hle4 := h_le_maxH _ hnb4
      have heq1 : h (zstar.1 + 1, zstar.2) = maxH := by linarith
      have heq2 : h (zstar.1 - 1, zstar.2) = maxH := by linarith
      have heq3 : h (zstar.1, zstar.2 + 1) = maxH := by linarith
      have heq4 : h (zstar.1, zstar.2 - 1) = maxH := by linarith
      have hnz : zstar.1 ≠ 0 ∨ zstar.2 ≠ 0 := by
        by_contra hz0
        push Not at hz0
        linarith [houtside, show zstar.1 ^ 2 + zstar.2 ^ 2 = 0 by simp [hz0.1, hz0.2]]
      rcases hnz with hx | hy
      · by_cases hxpos : 0 < zstar.1
        · have hm := hzstar_min (zstar.1 - 1, zstar.2) (Finset.mem_filter.mpr ⟨hnb2, heq2⟩)
          dsimp at hm
          omega
        · have hm := hzstar_min (zstar.1 + 1, zstar.2) (Finset.mem_filter.mpr ⟨hnb1, heq1⟩)
          dsimp at hm
          omega
      · by_cases hypos : 0 < zstar.2
        · have hm := hzstar_min (zstar.1, zstar.2 - 1) (Finset.mem_filter.mpr ⟨hnb4, heq4⟩)
          dsimp at hm
          omega
        · have hm := hzstar_min (zstar.1, zstar.2 + 1) (Finset.mem_filter.mpr ⟨hnb3, heq3⟩)
          dsimp at hm
          omega
    have hzstar_MB : f zstar ≤ MB := hB_le zstar hzstar_in_B
    have hbar_zstar : -3 ≤ barrier zstar := by
      have hs1 : (1 : ℝ) ≤ (zstar.1 : ℝ) ^ 2 + (zstar.2 : ℝ) ^ 2 + 1 := by
        linarith [sq_nonneg (zstar.1 : ℝ), sq_nonneg (zstar.2 : ℝ)]
      have hlog0 : 0 ≤ Real.log ((zstar.1 : ℝ) ^ 2 + (zstar.2 : ℝ) ^ 2 + 1) :=
        Real.log_nonneg hs1
      linarith [barrier_ge zstar]
    have hz0_le_zstar : h z₀ ≤ h zstar := h_le_maxH z₀ hz₀_in
    have hbound : f z₀ - MB ≤ ε * (3 + barrier z₀) := by
      have hmul_bar : -3 * ε ≤ ε * barrier zstar := by linarith [mul_le_mul_of_nonneg_left hbar_zstar hε_pos.le]
      dsimp [h] at hz0_le_zstar
      linarith
    have hbar_abs : barrier z₀ ≤ |barrier z₀| := le_abs_self _
    have hlt_half : ε * (3 + |barrier z₀|) < f z₀ - MB := by
      have hden : 0 < 3 + |barrier z₀| + 1 := by positivity
      calc
        ε * (3 + |barrier z₀|)
            < ε * (3 + |barrier z₀| + 1) := mul_lt_mul_of_pos_left (by linarith) hε_pos
        _ = (f z₀ - MB) / 2 := by dsimp [ε]; field_simp [hden.ne']
        _ < f z₀ - MB := by linarith
    have hle_abs : ε * (3 + barrier z₀) ≤ ε * (3 + |barrier z₀|) :=
      mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
    linarith
  have hw₀_max : ∀ p : ℤ × ℤ, f p ≤ f w₀ := hf_le_MB
  have hconst_dist : ∀ d : ℕ, ∀ p : ℤ × ℤ,
      (p.1 - w₀.1).natAbs + (p.2 - w₀.2).natAbs = d → f p = f w₀ := by
    intro d
    induction d with
    | zero =>
      intro p hp
      have : p = w₀ := by ext <;> omega
      rw [this]
    | succ d ih =>
      intro p hp
      have hstep : ∀ u : ℤ × ℤ, f u = f w₀ →
          f (u.1 + 1, u.2) = f w₀ ∧ f (u.1 - 1, u.2) = f w₀ ∧
          f (u.1, u.2 + 1) = f w₀ ∧ f (u.1, u.2 - 1) = f w₀ := by
        intro u hu
        have h1 := hw₀_max (u.1 + 1, u.2)
        have h2 := hw₀_max (u.1 - 1, u.2)
        have h3 := hw₀_max (u.1, u.2 + 1)
        have h4 := hw₀_max (u.1, u.2 - 1)
        have hsub_u := hsub u.1 u.2
        rw [hu] at hsub_u
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      by_cases hdx : p.1 = w₀.1
      · have hdy : p.2 ≠ w₀.2 := by omega
        by_cases hy_gt : w₀.2 < p.2
        · have hu := ih (p.1, p.2 - 1) (by dsimp; omega)
          have := (hstep (p.1, p.2 - 1) hu).2.2.1
          simpa using this
        · have hu := ih (p.1, p.2 + 1) (by dsimp; omega)
          have := (hstep (p.1, p.2 + 1) hu).2.2.2
          simpa using this
      · by_cases hx_gt : w₀.1 < p.1
        · have hu := ih (p.1 - 1, p.2) (by dsimp; omega)
          have := (hstep (p.1 - 1, p.2) hu).1
          simpa using this
        · have hu := ih (p.1 + 1, p.2) (by dsimp; omega)
          have := (hstep (p.1 + 1, p.2) hu).2.1
          simpa using this
  refine ⟨f w₀, fun p => hconst_dist _ p rfl⟩

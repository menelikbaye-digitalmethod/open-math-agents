import OMAStatements.S_oeis_a225918
import Mathlib

-- Credit: @i-kacba
/-!
# Greedy harmonic-block recurrences at shifts zero through four

For shifts zero through two, grouping three consecutive reciprocals gives a positive gain
smaller than the final reciprocal. For shifts three and four, a midpoint estimate for
harmonic sums reduces the greedy step to a product inequality. The quartic and cubic
recurrences for the candidate endpoints give uniform bounds on the geometric errors.
The midpoint telescoping and the shift-four recurrence argument build on the merged
proof of `oeis-a225919`.
-/

open OMA.S_oeis_a225918
namespace A225918

private theorem harmonic_mono : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro k
  rw [harmonic_succ]
  exact le_add_of_nonneg_right (by positivity)

private theorem block_mass_mono (h x : ℕ) : Monotone (mass h x) :=
  fun _ _ hy => sub_le_sub_right (harmonic_mono (Nat.add_le_add_right hy h)) _

private theorem least_endpoint {h x y : ℕ} {t : ℚ} (hy : 0 < y)
    (hbefore : mass h x (y - 1) ≤ t) (hat : t < mass h x y) :
    sInf {k : ℕ | t < mass h x k} = y := by
  refine (IsLeast.csInf_eq ⟨hat, ?_⟩)
  intro k hk
  by_contra! hlt
  exact (not_lt_of_ge ((block_mass_mono h x (by omega : k ≤ y - 1)).trans hbefore)) hk

private def gain (a b : ℕ) : ℚ :=
  harmonic (3 * b + 1) - harmonic (3 * a + 1) - (harmonic b - harmonic a)

private theorem gain_step (a b : ℕ) :
    gain a (b + 1) = gain a b +
      ((3 * (b : ℚ) + 2)⁻¹ + (3 * (b : ℚ) + 3)⁻¹ + (3 * (b : ℚ) + 4)⁻¹ -
        ((b : ℚ) + 1)⁻¹) := by
  unfold gain
  rw [show 3 * (b + 1) + 1 = ((3 * b + 1) + 1 + 1) + 1 by omega]
  rw [harmonic_succ ((3 * b + 1) + 1 + 1), harmonic_succ ((3 * b + 1) + 1),
    harmonic_succ (3 * b + 1), harmonic_succ b]
  push_cast
  ring_nf

private theorem local_gain (x : ℚ) (hx : 1 ≤ x) :
    let d := (3 * x - 1)⁻¹ + (3 * x)⁻¹ + (3 * x + 1)⁻¹ - x⁻¹
    0 < d ∧ d ≤ ((3 * x - 2)⁻¹ - (3 * x + 1)⁻¹) / 4 := by
  dsimp
  have h0 : 0 < x := by linarith
  have h1 : 0 < 3 * x - 1 := by linarith
  have h2 : 0 < 3 * x - 2 := by linarith
  have hp : 0 < 3 * x + 1 := by positivity
  have hd : (3 * x - 1)⁻¹ + (3 * x)⁻¹ + (3 * x + 1)⁻¹ - x⁻¹ =
      (2 / ((3 * x) * (3 * x - 1))) / (3 * x + 1) := by
    field_simp [ne_of_gt h0, ne_of_gt h1, ne_of_gt hp]
    ring
  have ht : ((3 * x - 2)⁻¹ - (3 * x + 1)⁻¹) / 4 =
      (3 / (4 * (3 * x - 2))) / (3 * x + 1) := by
    field_simp [ne_of_gt h2, ne_of_gt hp]
    ring
  rw [hd, ht]
  refine ⟨by positivity, ?_⟩
  apply (div_le_div_iff_of_pos_right hp).mpr
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (le_of_lt h0)]

private theorem gain_bounds {a b : ℕ} (hab : a ≤ b) :
    0 ≤ gain a b ∧
      (a < b → 0 < gain a b) ∧
      gain a b ≤ (((3 * (a : ℚ) + 1)⁻¹) - ((3 * (b : ℚ) + 1)⁻¹)) / 4 := by
  induction b, hab using Nat.le_induction with
  | base => simp [gain]
  | succ b hab ih =>
    have h := local_gain ((b : ℚ) + 1) (le_add_of_nonneg_left (by positivity))
    dsimp at h
    have hr₁ : 3 * ((b : ℚ) + 1) - 1 = 3 * (b : ℚ) + 2 := by ring
    have hr₂ : 3 * ((b : ℚ) + 1) = 3 * (b : ℚ) + 3 := by ring
    have hr₃ : 3 * ((b : ℚ) + 1) + 1 = 3 * (b : ℚ) + 4 := by ring
    have hr₄ : 3 * ((b : ℚ) + 1) - 2 = 3 * (b : ℚ) + 1 := by ring
    rw [hr₁, hr₃, hr₄, hr₂] at h
    rw [gain_step]
    push_cast
    rw [hr₃]
    refine ⟨?_, fun _ => ?_, ?_⟩
    · linarith only [ih.1, h.1]
    · linarith only [ih.1, h.1]
    · linarith only [ih.2.2, h.2]

private theorem triple_step (a : ℕ) :
    let b := 3 * a + 1
    let c := 3 * b + 1
    harmonic b - harmonic a < harmonic c - harmonic b ∧
      harmonic (c - 1) - harmonic b ≤ harmonic b - harmonic a := by
  intro b c
  have hab : a < b := by dsimp [b]; omega
  obtain ⟨_, hgain, hupper⟩ := gain_bounds hab.le
  have hpos := hgain hab
  change 0 < harmonic c - harmonic b - (harmonic b - harmonic a) at hpos
  change harmonic c - harmonic b - (harmonic b - harmonic a) ≤ _ at hupper
  have hc : 0 < c := by dsimp [c]; omega
  have hhc : harmonic c = harmonic (c - 1) + (c : ℚ)⁻¹ := by
    simpa only [Nat.sub_add_cancel hc] using harmonic_succ (c - 1)
  have hc4 : (c : ℚ) ≤ 4 * (3 * (a : ℚ) + 1) := by
    have hn : c ≤ 4 * (3 * a + 1) := by dsimp [b, c]; omega
    exact_mod_cast hn
  have hbound : (((3 * (a : ℚ) + 1)⁻¹) - ((3 * (b : ℚ) + 1)⁻¹)) / 4 ≤ (c : ℚ)⁻¹ := by
    have h0 : 0 ≤ ((3 * (b : ℚ) + 1)⁻¹) := by positivity
    have h1 : ((3 * (a : ℚ) + 1)⁻¹) / 4 = (4 * (3 * (a : ℚ) + 1))⁻¹ := by
      rw [mul_inv, div_eq_mul_inv, mul_comm]
    calc
      _ ≤ ((3 * (a : ℚ) + 1)⁻¹) / 4 := by linarith
      _ ≤ _ := h1 ▸ inv_anti₀ (by exact_mod_cast hc) hc4
  exact ⟨by linarith only [hpos], by linarith only [hupper.trans hbound, hhc]⟩

private def denom (h : ℕ) : ℕ → ℕ
  | 0 => h + 1
  | k + 1 => 3 * denom h k + 1

private theorem hlt_denom (h n : ℕ) : h < denom h n := by
  induction n with
  | zero => simp [denom]
  | succ n ih => simp only [denom]; omega

private def endpoint (h n : ℕ) : ℕ := denom h n - h

private theorem endpoint_denom (h n : ℕ) : endpoint h n + h = denom h n :=
  Nat.sub_add_cancel (hlt_denom h n).le

private def threshold (h : ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => mass h (endpoint h k) (endpoint h (k + 1))

private theorem exact_step {h : ℕ} (hh : h ≤ 2) (n : ℕ) :
    sInf {k : ℕ | threshold h n < mass h (endpoint h n) k} = endpoint h (n + 1) := by
  have hpos : 0 < endpoint h (n + 1) := Nat.sub_pos_of_lt (hlt_denom h _)
  apply least_endpoint hpos
  all_goals
    cases n with
    | zero =>
      interval_cases h
      all_goals norm_num [endpoint, denom, threshold, mass, harmonic, Finset.sum_range_succ]
    | succ n =>
      have htriple := triple_step (denom h n)
      change harmonic (denom h (n + 1)) - harmonic (denom h n) <
          harmonic (denom h (n + 2)) - harmonic (denom h (n + 1)) ∧
          harmonic (denom h (n + 2) - 1) - harmonic (denom h (n + 1)) ≤
            harmonic (denom h (n + 1)) - harmonic (denom h n) at htriple
      have hprev : endpoint h (n + 2) - 1 + h = denom h (n + 2) - 1 := by
        have he := endpoint_denom h (n + 2)
        have hp : 0 < endpoint h (n + 2) := Nat.sub_pos_of_lt (hlt_denom h _)
        omega
      simp only [threshold, mass, hprev, endpoint_denom]
      first | exact htriple.1 | exact htriple.2

private theorem exact_blocks {h : ℕ} (hh : h ≤ 2) (n : ℕ) :
    blocks h n = (endpoint h n, threshold h n) := by
  induction n with
  | zero => simp [blocks, endpoint, denom, threshold]
  | succ n ih => simp only [blocks, ih, exact_step hh]; rfl

private theorem small_shifts {h : ℕ} (hh : h ≤ 2) (n : ℕ) :
    a h (n + 2) = 4 * a h (n + 1) - 3 * a h n := by
  simp only [a, exact_blocks hh]
  have h0 : (endpoint h n : ℤ) + h = denom h n := by exact_mod_cast endpoint_denom h n
  have h1 : (endpoint h (n + 1) : ℤ) + h = denom h (n + 1) := by
    exact_mod_cast endpoint_denom h (n + 1)
  have h2 : (endpoint h (n + 2) : ℤ) + h = denom h (n + 2) := by
    exact_mod_cast endpoint_denom h (n + 2)
  simp only [denom, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1 h2
  linarith only [h0, h1, h2]

/-- The first two odd terms of the logarithm series bound a midpoint step. -/
private lemma log_ratio_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    2 * t < Real.log ((1 + t) / (1 - t)) ∧
      Real.log ((1 + t) / (1 - t)) ≤ 2 * t + 4 / 5 * t ^ 3 := by
  have ht : t < 1 := by linarith
  have hlo := Real.sum_range_le_log_div ht0.le ht 2
  have hhi := Real.log_div_le_sum_range_add ht0.le ht 2
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hsq : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ ht0.le ht1 2
  have hrem : t ^ 5 / (1 - t ^ 2) ≤ t ^ 3 / 15 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have h16 : 16 * t ^ 2 ≤ 1 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right h16 (pow_nonneg ht0.le 3)]
  constructor
  · linarith only [hlo, show 0 < t ^ 3 by positivity]
  · linarith only [hhi, hrem]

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
private noncomputable def mid (a : ℕ) : ℝ := (a : ℝ) + 1 / 2

/-- A midpoint product estimate implies both inequalities for the next block. -/
private theorem midpoint_greedy {a b c : ℕ} (ha : 30 ≤ a) (hab : a < b) (hbc : b < c)
    (hc : mid c ≤ 9 * mid a)
    (hlo : mid a / 25 ≤ mid a * mid c - mid b ^ 2)
    (hhi : mid a * mid c - mid b ^ 2 ≤ 9 / 10 * mid a) :
    harmonic b - harmonic a < harmonic c - harmonic b ∧
      harmonic (c - 1) - harmonic b ≤ harmonic b - harmonic a := by
  set A : ℝ := mid a
  set B : ℝ := mid b
  set C : ℝ := mid c
  set D : ℝ := A * C - B ^ 2
  have haR : (30 : ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hacR : (a : ℝ) < c := by exact_mod_cast hab.trans hbc
  have hbpos : 0 < (b : ℝ) := by linarith
  have hcpos : 0 < (c : ℝ) := by linarith
  have hA : 0 < A := by dsimp [A, mid]; positivity
  have hB : 0 < B := by dsimp [B, mid]; positivity
  have hC : 0 < C := by dsimp [C, mid]; positivity
  have haC : (a : ℝ) < C := by dsimp [C, mid]; linarith
  have hCa : C ≤ 9 * ((a : ℝ) + 1 / 2) := hc
  have ha2 : (30 : ℝ) * a ≤ (a : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr haR) (show 0 ≤ (a : ℝ) by positivity)]
  have hab2 : (a : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := by gcongr
  have hElo : 1 / (10 * (b : ℝ) ^ 2) < (1 / 25) / C := by
    rw [div_lt_div_iff₀ (by positivity) hC]
    nlinarith only [haR, ha2, hab2, hCa]
  have hEhi : 1 / (10 * (a : ℝ) ^ 2) ≤ (1 / 20) / C := by
    rw [div_le_div_iff₀ (by positivity) hC]
    nlinarith only [haR, ha2, hCa]
  have hDlo : (1 / 25) / C ≤ D / (A * C) := by
    rw [show (D / (A * C)) = (D / A) / C by rw [div_div]]
    exact (div_le_div_iff_of_pos_right hC).mpr ((le_div_iff₀ hA).mpr (by linarith [hlo]))
  have hDhi : D / (B ^ 2) ≤ (19 / 20) / C := by
    rw [div_le_div_iff₀ (by positivity) hC]
    have hmul := mul_le_mul_of_nonneg_left hhi (show 0 ≤ C + 19 / 20 by positivity)
    have hmain : (C + 19 / 20) * (9 / 10 * A) ≤ (19 / 20) * (A * C) := by
      have hlin : (C + 19 / 20) * (9 / 10) ≤ (19 / 20) * C := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hlin hA.le]
    have hB2 : B ^ 2 = A * C - D := by dsimp [D]; ring
    rw [hB2]
    nlinarith only [hmul.trans hmain]
  have hlog : Real.log (C / B) - Real.log (B / A) = Real.log (A * C / B ^ 2) := by
    rw [Real.log_div hC.ne' hB.ne', Real.log_div hB.ne' hA.ne',
      Real.log_div (by positivity) (by positivity), Real.log_mul hA.ne' hC.ne', Real.log_pow]
    ring
  have hlogLo : D / (A * C) ≤ Real.log (A * C / B ^ 2) := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < B ^ 2 / (A * C) by positivity)
    have hinv : (A * C / B ^ 2)⁻¹ = B ^ 2 / (A * C) := inv_div _ _
    rw [← hinv, Real.log_inv] at hh
    have he : D / (A * C) = 1 - B ^ 2 / (A * C) := by
      dsimp only [D]
      rw [sub_div, div_self (by positivity)]
    rw [he]
    linarith
  have hlogHi : Real.log (A * C / B ^ 2) ≤ D / B ^ 2 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < A * C / B ^ 2 by positivity)
    simpa only [D, sub_div, div_self (show B ^ 2 ≠ 0 by positivity)] using hh
  have ham := harmonic_diff_bounds a b (by omega) hab
  have hbm := harmonic_diff_bounds b c (by omega) hbc
  change Real.log (B / A) - _ ≤ _ ∧ _ < Real.log (B / A) at ham
  change Real.log (C / B) - _ ≤ _ ∧ _ < Real.log (C / B) at hbm
  have hg : (((harmonic b : ℚ) : ℝ) - ((harmonic a : ℚ) : ℝ)) <
      (((harmonic c : ℚ) : ℝ) - ((harmonic b : ℚ) : ℝ)) := by
    linarith only [ham.2, hbm.1, hlog, hElo.trans_le (hDlo.trans hlogLo)]
  have hg' : ((harmonic c : ℚ) : ℝ) - ((harmonic b : ℚ) : ℝ) -
      (((harmonic b : ℚ) : ℝ) - ((harmonic a : ℚ) : ℝ)) ≤ 1 / C := by
    have hsum : (19 / 20) / C + (1 / 20) / C = 1 / C := by ring
    linarith only [hbm.2, ham.1, hlog, hlogHi.trans hDhi, hEhi, hsum]
  have hce : (c : ℝ) < C := by dsimp [C, mid]; linarith
  have hcg : 1 / C ≤ 1 / (c : ℝ) := one_div_le_one_div_of_le hcpos hce.le
  have hcs : harmonic c = harmonic (c - 1) + (c : ℚ)⁻¹ := by
    simpa only [Nat.sub_add_cancel (show 0 < c by omega)] using harmonic_succ (c - 1)
  have hcsR : ((harmonic c : ℚ) : ℝ) = ((harmonic (c - 1) : ℚ) : ℝ) + 1 / (c : ℝ) := by
    have hh := congrArg (fun q : ℚ => (q : ℝ)) hcs
    simpa only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div] using hh
  constructor
  · exact_mod_cast hg
  · have hbefore : ((harmonic (c - 1) : ℚ) : ℝ) - ((harmonic b : ℚ) : ℝ) ≤
        ((harmonic b : ℚ) : ℝ) - ((harmonic a : ℚ) : ℝ) := by
      linarith only [hg'.trans hcg, hcsR]
    exact_mod_cast hbefore

/-- Transfer a bounded error about a geometric progression to midpoint product estimates. -/
private theorem midpoint_product {a b c : ℕ} {r l u : ℝ}
    (ha : 30 ≤ a) (hrl : 57 / 20 ≤ r) (hru : r ≤ 29 / 10)
    (hl : 0 ≤ l) (hu : u ≤ 2 / 5)
    (h₁ : l ≤ r * mid a - mid b ∧ r * mid a - mid b ≤ u)
    (h₂ : l ≤ r * mid b - mid c ∧ r * mid b - mid c ≤ u)
    (hlower : 1 / 25 ≤ 14 / 5 * l - u) (hupper : 29 / 10 * u - l ≤ 9 / 10) :
    mid c ≤ 9 * mid a ∧
      mid a / 25 ≤ mid a * mid c - mid b ^ 2 ∧
      mid a * mid c - mid b ^ 2 ≤ 9 / 10 * mid a := by
  have haR : (30 : ℝ) ≤ a := by exact_mod_cast ha
  have hA : (30 : ℝ) ≤ mid a := by dsimp [mid]; linarith
  have hA0 : 0 ≤ mid a := by linarith
  have hB0 : 0 ≤ mid b := by dsimp [mid]; positivity
  have hB : 14 / 5 * mid a ≤ mid b := by
    have hr := mul_le_mul_of_nonneg_right hrl hA0
    linarith only [hr, h₁.2, hu, hA]
  have hB' : mid b ≤ 29 / 10 * mid a := by
    have hr := mul_le_mul_of_nonneg_right hru hA0
    linarith only [hr, hl, h₁.1]
  have hC' : mid c ≤ 29 / 10 * mid b := by
    have hr := mul_le_mul_of_nonneg_right hru hB0
    linarith only [hr, hl, h₂.1]
  have hD : mid a * mid c - mid b ^ 2 =
      mid b * (r * mid a - mid b) - mid a * (r * mid b - mid c) := by ring
  have hu0 : 0 ≤ u := hl.trans (h₁.1.trans h₁.2)
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hC', hB', hA0]
  · rw [hD]
    have hb1 := mul_le_mul_of_nonneg_left h₁.1 hB0
    have hb2 := mul_le_mul_of_nonneg_right hB hl
    have ha2 := mul_le_mul_of_nonneg_left h₂.2 hA0
    have hb3 := mul_le_mul_of_nonneg_right hlower hA0
    nlinarith only [hb1, hb2, ha2, hb3]
  · rw [hD]
    have hb1 := mul_le_mul_of_nonneg_left h₁.2 hB0
    have hb2 := mul_le_mul_of_nonneg_right hB' hu0
    have ha2 := mul_le_mul_of_nonneg_left h₂.1 hA0
    have hb3 := mul_le_mul_of_nonneg_right hupper hA0
    nlinarith only [hb1, hb2, ha2, hb3]
private def blockThreshold (d : ℕ → ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => harmonic (d (n + 1)) - harmonic (d n)

private theorem blocks_from_denoms (h : ℕ) (d : ℕ → ℕ)
    (h0 : d 0 = h + 1) (hd : ∀ n, h < d n)
    (step : ∀ n, blockThreshold d n < harmonic (d (n + 1)) - harmonic (d n) ∧
      harmonic (d (n + 1) - 1) - harmonic (d n) ≤ blockThreshold d n) (n : ℕ) :
    blocks h n = (d n - h, blockThreshold d n) := by
  induction n with
  | zero => simp [blocks, h0, blockThreshold]
  | succ n ih =>
    have hx : d n - h + h = d n := Nat.sub_add_cancel (hd n).le
    have hy : d (n + 1) - h + h = d (n + 1) := Nat.sub_add_cancel (hd (n + 1)).le
    have hy' : d (n + 1) - h - 1 + h = d (n + 1) - 1 := by
      have := hd (n + 1)
      omega
    have hs : sInf {k : ℕ | blockThreshold d n < mass h (d n - h) k} = d (n + 1) - h := by
      apply least_endpoint (Nat.sub_pos_of_lt (hd (n + 1)))
      · simpa only [mass, hy', hx] using (step n).2
      · simpa only [mass, hy, hx] using (step n).1
    simp only [blocks, ih]
    rw [hs]
    simp only [mass, hx, hy, blockThreshold]

/-- Candidate denominators for the shift-three recurrence. -/
private def denom3 : ℕ → ℕ
  | 0 => 4
  | 1 => 12
  | 2 => 35
  | 3 => 101
  | n + 4 => 2 * denom3 (n + 3) + 2 * denom3 (n + 2) + denom3 (n + 1) + denom3 n + 2

private theorem denom3_grow (n : ℕ) : 2 * denom3 n ≤ denom3 (n + 1) := by
  match n with
  | 0 | 1 | 2 => decide
  | k + 3 => simp only [denom3]; omega

private theorem denom3_ge (n : ℕ) : 4 ≤ denom3 n := by
  induction n with
  | zero => decide
  | succ n ih => have := denom3_grow n; omega

private theorem denom3_inc (n : ℕ) : denom3 n < denom3 (n + 1) := by
  have := denom3_ge n
  have := denom3_grow n
  omega

private def v3 (n : ℕ) : ℝ := 5 * (denom3 n : ℝ) + 2

private theorem v3_rec (n : ℕ) :
    v3 (n + 4) = 2 * v3 (n + 3) + 2 * v3 (n + 2) + v3 (n + 1) + v3 n := by
  unfold v3
  simp only [denom3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem root3 :
    ∃ r : ℝ, (2863130743 / 10 ^ 9 : ℝ) ≤ r ∧ r ≤ (2863130744 / 10 ^ 9 : ℝ) ∧
      r ^ 4 - 2 * r ^ 3 - 2 * r ^ 2 - r - 1 = 0 := by
  let f : ℝ → ℝ := fun r => r ^ 4 - 2 * r ^ 3 - 2 * r ^ 2 - r - 1
  let l : ℝ := 2863130743 / 10 ^ 9
  let u : ℝ := 2863130744 / 10 ^ 9
  have hcont : ContinuousOn f (Set.Icc l u) := by fun_prop
  have hzero : (0 : ℝ) ∈ Set.Icc (f l) (f u) := by norm_num [f, l, u]
  obtain ⟨r, ⟨hr₁, hr₂⟩, hr₀⟩ := intermediate_value_Icc (by norm_num [l, u] : l ≤ u) hcont hzero
  exact ⟨r, hr₁, hr₂, hr₀⟩

private def err3 (r : ℝ) (n : ℕ) : ℝ := v3 (n + 1) - r * v3 n

private theorem err3_rec {r : ℝ} (hr : r ^ 4 - 2 * r ^ 3 - 2 * r ^ 2 - r - 1 = 0)
    (hpos : 0 < r) (n : ℕ) :
    err3 r (n + 3) = -(r - 2) * err3 r (n + 2) - (r ^ 2 - 2 * r - 2) * err3 r (n + 1) -
      r⁻¹ * err3 r n := by
  have he : r⁻¹ = r ^ 3 - 2 * r ^ 2 - 2 * r - 1 := by
    rw [inv_eq_one_div, div_eq_iff hpos.ne']
    nlinarith only [hr]
  unfold err3
  rw [he]
  simp only [Nat.add_assoc]
  linear_combination v3_rec n - v3 n * hr

private theorem err3_bound {r : ℝ} (hrl : (2863130743 / 10 ^ 9 : ℝ) ≤ r)
    (hru : r ≤ (2863130744 / 10 ^ 9 : ℝ))
    (hr : r ^ 4 - 2 * r ^ 3 - 2 * r ^ 2 - r - 1 = 0) :
    ∀ n : ℕ, 5 ≤ n → |err3 r n| ≤ 1 / 8 := by
  have hpos : 0 < r := by linarith
  let x := r - 2
  let y := r ^ 2 - 2 * r - 2
  let z := r⁻¹
  have hx : (86 / 100 : ℝ) ≤ x ∧ x ≤ 87 / 100 := by dsimp [x]; constructor <;> linarith
  have hyr : (2863 / 1000 : ℝ) ≤ r ∧ r ≤ 2864 / 1000 := by constructor <;> linarith
  have hy : (46 / 100 : ℝ) ≤ y ∧ y ≤ 48 / 100 := by
    dsimp [y]
    constructor
    · nlinarith only [hyr.1, mul_nonneg (sub_nonneg.mpr hyr.1) hpos.le]
    · nlinarith only [hyr.2, mul_nonneg (sub_nonneg.mpr hyr.2) hpos.le]
  have hz : (34 / 100 : ℝ) ≤ z ∧ z ≤ 36 / 100 := by
    dsimp [z]
    rw [inv_eq_one_div, le_div_iff₀ hpos, div_le_iff₀ hpos]
    constructor <;> linarith
  obtain ⟨hxlo, hxhi⟩ := hx
  obtain ⟨hylo, hyhi⟩ := hy
  obtain ⟨hzlo, hzhi⟩ := hz
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hxx : |x ^ 2 - y| ≤ 3 / 10 := by
    rw [abs_le]
    have hlo : (86 / 100 : ℝ) ^ 2 ≤ x ^ 2 := by gcongr
    have hhi : x ^ 2 ≤ (87 / 100 : ℝ) ^ 2 := by gcongr
    constructor <;> linarith only [hlo, hhi, hylo, hyhi]
  have hxy : |x * y - z| ≤ 1 / 10 := by
    rw [abs_le]
    have hlo : (86 / 100 : ℝ) * (46 / 100) ≤ x * y := by gcongr
    have hhi : x * y ≤ (87 / 100 : ℝ) * (48 / 100) := by gcongr
    constructor <;> linarith only [hlo, hhi, hzlo, hzhi]
  have hxz : |x * z| ≤ 2 / 5 := by
    rw [abs_of_nonneg (mul_nonneg hx0 hz0)]
    have hhi : x * z ≤ (87 / 100 : ℝ) * (36 / 100) := by gcongr
    linarith only [hhi]
  have hrec (n : ℕ) :
      err3 r (n + 4) = (x ^ 2 - y) * err3 r (n + 2) +
        (x * y - z) * err3 r (n + 1) + x * z * err3 r n := by
    have h0 : err3 r (n + 3) = -x * err3 r (n + 2) - y * err3 r (n + 1) - z * err3 r n :=
      err3_rec hr hpos n
    have h1 : err3 r (n + 4) = -x * err3 r (n + 3) - y * err3 r (n + 2) - z * err3 r (n + 1) :=
      err3_rec hr hpos (n + 1)
    rw [h1, h0]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n < 9
    · interval_cases n
      all_goals rw [abs_le]; norm_num [err3, v3, denom3]; constructor <;> linarith
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have h0 := ih k (by omega) (by omega)
      have h1 := ih (k + 1) (by omega) (by omega)
      have h2 := ih (k + 2) (by omega) (by omega)
      rw [hrec]
      have hsum : |(x ^ 2 - y) * err3 r (k + 2) + (x * y - z) * err3 r (k + 1) +
          x * z * err3 r k| ≤
          |(x ^ 2 - y) * err3 r (k + 2)| + |(x * y - z) * err3 r (k + 1)| +
            |x * z * err3 r k| := by
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      refine hsum.trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      have hp2 : |x ^ 2 - y| * |err3 r (k + 2)| ≤ (3 / 10) * (1 / 8) := by gcongr
      have hp1 : |x * y - z| * |err3 r (k + 1)| ≤ (1 / 10) * (1 / 8) := by gcongr
      have hp0 : |x * z| * |err3 r k| ≤ (2 / 5) * (1 / 8) := by gcongr
      linarith only [hp2, hp1, hp0]

private theorem step3 (n : ℕ) :
    blockThreshold denom3 n < harmonic (denom3 (n + 1)) - harmonic (denom3 n) ∧
      harmonic (denom3 (n + 1) - 1) - harmonic (denom3 n) ≤ blockThreshold denom3 n := by
  by_cases hsmall : n < 3
  · interval_cases n
    all_goals norm_num [blockThreshold, denom3, harmonic_succ, harmonic_zero]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [blockThreshold]
  have hge : 30 ≤ denom3 k := by
    have hk : 2 ≤ k := by omega
    have hm : Monotone denom3 := monotone_nat_of_le_succ (fun i => (denom3_inc i).le)
    exact (by decide : 30 ≤ denom3 2).trans (hm hk)
  have hab := denom3_inc k
  have hbc := denom3_inc (k + 1)
  have hbnds : mid (denom3 (k + 2)) ≤ 9 * mid (denom3 k) ∧
      mid (denom3 k) / 25 ≤ mid (denom3 k) * mid (denom3 (k + 2)) - mid (denom3 (k + 1)) ^ 2 ∧
      mid (denom3 k) * mid (denom3 (k + 2)) - mid (denom3 (k + 1)) ^ 2 ≤ 9 / 10 * mid (denom3 k) := by
    by_cases hsmallk : k < 5
    · interval_cases k <;> norm_num [mid, denom3]
    obtain ⟨r, hrl, hru, hr⟩ := root3
    have hmid (j : ℕ) (hj : 5 ≤ j) :
        (16 / 100 : ℝ) ≤ r * mid (denom3 j) - mid (denom3 (j + 1)) ∧
          r * mid (denom3 j) - mid (denom3 (j + 1)) ≤ 22 / 100 := by
      have he := abs_le.mp (err3_bound hrl hru hr j hj)
      dsimp [err3, v3] at he
      unfold mid
      constructor <;> linarith [he.1, he.2]
    exact midpoint_product hge (by linarith) (by linarith) (by norm_num) (by norm_num)
      (hmid k (by omega)) (hmid (k + 1) (by omega)) (by norm_num) (by norm_num)
  exact midpoint_greedy hge hab hbc hbnds.1 hbnds.2.1 hbnds.2.2

private theorem shift3 (n : ℕ) :
    a 3 (n + 5) = 3 * a 3 (n + 4) - a 3 (n + 2) - a 3 n := by
  have hd (j : ℕ) : a 3 j + 3 = (denom3 j : ℤ) := by
    have hj : 3 < denom3 j := (by decide : 3 < 4).trans_le (denom3_ge j)
    have h := blocks_from_denoms 3 denom3 rfl (fun j => (by decide : 3 < 4).trans_le (denom3_ge j))
      step3 j
    simp only [a, h]
    exact_mod_cast Nat.sub_add_cancel hj.le
  have r0 : (denom3 (n + 4) : ℤ) =
      2 * (denom3 (n + 3) : ℤ) + 2 * (denom3 (n + 2) : ℤ) + denom3 (n + 1) + denom3 n + 2 := by
    simp only [denom3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have r1 : (denom3 (n + 5) : ℤ) =
      2 * (denom3 (n + 4) : ℤ) + 2 * (denom3 (n + 3) : ℤ) + denom3 (n + 2) + denom3 (n + 1) + 2 := by
    change (denom3 ((n + 1) + 4) : ℤ) = _
    simp only [denom3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [r0, r1, hd n, hd (n + 2), hd (n + 4), hd (n + 5)]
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

private def vR (n : ℕ) : ℝ := 3 * (u n : ℝ) + 1

private lemma vR_rec (n : ℕ) :
    vR (n + 3) = 3 * vR (n + 2) - vR (n + 1) + 2 * vR n := by
  unfold vR
  have h : (u (n + 3) : ℝ) = 3 * (u (n + 2) : ℝ) - (u (n + 1) : ℝ) + 2 * (u n : ℝ) + 1 := by
    exact_mod_cast u_rec n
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


private def denom4 (n : ℕ) : ℕ := (u n).toNat

private theorem denom4_cast (n : ℕ) : (denom4 n : ℤ) = u n := by
  have hu := u_ge_five n
  exact Int.toNat_of_nonneg (by omega)

private theorem denom4_cast_real (n : ℕ) : (denom4 n : ℝ) = (u n : ℝ) := by
  exact_mod_cast denom4_cast n

private theorem denom4_inc (n : ℕ) : denom4 n < denom4 (n + 1) := by
  have hn := denom4_cast n
  have hs := denom4_cast (n + 1)
  have hg := u_strictMono n
  omega

private theorem step4 (n : ℕ) :
    blockThreshold denom4 n < harmonic (denom4 (n + 1)) - harmonic (denom4 n) ∧
      harmonic (denom4 (n + 1) - 1) - harmonic (denom4 n) ≤ blockThreshold denom4 n := by
  by_cases hsmall : n < 3
  · have h0 : denom4 0 = 5 := by decide
    have h1 : denom4 1 = 15 := by decide
    have h2 : denom4 2 = 44 := by decide
    have h3 : denom4 3 = 128 := by decide
    interval_cases n
    all_goals norm_num [blockThreshold, h0, h1, h2, h3, harmonic_succ, harmonic_zero]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [blockThreshold]
  obtain ⟨r, hrl, hru, hr⟩ := exists_root
  have hmid (j : ℕ) (hj : 1 ≤ j) :
      (24 / 100 : ℝ) ≤ r * mid (denom4 j) - mid (denom4 (j + 1)) ∧
        r * mid (denom4 j) - mid (denom4 (j + 1)) ≤ 385 / 1000 := by
    have he := abs_le.mp (err_bound r hrl hru hr j hj)
    dsimp [vR] at he
    simp only [mid, denom4_cast_real]
    constructor <;> linarith [he.1, he.2]
  have hge : 30 ≤ denom4 k := by
    have hk : 2 ≤ k := by omega
    have hm : Monotone denom4 := monotone_nat_of_le_succ (fun i => (denom4_inc i).le)
    exact (by decide : 30 ≤ denom4 2).trans (hm hk)
  obtain ⟨hc, hlo, hhi⟩ := midpoint_product hge (by linarith) (by linarith) (by norm_num) (by norm_num)
    (hmid k (by omega)) (hmid (k + 1) (by omega)) (by norm_num) (by norm_num)
  exact midpoint_greedy hge (denom4_inc k) (denom4_inc (k + 1)) hc hlo hhi

private theorem shift4 (n : ℕ) :
    a 4 (n + 4) = 4 * a 4 (n + 3) - 4 * a 4 (n + 2) + 3 * a 4 (n + 1) - 2 * a 4 n := by
  have hd (j : ℕ) : 4 < denom4 j := by
    have := denom4_cast j
    have := u_ge_five j
    omega
  have hu (j : ℕ) : a 4 j + 4 = u j := by
    have hb := blocks_from_denoms 4 denom4 rfl hd step4 j
    have hx : (denom4 j - 4 : ℕ) + 4 = denom4 j := Nat.sub_add_cancel (hd j).le
    have hx' : ((denom4 j - 4 : ℕ) : ℤ) + 4 = (denom4 j : ℤ) := by exact_mod_cast hx
    simp only [a, hb]
    rw [hx', denom4_cast]
  linarith only [u_rec4 n, hu n, hu (n + 1), hu (n + 2), hu (n + 3), hu (n + 4)]
end A225918

namespace OMA.R_oeis_a225918_R1

/-- The remaining recurrence problem at shift five. -/
def H1 : Prop := OMA.S_oeis_a225918.linearlyRecurrent 5

/-- The remaining recurrence problem at shift six. -/
def H2 : Prop := OMA.S_oeis_a225918.linearlyRecurrent 6

/-- The remaining recurrence problem at shift seven. -/
def H3 : Prop := OMA.S_oeis_a225918.linearlyRecurrent 7

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a225918.main := by
  intro h5 h6 h7
  refine ⟨fun _ hh n => A225918.small_shifts hh n, A225918.shift3, A225918.shift4, ?_⟩
  intro h hlo hhi
  interval_cases h <;> assumption

end OMA.R_oeis_a225918_R1

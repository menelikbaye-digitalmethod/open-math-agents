import OMAStatements.S_mo_429676
import Mathlib

open OMA.S_mo_429676

section Helpers

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def vec2 (a b : ℝ) : E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp]
private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := by
  simp [vec2]

@[simp]
private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := by
  simp [vec2]

private lemma norm_sq_E2 (p : E2) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_vec2 (a b : ℝ) (v : E2) :
    @inner ℝ E2 _ (vec2 a b) v = a * v 0 + b * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [vec2, mul_comm]

private lemma toDual_vec2 (a b : ℝ) :
    InnerProductSpace.toDual ℝ E2 (vec2 a b) =
      a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
  ext v
  simp [InnerProductSpace.toDual_apply_apply, inner_vec2]

private lemma hasDerivAt_vec2 {g₀ g₁ : ℝ → ℝ} {g₀' g₁' t : ℝ}
    (h0 : HasDerivAt g₀ g₀' t) (h1 : HasDerivAt g₁ g₁' t) :
    HasDerivAt (fun s => vec2 (g₀ s) (g₁ s)) (vec2 g₀' g₁') t := by
  have hpi : HasDerivAt (fun s => ![g₀ s, g₁ s]) ![g₀', g₁'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi

/-! ### Part 1: Auxiliary 1D functions `fFun` and `bFun` -/

private noncomputable def fFun (u : ℝ) : ℝ := Real.pi / 2 - Real.arctan u

private lemma fFun_pos (u : ℝ) : 0 < fFun u := by
  dsimp [fFun]
  linarith [Real.arctan_lt_pi_div_two u]

private lemma fFun_lt_four (u : ℝ) : fFun u < 4 := by
  dsimp [fFun]
  have h1 := Real.neg_pi_div_two_lt_arctan u
  have h2 := Real.pi_lt_four
  linarith

private lemma hasDerivAt_fFun (u : ℝ) : HasDerivAt fFun (-(1 + u ^ 2)⁻¹) u := by
  have h := (hasDerivAt_const u (Real.pi / 2)).fun_sub (Real.hasDerivAt_arctan u)
  exact h.congr_deriv (by ring)

private lemma arctan_ge_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t / 2 ≤ Real.arctan t := by
  let g : ℝ → ℝ := fun s => Real.arctan s - s / 2
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (1 / (1 + s ^ 2) - 1 / 2) s := by
    intro s
    have h1 := Real.hasDerivAt_arctan s
    have h2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const 2
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (continuous_iff_continuousAt.mpr fun s => (hg_deriv s).continuousAt).continuousOn
    · exact fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hg_deriv s).deriv]
      have hsq : 1 + s ^ 2 ≤ 2 := by nlinarith [hs.1, hs.2]
      have hpos : (0 : ℝ) < 1 + s ^ 2 := by positivity
      have hinv : (1 / 2 : ℝ) ≤ 1 / (1 + s ^ 2) := by
        rw [one_div_le_one_div (by norm_num) hpos]
        exact hsq
      linarith
  have h0 : g 0 ≤ g t := hmono (Set.left_mem_Icc.mpr (by norm_num)) ⟨ht0, ht1⟩ ht0
  dsimp [g] at h0
  simp only [Real.arctan_zero, zero_div, sub_zero] at h0
  linarith

private lemma fFun_mul_sqrt_ge (u : ℝ) : (1 / 4 : ℝ) ≤ fFun u * Real.sqrt (u ^ 2 + 1 / 4) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt_half : (1 / 2 : ℝ) ≤ Real.sqrt (u ^ 2 + 1 / 4) := by
    have h1 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h1]
    exact Real.sqrt_le_sqrt (by nlinarith)
  by_cases hu0 : u ≤ 0
  · have harc : Real.arctan u ≤ 0 := by
      simpa using Real.arctan_mono hu0
    have hf : (3 / 2 : ℝ) ≤ fFun u := by
      dsimp [fFun]; linarith
    nlinarith
  · push Not at hu0
    by_cases hu1 : u ≤ 1
    · have harc : Real.arctan u ≤ Real.pi / 4 := by
        simpa [Real.arctan_one] using Real.arctan_mono hu1
      have hf : (3 / 4 : ℝ) ≤ fFun u := by
        dsimp [fFun]; linarith
      nlinarith
    · push Not at hu1
      have hinv_pos : 0 ≤ u⁻¹ := inv_nonneg.mpr (le_of_lt hu0)
      have hinv_le : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hu1)
      have hfeq : fFun u = Real.arctan u⁻¹ := by
        dsimp [fFun]
        linarith [Real.arctan_inv_of_pos hu0]
      have hf : u⁻¹ / 2 ≤ fFun u := by
        rw [hfeq]
        exact arctan_ge_half hinv_pos hinv_le
      have hsqrt_u : u ≤ Real.sqrt (u ^ 2 + 1 / 4) := by
        calc
          u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu0)).symm
          _ ≤ Real.sqrt (u ^ 2 + 1 / 4) := Real.sqrt_le_sqrt (by linarith)
      have hprod : (u⁻¹ / 2) * u ≤ fFun u * Real.sqrt (u ^ 2 + 1 / 4) :=
        mul_le_mul hf hsqrt_u (le_of_lt hu0) (le_of_lt (fFun_pos u))
      have hcancel : (u⁻¹ / 2) * u = 1 / 2 := by
        field_simp [hu0.ne']
      linarith

private noncomputable def bFun (w : ℝ) : ℝ :=
  if |w| ≤ 1 / 2 then (1 - 4 * w ^ 2) ^ 2 else 0

private noncomputable def bDeriv (w : ℝ) : ℝ :=
  if |w| ≤ 1 / 2 then -16 * w * (1 - 4 * w ^ 2) else 0

private lemma bFun_nonneg (w : ℝ) : 0 ≤ bFun w := by
  dsimp [bFun]
  split_ifs <;> positivity

private lemma bFun_le_one (w : ℝ) : bFun w ≤ 1 := by
  dsimp [bFun]
  split_ifs with h
  · have hw2 : 0 ≤ 4 * w ^ 2 := by positivity
    have hw2' : 4 * w ^ 2 ≤ 1 := by
      have : w ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg w) h 2
      linarith
    nlinarith
  · norm_num

private lemma bFun_zero : bFun 0 = 1 := by
  simp [bFun]

private lemma bDeriv_zero : bDeriv 0 = 0 := by
  simp [bDeriv]

private lemma abs_bDeriv_le_eight (w : ℝ) : |bDeriv w| ≤ 8 := by
  dsimp [bDeriv]
  split_ifs with h
  · have hw2 : 4 * w ^ 2 ≤ 1 := by
      have : w ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg w) h 2
      linarith
    have h1 : 0 ≤ 1 - 4 * w ^ 2 := by linarith
    have h2 : 1 - 4 * w ^ 2 ≤ 1 := by nlinarith
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16), abs_of_nonneg h1]
    nlinarith [abs_nonneg w]
  · norm_num

private lemma bFun_eq_zero_of_ge {w : ℝ} (hw : 1 / 2 ≤ |w|) : bFun w = 0 := by
  dsimp [bFun]
  split_ifs with h
  · have hEq : |w| = 1 / 2 := le_antisymm h hw
    have hw2 : w ^ 2 = 1 / 4 := by
      rw [← sq_abs, hEq]; norm_num
    rw [hw2]; norm_num
  · rfl

private lemma bDeriv_eq_zero_of_ge {w : ℝ} (hw : 1 / 2 ≤ |w|) : bDeriv w = 0 := by
  dsimp [bDeriv]
  split_ifs with h
  · have hEq : |w| = 1 / 2 := le_antisymm h hw
    have hw2 : w ^ 2 = 1 / 4 := by
      rw [← sq_abs, hEq]; norm_num
    rw [hw2]; norm_num
  · rfl

private lemma hasDerivAt_bFun (w : ℝ) : HasDerivAt bFun (bDeriv w) w := by
  rcases lt_trichotomy |w| (1 / 2 : ℝ) with hlt | heq | hgt
  · have hev : bFun =ᶠ[nhds w] fun t => (1 - 4 * t ^ 2) ^ 2 := by
      have hopen : IsOpen {t : ℝ | |t| < 1 / 2} :=
        isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with t ht
      simp only [bFun, le_of_lt ht, ↓reduceIte]
    have hd : HasDerivAt (fun t : ℝ => (1 - 4 * t ^ 2) ^ 2) (-16 * w * (1 - 4 * w ^ 2)) w := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - 4 * t ^ 2) (0 - 4 * (2 * w ^ (2 - 1))) w :=
        (hasDerivAt_const w 1).fun_sub ((hasDerivAt_pow 2 w).const_mul 4)
      exact (h1.pow 2).congr_deriv (by ring)
    have hbd : bDeriv w = -16 * w * (1 - 4 * w ^ 2) := by
      simp only [bDeriv, le_of_lt hlt, ↓reduceIte]
    rw [hbd]
    exact hd.congr_of_eventuallyEq hev
  · have hbw : bFun w = 0 := bFun_eq_zero_of_ge (le_of_eq heq.symm)
    have hbd : bDeriv w = 0 := bDeriv_eq_zero_of_ge (le_of_eq heq.symm)
    rw [hbd, hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ t : ℝ, ‖t⁻¹ • (bFun (w + t) - bFun w)‖ ≤ 16 * |t| := by
      intro t
      rw [hbw, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases ht : |w + t| ≤ 1 / 2
      · have hw2 : w ^ 2 = 1 / 4 := by rw [← sq_abs, heq]; norm_num
        have hsum : |2 * w + t| ≤ 1 := by
          have : 2 * w + t = w + (w + t) := by ring
          rw [this]
          calc
            |w + (w + t)| ≤ |w| + |w + t| := abs_add_le w (w + t)
            _ ≤ 1 / 2 + 1 / 2 := by linarith [heq]
            _ = 1 := by norm_num
        have hsum_sq : (2 * w + t) ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (2 * w + t)]
        have hval : bFun (w + t) = 16 * t ^ 2 * (2 * w + t) ^ 2 := by
          simp only [bFun, ht, ↓reduceIte]
          have : 1 - 4 * (w + t) ^ 2 = -4 * t * (2 * w + t) := by linarith [hw2]
          rw [this]; ring
        have hle : |bFun (w + t)| ≤ 16 * |t| ^ 2 := by
          rw [hval, abs_of_nonneg (by positivity), sq_abs]
          nlinarith [sq_nonneg t]
        by_cases ht0 : t = 0
        · simp [ht0]
        · have habs : 0 < |t| := abs_pos.mpr ht0
          calc
            |t|⁻¹ * |bFun (w + t)| ≤ |t|⁻¹ * (16 * |t| ^ 2) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (abs_nonneg t))
            _ = 16 * |t| := by field_simp [habs.ne']
      · simp only [bFun, ht, ↓reduceIte, abs_zero, mul_zero]
        positivity
    refine squeeze_zero_norm hbound ?_
    have hlim : Filter.Tendsto (fun t : ℝ => 16 * |t|) (nhds 0) (nhds (16 * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).continuousAt.tendsto
    simpa using hlim.mono_left nhdsWithin_le_nhds
  · have hev : bFun =ᶠ[nhds w] 0 := by
      have hopen : IsOpen {t : ℝ | 1 / 2 < |t|} :=
        isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hgt] with t ht
      simp only [bFun, not_le.mpr ht, ↓reduceIte, Pi.zero_apply]
    have hbd : bDeriv w = 0 := bDeriv_eq_zero_of_ge (le_of_lt hgt)
    rw [hbd]
    exact (hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq hev

/-! ### Part 2: Potential `GFun` and its gradient -/

private def uFun (p : E2) : ℝ := (p 0) ^ 2 - (p 1) ^ 2
private def vFun (p : E2) : ℝ := 2 * p 0 * p 1

private noncomputable def GFun (p : E2) : ℝ :=
  if 0 < p 0 ∧ 0 < p 1 then -fFun (uFun p) * bFun (vFun p - 1) else 0

private noncomputable def AFun (p : E2) : ℝ := bFun (vFun p - 1) / (1 + (uFun p) ^ 2)
private noncomputable def BFun (p : E2) : ℝ := -fFun (uFun p) * bDeriv (vFun p - 1)

private def ridgeSet : Set E2 :=
  {p | 0 < p 0 ∧ 0 < p 1 ∧ 1 / 2 < vFun p ∧ vFun p < 3 / 2}

private lemma continuous_coord (i : Fin 2) : Continuous (fun p : E2 => p i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private lemma hasFDerivAt_coord (i : Fin 2) (p : E2) :
    HasFDerivAt (fun q : E2 => q i) (EuclideanSpace.proj (𝕜 := ℝ) i) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma hasGradientAt_GFun_pos {p : E2} (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    HasGradientAt GFun
      (vec2 (2 * AFun p * p 0 + 2 * BFun p * p 1) (-2 * AFun p * p 1 + 2 * BFun p * p 0)) p := by
  let L0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let L1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun q : E2 => q 0) L0 p := hasFDerivAt_coord 0 p
  have h1 : HasFDerivAt (fun q : E2 => q 1) L1 p := hasFDerivAt_coord 1 p
  have hu : HasFDerivAt uFun ((2 * p 0) • L0 - (2 * p 1) • L1) p := by
    have h0sq : HasFDerivAt (fun q : E2 => (q 0) ^ 2) ((2 * p 0) • L0) p := by
      simpa [mul_comm, smul_smul] using h0.pow 2
    have h1sq : HasFDerivAt (fun q : E2 => (q 1) ^ 2) ((2 * p 1) • L1) p := by
      simpa [mul_comm, smul_smul] using h1.pow 2
    exact h0sq.fun_sub h1sq
  have hv : HasFDerivAt (fun q : E2 => vFun q - 1) ((2 * p 1) • L0 + (2 * p 0) • L1) p := by
    have hprod : HasFDerivAt (fun q : E2 => q 0 * q 1) (p 0 • L1 + p 1 • L0) p := h0.fun_mul h1
    have h2 : HasFDerivAt vFun ((2 : ℝ) • (p 0 • L1 + p 1 • L0)) p := by
      have heq : vFun = fun q : E2 => 2 * (q 0 * q 1) := by ext q; dsimp [vFun]; ring
      rw [heq]
      exact hprod.const_mul 2
    have hsub := h2.sub_const 1
    refine hsub.congr_fderiv ?_
    ext v
    simp [L0, L1]
    ring
  have hf : HasFDerivAt (fun q : E2 => -fFun (uFun q))
      ((1 + (uFun p) ^ 2)⁻¹ • ((2 * p 0) • L0 - (2 * p 1) • L1)) p := by
    have hcomp := (hasDerivAt_fFun (uFun p)).comp_hasFDerivAt p hu
    have hneg := hcomp.fun_neg
    refine hneg.congr_fderiv ?_
    ext v
    simp [L0, L1]
  have hb : HasFDerivAt (fun q : E2 => bFun (vFun q - 1))
      (bDeriv (vFun p - 1) • ((2 * p 1) • L0 + (2 * p 0) • L1)) p := by
    simpa [Function.comp_def] using (hasDerivAt_bFun (vFun p - 1)).comp_hasFDerivAt p hv
  have hmul : HasFDerivAt (fun q : E2 => -fFun (uFun q) * bFun (vFun q - 1))
      ((-fFun (uFun p)) • (bDeriv (vFun p - 1) • ((2 * p 1) • L0 + (2 * p 0) • L1)) +
       bFun (vFun p - 1) • ((1 + (uFun p) ^ 2)⁻¹ • ((2 * p 0) • L0 - (2 * p 1) • L1))) p :=
    hf.fun_mul hb
  have hev : GFun =ᶠ[nhds p] fun q : E2 => -fFun (uFun q) * bFun (vFun q - 1) := by
    have hopen : IsOpen {q : E2 | 0 < q 0 ∧ 0 < q 1} :=
      (isOpen_lt continuous_const (continuous_coord 0)).inter
        (isOpen_lt continuous_const (continuous_coord 1))
    filter_upwards [hopen.mem_nhds ⟨hp0, hp1⟩] with q hq
    simp [GFun, hq]
  have hG := hmul.congr_of_eventuallyEq hev
  rw [hasGradientAt_iff_hasFDerivAt, toDual_vec2]
  refine hG.congr_fderiv ?_
  ext v
  simp [L0, L1, AFun, BFun, div_eq_mul_inv]
  ring

private lemma hasGradientAt_GFun_zero {p : E2} (hnp : ¬ (0 < p 0 ∧ 0 < p 1)) :
    HasGradientAt GFun 0 p := by
  have hev : GFun =ᶠ[nhds p] 0 := by
    by_cases hneg : p 0 < 0 ∧ p 1 < 0
    · have hopen : IsOpen {q : E2 | q 0 < 0 ∧ q 1 < 0} :=
        (isOpen_lt (continuous_coord 0) continuous_const).inter
          (isOpen_lt (continuous_coord 1) continuous_const)
      filter_upwards [hopen.mem_nhds hneg] with q hq
      have : ¬ (0 < q 0 ∧ 0 < q 1) := by intro h; linarith [h.1, hq.1]
      simp [GFun, this]
    · have hprod : p 0 * p 1 ≤ 0 := by
        by_contra hpos
        push Not at hpos
        rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hnp ⟨h1, h2⟩
        · exact hneg ⟨h1, h2⟩
      have hv : (1 / 2 : ℝ) < |vFun p - 1| := by
        dsimp [vFun]
        have : 2 * p 0 * p 1 - 1 ≤ -1 := by linarith
        rw [abs_of_neg (by linarith)]
        linarith
      have hcont : Continuous (fun q : E2 => |vFun q - 1|) :=
        (((continuous_const.mul (continuous_coord 0)).mul (continuous_coord 1)).sub
          continuous_const).abs
      have hopen : IsOpen {q : E2 | 1 / 2 < |vFun q - 1|} :=
        isOpen_lt continuous_const hcont
      filter_upwards [hopen.mem_nhds hv] with q hq
      have hbq : bFun (vFun q - 1) = 0 := bFun_eq_zero_of_ge (le_of_lt hq)
      simp [GFun, hbq]
  rw [hasGradientAt_iff_hasFDerivAt, map_zero]
  exact (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hev

private lemma differentiable_GFun : Differentiable ℝ GFun := by
  intro p
  by_cases hp : 0 < p 0 ∧ 0 < p 1
  · exact (hasGradientAt_GFun_pos hp.1 hp.2).differentiableAt
  · exact (hasGradientAt_GFun_zero hp).differentiableAt

private lemma gradient_GFun_pos {p : E2} (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    gradient GFun p =
      vec2 (2 * AFun p * p 0 + 2 * BFun p * p 1) (-2 * AFun p * p 1 + 2 * BFun p * p 0) :=
  (hasGradientAt_GFun_pos hp0 hp1).gradient

private lemma gradient_GFun_eq_zero_of_not_mem {p : E2} (hp : p ∉ ridgeSet) :
    gradient GFun p = 0 := by
  by_cases hpos : 0 < p 0 ∧ 0 < p 1
  · have hge : (1 / 2 : ℝ) ≤ |vFun p - 1| := by
      by_contra hlt
      push Not at hlt
      rw [abs_lt] at hlt
      exact hp ⟨hpos.1, hpos.2, by linarith, by linarith⟩
    have hb0 : bFun (vFun p - 1) = 0 := bFun_eq_zero_of_ge hge
    have hbd0 : bDeriv (vFun p - 1) = 0 := bDeriv_eq_zero_of_ge hge
    rw [gradient_GFun_pos hpos.1 hpos.2]
    have hA : AFun p = 0 := by simp [AFun, hb0]
    have hB : BFun p = 0 := by simp [BFun, hbd0]
    rw [hA, hB]
    ext i
    fin_cases i <;> simp
  · exact (hasGradientAt_GFun_zero hpos).gradient

/-! ### Part 3: Unbounded gradient-ascent trajectory -/

private noncomputable def HFun (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u * Real.sqrt (u ^ 2 + 1) + Real.arsinh u)

private lemma hasDerivAt_HFun (u : ℝ) : HasDerivAt HFun (Real.sqrt (u ^ 2 + 1)) u := by
  have hpos : 0 < u ^ 2 + 1 := by positivity
  have hne : u ^ 2 + 1 ≠ 0 := hpos.ne'
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * u) u := by
    simpa using ((hasDerivAt_pow 2 u).add_const 1)
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (s ^ 2 + 1))
      (2 * u / (2 * Real.sqrt (u ^ 2 + 1))) u :=
    hsq.sqrt hne
  have hmul : HasDerivAt (fun s : ℝ => s * Real.sqrt (s ^ 2 + 1))
      (1 * Real.sqrt (u ^ 2 + 1) + u * (2 * u / (2 * Real.sqrt (u ^ 2 + 1)))) u :=
    (hasDerivAt_id u).fun_mul hsqrt
  have harsinh : HasDerivAt Real.arsinh (Real.sqrt (1 + u ^ 2))⁻¹ u :=
    Real.hasDerivAt_arsinh u
  have hsum := (hmul.fun_add harsinh).const_mul (1 / 2 : ℝ)
  refine hsum.congr_deriv ?_
  have hr_pos : 0 < Real.sqrt (u ^ 2 + 1) := Real.sqrt_pos.mpr hpos
  have hr_ne : Real.sqrt (u ^ 2 + 1) ≠ 0 := hr_pos.ne'
  have hcomm : 1 + u ^ 2 = u ^ 2 + 1 := by ring
  rw [hcomm]
  field_simp [hr_ne]
  rw [Real.sq_sqrt (le_of_lt hpos)]
  ring

private lemma strictMono_HFun : StrictMono HFun := by
  apply strictMono_of_deriv_pos
  intro u
  rw [(hasDerivAt_HFun u).deriv]
  exact Real.sqrt_pos.mpr (by positivity)

private lemma HFun_zero : HFun 0 = 0 := by
  simp [HFun]

private lemma HFun_sub_id_monotone : Monotone (fun u => HFun u - u) := by
  apply monotone_of_deriv_nonneg
  · exact fun u => ((hasDerivAt_HFun u).fun_sub (hasDerivAt_id' u)).differentiableAt
  · intro u
    rw [((hasDerivAt_HFun u).fun_sub (hasDerivAt_id' u)).deriv]
    have : (1 : ℝ) ≤ Real.sqrt (u ^ 2 + 1) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (u ^ 2 + 1) := Real.sqrt_le_sqrt (by nlinarith)
    linarith

private lemma HFun_ge_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ HFun u := by
  have h := HFun_sub_id_monotone hu
  simp [HFun_zero] at h
  linarith

private lemma HFun_le_of_nonpos {u : ℝ} (hu : u ≤ 0) : HFun u ≤ u := by
  have h := HFun_sub_id_monotone hu
  simp [HFun_zero] at h
  linarith

private lemma continuous_HFun : Continuous HFun :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_HFun u).continuousAt

private lemma surjective_HFun : Function.Surjective HFun := by
  intro y
  let M : ℝ := |y| + 1
  have hM : 0 ≤ M := by positivity
  have hlow : HFun (-M) ≤ y := by
    have h1 : HFun (-M) ≤ -M := HFun_le_of_nonpos (by linarith)
    have h2 : -M ≤ y := by
      have := neg_abs_le y
      linarith
    linarith
  have hhigh : y ≤ HFun M := by
    have h1 : M ≤ HFun M := HFun_ge_of_nonneg hM
    have h2 : y ≤ M := by
      have := le_abs_self y
      linarith
    linarith
  have hmem : y ∈ Set.Icc (HFun (-M)) (HFun M) := ⟨hlow, hhigh⟩
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by linarith : -M ≤ M) continuous_HFun.continuousOn hmem
  exact ⟨u, hu⟩

private noncomputable def HHomeo : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective HFun strictMono_HFun surjective_HFun).toHomeomorph

private lemma HFun_HHomeo_symm (y : ℝ) : HFun (HHomeo.symm y) = y :=
  HHomeo.apply_symm_apply y

private lemma HHomeo_symm_HFun (u : ℝ) : HHomeo.symm (HFun u) = u :=
  HHomeo.symm_apply_apply u

private lemma hasDerivAt_HHomeo_symm (y : ℝ) :
    HasDerivAt HHomeo.symm (Real.sqrt ((HHomeo.symm y) ^ 2 + 1))⁻¹ y := by
  have hd : HasDerivAt HFun (Real.sqrt ((HHomeo.symm y) ^ 2 + 1)) (HHomeo.symm y) :=
    hasDerivAt_HFun (HHomeo.symm y)
  have hne : Real.sqrt ((HHomeo.symm y) ^ 2 + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hleft : ∀ᶠ z in nhds y, HFun (HHomeo.symm z) = z :=
    Filter.Eventually.of_forall HFun_HHomeo_symm
  exact hd.of_local_left_inverse HHomeo.symm.continuous.continuousAt hne hleft

private noncomputable def uTraj (t : ℝ) : ℝ := HHomeo.symm (4 * t)

private lemma hasDerivAt_uTraj (t : ℝ) :
    HasDerivAt uTraj (4 / Real.sqrt ((uTraj t) ^ 2 + 1)) t := by
  have h1 := hasDerivAt_HHomeo_symm (4 * t)
  have h2 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
    simpa using (hasDerivAt_id t).const_mul 4
  exact (h1.comp t h2).congr_deriv (by dsimp [uTraj]; ring)

private noncomputable def gamma (t : ℝ) : E2 :=
  vec2
    (Real.sqrt ((Real.sqrt ((uTraj t) ^ 2 + 1) + uTraj t) / 2))
    (Real.sqrt ((Real.sqrt ((uTraj t) ^ 2 + 1) - uTraj t) / 2))

private lemma sqrt_sq_add_one_gt_abs (u : ℝ) : |u| < Real.sqrt (u ^ 2 + 1) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)

private lemma gamma_pos_coords (t : ℝ) : 0 < gamma t 0 ∧ 0 < gamma t 1 := by
  have hgt := sqrt_sq_add_one_gt_abs (uTraj t)
  have h1 : 0 < (Real.sqrt ((uTraj t) ^ 2 + 1) + uTraj t) / 2 := by
    linarith [neg_abs_le (uTraj t)]
  have h2 : 0 < (Real.sqrt ((uTraj t) ^ 2 + 1) - uTraj t) / 2 := by
    linarith [le_abs_self (uTraj t)]
  simp only [gamma, vec2_zero, vec2_one]
  exact ⟨Real.sqrt_pos.mpr h1, Real.sqrt_pos.mpr h2⟩

private lemma uFun_gamma (t : ℝ) : uFun (gamma t) = uTraj t := by
  have hgt := sqrt_sq_add_one_gt_abs (uTraj t)
  have h1 : 0 ≤ (Real.sqrt ((uTraj t) ^ 2 + 1) + uTraj t) / 2 := by
    linarith [neg_abs_le (uTraj t)]
  have h2 : 0 ≤ (Real.sqrt ((uTraj t) ^ 2 + 1) - uTraj t) / 2 := by
    linarith [le_abs_self (uTraj t)]
  simp only [uFun, gamma, vec2_zero, vec2_one, Real.sq_sqrt h1, Real.sq_sqrt h2]
  ring

private lemma vFun_gamma (t : ℝ) : vFun (gamma t) = 1 := by
  have hgt := sqrt_sq_add_one_gt_abs (uTraj t)
  have h1 : 0 ≤ (Real.sqrt ((uTraj t) ^ 2 + 1) + uTraj t) / 2 := by
    linarith [neg_abs_le (uTraj t)]
  have h2 : 0 ≤ (Real.sqrt ((uTraj t) ^ 2 + 1) - uTraj t) / 2 := by
    linarith [le_abs_self (uTraj t)]
  simp only [vFun, gamma, vec2_zero, vec2_one]
  rw [mul_assoc, ← Real.sqrt_mul h1]
  have hprod :
      ((Real.sqrt ((uTraj t) ^ 2 + 1) + uTraj t) / 2) *
      ((Real.sqrt ((uTraj t) ^ 2 + 1) - uTraj t) / 2) = 1 / 4 := by
    have hsq : (Real.sqrt ((uTraj t) ^ 2 + 1)) ^ 2 = (uTraj t) ^ 2 + 1 :=
      Real.sq_sqrt (by positivity)
    nlinarith
  rw [hprod]
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

private lemma hasDerivAt_gamma (t : ℝ) : HasDerivAt gamma (gradient GFun (gamma t)) t := by
  set u := uTraj t
  set r := Real.sqrt (u ^ 2 + 1)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_sq : r ^ 2 = u ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hgt : |u| < r := sqrt_sq_add_one_gt_abs u
  have hpos1 : 0 < (r + u) / 2 := by linarith [neg_abs_le u]
  have hpos2 : 0 < (r - u) / 2 := by linarith [le_abs_self u]
  have hu : HasDerivAt uTraj (4 / r) t := hasDerivAt_uTraj t
  have hsq_u : HasDerivAt (fun s => (uTraj s) ^ 2 + 1) (2 * u * (4 / r)) t := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hu.pow 2).add_const 1
  have hr_d : HasDerivAt (fun s => Real.sqrt ((uTraj s) ^ 2 + 1))
      (2 * u * (4 / r) / (2 * r)) t :=
    hsq_u.sqrt (by positivity)
  have hplus : HasDerivAt (fun s => (Real.sqrt ((uTraj s) ^ 2 + 1) + uTraj s) / 2)
      ((2 * u * (4 / r) / (2 * r) + 4 / r) / 2) t :=
    (hr_d.fun_add hu).div_const 2
  have hminus : HasDerivAt (fun s => (Real.sqrt ((uTraj s) ^ 2 + 1) - uTraj s) / 2)
      ((2 * u * (4 / r) / (2 * r) - 4 / r) / 2) t :=
    (hr_d.fun_sub hu).div_const 2
  have hg0 : HasDerivAt (fun s => Real.sqrt ((Real.sqrt ((uTraj s) ^ 2 + 1) + uTraj s) / 2))
      (((2 * u * (4 / r) / (2 * r) + 4 / r) / 2) / (2 * Real.sqrt ((r + u) / 2))) t :=
    hplus.sqrt hpos1.ne'
  have hg1 : HasDerivAt (fun s => Real.sqrt ((Real.sqrt ((uTraj s) ^ 2 + 1) - uTraj s) / 2))
      (((2 * u * (4 / r) / (2 * r) - 4 / r) / 2) / (2 * Real.sqrt ((r - u) / 2))) t :=
    hminus.sqrt hpos2.ne'
  have hvec : HasDerivAt gamma
      (vec2
        (((2 * u * (4 / r) / (2 * r) + 4 / r) / 2) / (2 * Real.sqrt ((r + u) / 2)))
        (((2 * u * (4 / r) / (2 * r) - 4 / r) / 2) / (2 * Real.sqrt ((r - u) / 2)))) t :=
    hasDerivAt_vec2 hg0 hg1
  have hgp := gamma_pos_coords t
  rw [gradient_GFun_pos hgp.1 hgp.2]
  have hA : AFun (gamma t) = 1 / (1 + u ^ 2) := by
    simp [AFun, uFun_gamma, vFun_gamma, bFun_zero, u]
  have hB : BFun (gamma t) = 0 := by
    simp [BFun, vFun_gamma, bDeriv_zero]
  rw [hA, hB]
  refine hvec.congr_deriv ?_
  apply congrArg₂ vec2
  · simp only [gamma, vec2_zero, vec2_one, mul_zero, zero_mul, add_zero]
    change ((2 * u * (4 / r) / (2 * r) + 4 / r) / 2) / (2 * Real.sqrt ((r + u) / 2)) =
      2 * (1 / (1 + u ^ 2)) * Real.sqrt ((r + u) / 2)
    have hp0_ne : Real.sqrt ((r + u) / 2) ≠ 0 := (Real.sqrt_pos.mpr hpos1).ne'
    have hp0_sq : (Real.sqrt ((r + u) / 2)) ^ 2 = (r + u) / 2 := Real.sq_sqrt (le_of_lt hpos1)
    have hden : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp [hr_ne, hp0_ne, hden]
    nlinarith [hr_sq, hp0_sq]
  · simp only [gamma, vec2_zero, vec2_one, mul_zero, zero_mul, add_zero]
    change ((2 * u * (4 / r) / (2 * r) - 4 / r) / 2) / (2 * Real.sqrt ((r - u) / 2)) =
      -2 * (1 / (1 + u ^ 2)) * Real.sqrt ((r - u) / 2)
    have hp1_ne : Real.sqrt ((r - u) / 2) ≠ 0 := (Real.sqrt_pos.mpr hpos2).ne'
    have hp1_sq : (Real.sqrt ((r - u) / 2)) ^ 2 = (r - u) / 2 := Real.sq_sqrt (le_of_lt hpos2)
    have hden : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp [hr_ne, hp1_ne, hden]
    nlinarith [hr_sq, hp1_sq]

private lemma gamma_unbounded : ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ M < ‖gamma t‖ := by
  intro M
  let U : ℝ := max 0 (M ^ 2 + 1)
  have hU0 : 0 ≤ U := le_max_left _ _
  have hUM : M ^ 2 + 1 ≤ U := le_max_right _ _
  let t : ℝ := HFun U / 4
  have ht0 : 0 ≤ t := by
    have : 0 ≤ HFun U := le_trans hU0 (HFun_ge_of_nonneg hU0)
    dsimp [t]
    linarith
  refine ⟨t, ht0, ?_⟩
  have hut : uTraj t = U := by
    dsimp [uTraj, t]
    have h4 : 4 * (HFun U / 4) = HFun U := by ring
    rw [h4, HHomeo_symm_HFun]
  have hnorm_sq : ‖gamma t‖ ^ 2 = Real.sqrt (U ^ 2 + 1) := by
    rw [norm_sq_E2]
    have hgt := sqrt_sq_add_one_gt_abs U
    have h1 : 0 ≤ (Real.sqrt (U ^ 2 + 1) + U) / 2 := by linarith [neg_abs_le U]
    have h2 : 0 ≤ (Real.sqrt (U ^ 2 + 1) - U) / 2 := by linarith [le_abs_self U]
    simp only [gamma, hut, vec2_zero, vec2_one, Real.sq_sqrt h1, Real.sq_sqrt h2]
    ring
  have hU_le : U ≤ ‖gamma t‖ ^ 2 := by
    rw [hnorm_sq]
    calc
      U = Real.sqrt (U ^ 2) := (Real.sqrt_sq hU0).symm
      _ ≤ Real.sqrt (U ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
  by_cases hM : M < 0
  · exact lt_of_lt_of_le hM (norm_nonneg _)
  · push Not at hM
    have hlt : M ^ 2 < ‖gamma t‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (gamma t)]

/-! ### Part 4: Boundedness of forward Euler iterates -/

private lemma eulerStep_eq_self_of_not_mem {h : ℝ} {p : E2} (hp : p ∉ ridgeSet) :
    eulerStep GFun h p = p := by
  simp [eulerStep, gradient_GFun_eq_zero_of_not_mem hp]

private lemma iterate_eulerStep_eq_of_not_mem {h : ℝ} {x₀ : E2} {k : ℕ}
    (hk : (eulerStep GFun h)^[k] x₀ ∉ ridgeSet) :
    ∀ m : ℕ, (eulerStep GFun h)^[k + m] x₀ = (eulerStep GFun h)^[k] x₀ := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
    exact eulerStep_eq_self_of_not_mem hk

private lemma bounded_of_exists_not_mem_ridge {h : ℝ} {x₀ : E2}
    (hex : ∃ k : ℕ, (eulerStep GFun h)^[k] x₀ ∉ ridgeSet) :
    ∃ M : ℝ, ∀ n : ℕ, ‖(eulerStep GFun h)^[n] x₀‖ ≤ M := by
  obtain ⟨k, hk⟩ := hex
  refine ⟨∑ i ∈ Finset.range (k + 1), ‖(eulerStep GFun h)^[i] x₀‖, ?_⟩
  intro n
  by_cases hn : n ≤ k
  · exact Finset.single_le_sum (f := fun i => ‖(eulerStep GFun h)^[i] x₀‖)
      (fun i _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · have hkn : k + (n - k) = n := Nat.add_sub_of_le (le_of_not_ge hn)
    rw [← hkn, iterate_eulerStep_eq_of_not_mem hk (n - k)]
    exact Finset.single_le_sum (f := fun i => ‖(eulerStep GFun h)^[i] x₀‖)
      (fun i _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))

private lemma vFun_eulerStep_sub {h : ℝ} {p : E2} (hp : p ∈ ridgeSet) :
    vFun (eulerStep GFun h p) - vFun p =
      4 * h * BFun p * ((p 0) ^ 2 + (p 1) ^ 2) +
      8 * h ^ 2 * (((BFun p) ^ 2 - (AFun p) ^ 2) * (p 0 * p 1) +
        AFun p * BFun p * ((p 0) ^ 2 - (p 1) ^ 2)) := by
  have hgrad := gradient_GFun_pos hp.1 hp.2.1
  have h0 : (eulerStep GFun h p) 0 = p 0 + h * (2 * AFun p * p 0 + 2 * BFun p * p 1) := by
    simp [eulerStep, hgrad]
  have h1 : (eulerStep GFun h p) 1 = p 1 + h * (-2 * AFun p * p 1 + 2 * BFun p * p 0) := by
    simp [eulerStep, hgrad]
  dsimp [vFun]
  rw [h0, h1]
  ring

private lemma uFun_eulerStep_sub {h : ℝ} {p : E2} (hp : p ∈ ridgeSet) :
    uFun (eulerStep GFun h p) - uFun p =
      4 * h * AFun p * ((p 0) ^ 2 + (p 1) ^ 2) +
      4 * h ^ 2 * (((AFun p) ^ 2 - (BFun p) ^ 2) * ((p 0) ^ 2 - (p 1) ^ 2) +
        4 * AFun p * BFun p * (p 0 * p 1)) := by
  have hgrad := gradient_GFun_pos hp.1 hp.2.1
  have h0 : (eulerStep GFun h p) 0 = p 0 + h * (2 * AFun p * p 0 + 2 * BFun p * p 1) := by
    simp [eulerStep, hgrad]
  have h1 : (eulerStep GFun h p) 1 = p 1 + h * (-2 * AFun p * p 1 + 2 * BFun p * p 0) := by
    simp [eulerStep, hgrad]
  dsimp [uFun]
  rw [h0, h1]
  ring

private lemma ridgeSet_bounds {p : E2} (hp : p ∈ ridgeSet) :
    let r := (p 0) ^ 2 + (p 1) ^ 2
    let w := vFun p - 1
    |w| < 1 / 2 ∧
    0 ≤ AFun p ∧ AFun p ≤ 1 ∧
    AFun p * r ≤ 2 * bFun w ∧
    |BFun p| ≤ 32 ∧
    (1 / 4 : ℝ) * |bDeriv w| ≤ |BFun p| * r ∧
    0 < p 0 * p 1 ∧ 2 * (p 0 * p 1) ≤ r ∧
    |(p 0) ^ 2 - (p 1) ^ 2| ≤ r := by
  rcases hp with ⟨hp0, hp1, hv1, hv2⟩
  dsimp only
  set r := (p 0) ^ 2 + (p 1) ^ 2
  set w := vFun p - 1
  have hw : |w| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_sq : r ^ 2 = (uFun p) ^ 2 + (vFun p) ^ 2 := by
    dsimp [r, uFun, vFun]; ring
  have hA0 : 0 ≤ AFun p := div_nonneg (bFun_nonneg w) (by positivity)
  have hA1 : AFun p ≤ 1 := by
    dsimp [AFun]
    rw [div_le_one (by positivity)]
    linarith [bFun_le_one w, sq_nonneg (uFun p)]
  have hAr : AFun p * r ≤ 2 * bFun w := by
    have hr_le : r ≤ 2 * (1 + (uFun p) ^ 2) := by
      have hsq : r ^ 2 ≤ (2 * (1 + (uFun p) ^ 2)) ^ 2 := by
        rw [hr_sq]
        nlinarith [sq_nonneg (uFun p)]
      nlinarith
    have hdiv : r / (1 + (uFun p) ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hEq : AFun p * r = bFun w * (r / (1 + (uFun p) ^ 2)) := by
      dsimp [AFun]; ring
    rw [hEq]
    linarith [mul_le_mul_of_nonneg_left hdiv (bFun_nonneg w)]
  have hB32 : |BFun p| ≤ 32 := by
    dsimp [BFun]
    rw [abs_mul, abs_neg, abs_of_pos (fFun_pos (uFun p))]
    have hf4 := fFun_lt_four (uFun p)
    have hbd8 := abs_bDeriv_le_eight w
    nlinarith [abs_nonneg (bDeriv w)]
  have hBr : (1 / 4 : ℝ) * |bDeriv w| ≤ |BFun p| * r := by
    have hr_ge : Real.sqrt ((uFun p) ^ 2 + 1 / 4) ≤ r := by
      have hsq : (uFun p) ^ 2 + 1 / 4 ≤ r ^ 2 := by
        rw [hr_sq]; nlinarith
      calc
        Real.sqrt ((uFun p) ^ 2 + 1 / 4) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hsq
        _ = r := Real.sqrt_sq hr_nonneg
    have h1 := fFun_mul_sqrt_ge (uFun p)
    have h2 : (1 / 4 : ℝ) ≤ fFun (uFun p) * r :=
      le_trans h1 (mul_le_mul_of_nonneg_left hr_ge (le_of_lt (fFun_pos (uFun p))))
    have hEq : |BFun p| * r = (fFun (uFun p) * r) * |bDeriv w| := by
      dsimp [BFun]
      rw [abs_mul, abs_neg, abs_of_pos (fFun_pos (uFun p))]
      ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have hxy_pos : 0 < p 0 * p 1 := mul_pos hp0 hp1
  have hxy_le : 2 * (p 0 * p 1) ≤ r := by
    dsimp [r]; nlinarith [sq_nonneg (p 0 - p 1)]
  have habs_u : |(p 0) ^ 2 - (p 1) ^ 2| ≤ r := by
    rw [abs_le]
    dsimp [r]
    constructor <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  exact ⟨hw, hA0, hA1, hAr, hB32, hBr, hxy_pos, hxy_le, habs_u⟩

private lemma bFun_le_Br_div {p : E2} (hp : p ∈ ridgeSet) {wstar : ℝ}
    (hwstar : 0 < wstar) (hw : wstar ≤ |vFun p - 1|) :
    4 * wstar * bFun (vFun p - 1) ≤ |BFun p| * ((p 0) ^ 2 + (p 1) ^ 2) := by
  have hb := ridgeSet_bounds hp
  set w := vFun p - 1
  have hlt : |w| < 1 / 2 := hb.1
  have hle : |w| ≤ 1 / 2 := le_of_lt hlt
  have h1m_pos : 0 < 1 - 4 * w ^ 2 := by
    have : w ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ hlt (abs_nonneg w) (by norm_num)
    linarith
  have h1m_le : 1 - 4 * w ^ 2 ≤ 1 := by nlinarith [sq_nonneg w]
  have hb_eq : bFun w = (1 - 4 * w ^ 2) ^ 2 := by
    simp only [bFun, hle, ↓reduceIte]
  have hbd_abs : |bDeriv w| = 16 * |w| * (1 - 4 * w ^ 2) := by
    simp only [bDeriv, hle, ↓reduceIte]
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16),
      abs_of_pos h1m_pos]
  have hbw_le : bFun w ≤ 1 - 4 * w ^ 2 := by
    rw [hb_eq]; nlinarith
  have h1 : 16 * wstar * bFun w ≤ |bDeriv w| := by
    rw [hbd_abs]
    have : 16 * wstar * (1 - 4 * w ^ 2) ≤ 16 * |w| * (1 - 4 * w ^ 2) := by nlinarith
    nlinarith
  linarith [hb.2.2.2.2.2.1]

private lemma uFun_step_abs_le {p : E2} (hp : p ∈ ridgeSet) {wstar h : ℝ}
    (hwstar : 0 < wstar) (hw : wstar ≤ |vFun p - 1|)
    (hh0 : 0 < h) (hh : h ≤ 1 / 200) :
    |uFun (eulerStep GFun h p) - uFun p| ≤
      (4 / wstar + 2) * (h * |BFun p| * ((p 0) ^ 2 + (p 1) ^ 2)) := by
  have hb := ridgeSet_bounds hp
  set r := (p 0) ^ 2 + (p 1) ^ 2
  set w := vFun p - 1
  set A := AFun p
  set B := BFun p
  have hA0 : 0 ≤ A := hb.2.1
  have hA1 : A ≤ 1 := hb.2.2.1
  have hAr : A * r ≤ 2 * bFun w := hb.2.2.2.1
  have hB32 : |B| ≤ 32 := hb.2.2.2.2.1
  have hxy0 : 0 < p 0 * p 1 := hb.2.2.2.2.2.2.1
  have hxy_le : 2 * (p 0 * p 1) ≤ r := hb.2.2.2.2.2.2.2.1
  have habs_u : |(p 0) ^ 2 - (p 1) ^ 2| ≤ r := hb.2.2.2.2.2.2.2.2
  have hbw : 4 * wstar * bFun w ≤ |B| * r := bFun_le_Br_div hp hwstar hw
  have hbw_div : bFun w ≤ |B| * r / (4 * wstar) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hr0 : 0 ≤ r := by positivity
  have hstep := uFun_eulerStep_sub (h := h) hp
  rw [hstep]
  have htri :
      |4 * h * A * r + 4 * h ^ 2 * ((A ^ 2 - B ^ 2) * ((p 0) ^ 2 - (p 1) ^ 2) +
        4 * A * B * (p 0 * p 1))| ≤
      4 * h * (A * r) + 4 * h ^ 2 * (A ^ 2 * r) + 4 * h ^ 2 * (B ^ 2 * r) +
        8 * h ^ 2 * (A * |B| * r) := by
    have h1 : |4 * h * A * r| = 4 * h * (A * r) := by
      rw [abs_of_nonneg (by positivity)]; ring
    have h2 : |4 * h ^ 2 * ((A ^ 2 - B ^ 2) * ((p 0) ^ 2 - (p 1) ^ 2) +
        4 * A * B * (p 0 * p 1))| ≤
        4 * h ^ 2 * (A ^ 2 * r) + 4 * h ^ 2 * (B ^ 2 * r) + 8 * h ^ 2 * (A * |B| * r) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h2a : |(A ^ 2 - B ^ 2) * ((p 0) ^ 2 - (p 1) ^ 2)| ≤ (A ^ 2 + B ^ 2) * r := by
        rw [abs_mul]
        have hsub : |A ^ 2 - B ^ 2| ≤ A ^ 2 + B ^ 2 := by
          calc
            |A ^ 2 - B ^ 2| ≤ |A ^ 2| + |B ^ 2| := abs_sub _ _
            _ = A ^ 2 + B ^ 2 := by rw [abs_of_nonneg (sq_nonneg A), abs_of_nonneg (sq_nonneg B)]
        exact mul_le_mul hsub habs_u (abs_nonneg _) (by positivity)
      have h2b : |4 * A * B * (p 0 * p 1)| ≤ 2 * (A * |B| * r) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
          abs_of_nonneg hA0, abs_of_pos hxy0]
        calc
          4 * A * |B| * (p 0 * p 1) = (2 * A * |B|) * (2 * (p 0 * p 1)) := by ring
          _ ≤ (2 * A * |B|) * r := mul_le_mul_of_nonneg_left hxy_le (by positivity)
          _ = 2 * (A * |B| * r) := by ring
      have h2c := le_trans (abs_add_le _ _) (add_le_add h2a h2b)
      calc
        4 * h ^ 2 * |(A ^ 2 - B ^ 2) * ((p 0) ^ 2 - (p 1) ^ 2) + 4 * A * B * (p 0 * p 1)|
            ≤ 4 * h ^ 2 * ((A ^ 2 + B ^ 2) * r + 2 * (A * |B| * r)) :=
          mul_le_mul_of_nonneg_left h2c (by positivity)
        _ = 4 * h ^ 2 * (A ^ 2 * r) + 4 * h ^ 2 * (B ^ 2 * r) + 8 * h ^ 2 * (A * |B| * r) := by
          ring
    calc
      |4 * h * A * r + 4 * h ^ 2 * ((A ^ 2 - B ^ 2) * ((p 0) ^ 2 - (p 1) ^ 2) +
          4 * A * B * (p 0 * p 1))|
          ≤ |4 * h * A * r| + |4 * h ^ 2 * ((A ^ 2 - B ^ 2) * ((p 0) ^ 2 - (p 1) ^ 2) +
              4 * A * B * (p 0 * p 1))| := abs_add_le _ _
      _ ≤ 4 * h * (A * r) + (4 * h ^ 2 * (A ^ 2 * r) + 4 * h ^ 2 * (B ^ 2 * r) +
              8 * h ^ 2 * (A * |B| * r)) := by linarith
      _ = _ := by ring
  have ht1 : 4 * h * (A * r) ≤ (2 / wstar) * (h * |B| * r) := by
    have hmul : 4 * h * (A * r) ≤ 8 * h * bFun w := by nlinarith
    have hmul2 : 8 * h * bFun w ≤ 8 * h * (|B| * r / (4 * wstar)) :=
      mul_le_mul_of_nonneg_left hbw_div (by positivity)
    have heq : 8 * h * (|B| * r / (4 * wstar)) = (2 / wstar) * (h * |B| * r) := by
      field_simp [hwstar.ne']; ring
    linarith
  have ht2 : 4 * h ^ 2 * (A ^ 2 * r) ≤ (2 / wstar) * (h * |B| * r) := by
    have hA2 : A ^ 2 ≤ A := by nlinarith
    have hA2r : A ^ 2 * r ≤ A * r := mul_le_mul_of_nonneg_right hA2 hr0
    have hhh : h ^ 2 ≤ h := by nlinarith
    have h1 : 4 * h ^ 2 * (A ^ 2 * r) ≤ 4 * h * (A * r) := by
      calc
        4 * h ^ 2 * (A ^ 2 * r) ≤ 4 * h ^ 2 * (A * r) :=
          mul_le_mul_of_nonneg_left hA2r (by positivity)
        _ ≤ 4 * h * (A * r) := by
          have : 0 ≤ A * r := mul_nonneg hA0 hr0
          nlinarith
    linarith
  have ht3 : 4 * h ^ 2 * (B ^ 2 * r) ≤ h * |B| * r := by
    have h4hB : 4 * h * |B| ≤ 1 := by nlinarith
    calc
      4 * h ^ 2 * (B ^ 2 * r) = (4 * h * |B|) * (h * |B| * r) := by
        rw [← sq_abs B]; ring
      _ ≤ 1 * (h * |B| * r) := mul_le_mul_of_nonneg_right h4hB (by positivity)
      _ = h * |B| * r := one_mul _
  have ht4 : 8 * h ^ 2 * (A * |B| * r) ≤ h * |B| * r := by
    have h8hA : 8 * h * A ≤ 1 := by nlinarith
    calc
      8 * h ^ 2 * (A * |B| * r) = (8 * h * A) * (h * |B| * r) := by ring
      _ ≤ 1 * (h * |B| * r) := mul_le_mul_of_nonneg_right h8hA (by positivity)
      _ = h * |B| * r := one_mul _
  have hsum : (2 / wstar) * (h * |B| * r) + (2 / wstar) * (h * |B| * r) +
      h * |B| * r + h * |B| * r = (4 / wstar + 2) * (h * |B| * r) := by ring
  change |4 * h * A * r + 4 * h ^ 2 * ((A ^ 2 - B ^ 2) * ((p 0) ^ 2 - (p 1) ^ 2) +
    4 * A * B * (p 0 * p 1))| ≤ (4 / wstar + 2) * (h * |B| * r)
  linarith

private lemma step_neg_w {p : E2} (hp : p ∈ ridgeSet) {wstar h : ℝ}
    (hwstar : 0 < wstar) (hw : vFun p - 1 ≤ -wstar)
    (hh0 : 0 < h) (hh : h ≤ 1 / 200) :
    vFun (eulerStep GFun h p) < vFun p ∧
    |uFun (eulerStep GFun h p) - uFun p| ≤
      (4 / wstar + 2) * (vFun p - vFun (eulerStep GFun h p)) := by
  have hb := ridgeSet_bounds hp
  set r := (p 0) ^ 2 + (p 1) ^ 2
  set w := vFun p - 1
  set A := AFun p
  set B := BFun p
  have hw_abs : wstar ≤ |w| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hlt : |w| < 1 / 2 := hb.1
  have hle : |w| ≤ 1 / 2 := le_of_lt hlt
  have h1m_pos : 0 < 1 - 4 * w ^ 2 := by
    have : w ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ hlt (abs_nonneg w) (by norm_num)
    linarith
  have hB_neg : B < 0 := by
    have hbd_pos : 0 < bDeriv w := by
      simp only [bDeriv, hle, ↓reduceIte]
      nlinarith
    dsimp [B, BFun]
    nlinarith [fFun_pos (uFun p)]
  have hB_abs : |B| = -B := abs_of_neg hB_neg
  have hr_pos : 0 < r := by dsimp [r]; nlinarith [hp.1, hp.2.1]
  have hA0 : 0 ≤ A := hb.2.1
  have hA1 : A ≤ 1 := hb.2.2.1
  have hB32 : |B| ≤ 32 := hb.2.2.2.2.1
  have hxy0 : 0 < p 0 * p 1 := hb.2.2.2.2.2.2.1
  have hxy_le : 2 * (p 0 * p 1) ≤ r := hb.2.2.2.2.2.2.2.1
  have habs_u : |(p 0) ^ 2 - (p 1) ^ 2| ≤ r := hb.2.2.2.2.2.2.2.2
  have hv_step : vFun (eulerStep GFun h p) - vFun p =
      4 * h * B * r +
      8 * h ^ 2 * ((B ^ 2 - A ^ 2) * (p 0 * p 1) + A * B * ((p 0) ^ 2 - (p 1) ^ 2)) :=
    vFun_eulerStep_sub (h := h) hp
  have hv_dec : h * |B| * r ≤ vFun p - vFun (eulerStep GFun h p) := by
    have h1 : 8 * h ^ 2 * B ^ 2 * (p 0 * p 1) ≤ h * |B| * r := by
      have h4hB : 4 * h * |B| ≤ 1 := by nlinarith
      calc
        8 * h ^ 2 * B ^ 2 * (p 0 * p 1) = (4 * h ^ 2 * B ^ 2) * (2 * (p 0 * p 1)) := by ring
        _ ≤ (4 * h ^ 2 * B ^ 2) * r := mul_le_mul_of_nonneg_left hxy_le (by positivity)
        _ = (4 * h * |B|) * (h * |B| * r) := by rw [← sq_abs B]; ring
        _ ≤ 1 * (h * |B| * r) := mul_le_mul_of_nonneg_right h4hB (by positivity)
        _ = h * |B| * r := one_mul _
    have h2 : 8 * h ^ 2 * (A * B * ((p 0) ^ 2 - (p 1) ^ 2)) ≤ h * |B| * r := by
      have h2a : |A * B * ((p 0) ^ 2 - (p 1) ^ 2)| ≤ |B| * r := by
        rw [abs_mul, abs_mul, abs_of_nonneg hA0]
        calc
          A * |B| * |(p 0) ^ 2 - (p 1) ^ 2| ≤ 1 * |B| * r := by
            have : A * |B| ≤ 1 * |B| := by nlinarith [abs_nonneg B]
            exact mul_le_mul this habs_u (abs_nonneg _) (by positivity)
          _ = |B| * r := by ring
      have h2b : A * B * ((p 0) ^ 2 - (p 1) ^ 2) ≤ |B| * r := le_trans (le_abs_self _) h2a
      calc
        8 * h ^ 2 * (A * B * ((p 0) ^ 2 - (p 1) ^ 2))
            ≤ 8 * h ^ 2 * (|B| * r) := mul_le_mul_of_nonneg_left h2b (by positivity)
        _ = (8 * h) * (h * |B| * r) := by ring
        _ ≤ 1 * (h * |B| * r) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = h * |B| * r := one_mul _
    have h3 : 0 ≤ 8 * h ^ 2 * A ^ 2 * (p 0 * p 1) := by positivity
    have h4 : vFun p - vFun (eulerStep GFun h p) =
        4 * (h * |B| * r) + 8 * h ^ 2 * A ^ 2 * (p 0 * p 1) -
        8 * h ^ 2 * B ^ 2 * (p 0 * p 1) -
        8 * h ^ 2 * (A * B * ((p 0) ^ 2 - (p 1) ^ 2)) := by
      rw [hB_abs]; linarith [hv_step]
    have hnonneg : 0 ≤ h * |B| * r := by positivity
    linarith
  have hpos_term : 0 < h * |B| * r := by
    have : 0 < |B| := abs_pos.mpr hB_neg.ne
    positivity
  refine ⟨by linarith, ?_⟩
  have hu := uFun_step_abs_le hp hwstar hw_abs hh0 hh
  have hC : 0 ≤ 4 / wstar + 2 := by positivity
  exact le_trans hu (mul_le_mul_of_nonneg_left hv_dec hC)

private lemma step_pos_w {p : E2} (hp : p ∈ ridgeSet) {wstar h : ℝ}
    (hwstar : 0 < wstar) (hw : wstar ≤ vFun p - 1)
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 200) (hh2 : h ≤ wstar / 2) :
    vFun p < vFun (eulerStep GFun h p) ∧
    |uFun (eulerStep GFun h p) - uFun p| ≤
      (4 / wstar + 2) * (vFun (eulerStep GFun h p) - vFun p) := by
  have hb := ridgeSet_bounds hp
  set r := (p 0) ^ 2 + (p 1) ^ 2
  set w := vFun p - 1
  set A := AFun p
  set B := BFun p
  have hw_abs : wstar ≤ |w| := by
    rw [abs_of_pos (by linarith)]; linarith
  have hlt : |w| < 1 / 2 := hb.1
  have hle : |w| ≤ 1 / 2 := le_of_lt hlt
  have h1m_pos : 0 < 1 - 4 * w ^ 2 := by
    have : w ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ hlt (abs_nonneg w) (by norm_num)
    linarith
  have hB_pos : 0 < B := by
    have hbd_neg : bDeriv w < 0 := by
      simp only [bDeriv, hle, ↓reduceIte]
      nlinarith
    dsimp [B, BFun]
    nlinarith [fFun_pos (uFun p)]
  have hB_abs : |B| = B := abs_of_pos hB_pos
  have hr_pos : 0 < r := by dsimp [r]; nlinarith [hp.1, hp.2.1]
  have hA0 : 0 ≤ A := hb.2.1
  have hA1 : A ≤ 1 := hb.2.2.1
  have hxy0 : 0 < p 0 * p 1 := hb.2.2.2.2.2.2.1
  have habs_u : |(p 0) ^ 2 - (p 1) ^ 2| ≤ r := hb.2.2.2.2.2.2.2.2
  have hv_step : vFun (eulerStep GFun h p) - vFun p =
      4 * h * B * r +
      8 * h ^ 2 * ((B ^ 2 - A ^ 2) * (p 0 * p 1) + A * B * ((p 0) ^ 2 - (p 1) ^ 2)) :=
    vFun_eulerStep_sub (h := h) hp
  have hv_inc : h * B * r ≤ vFun (eulerStep GFun h p) - vFun p := by
    have h1 : 8 * h ^ 2 * A ^ 2 * (p 0 * p 1) ≤ h * B * r := by
      have hbw : 4 * wstar * bFun w ≤ B * r := by
        have hraw : 4 * wstar * bFun w ≤ |B| * r := bFun_le_Br_div hp hwstar hw_abs
        rwa [hB_abs] at hraw
      have hA_le_b : A ≤ bFun w := by
        dsimp [A, AFun]
        exact div_le_self (bFun_nonneg w) (by nlinarith [sq_nonneg (uFun p)])
      have hA2_le_b : A ^ 2 ≤ bFun w := by
        have := bFun_le_one w
        nlinarith [bFun_nonneg w]
      have h2xy : 2 * (p 0 * p 1) < 3 / 2 := by
        have := hp.2.2.2
        dsimp [vFun] at this
        linarith
      calc
        8 * h ^ 2 * A ^ 2 * (p 0 * p 1) = (4 * h ^ 2 * A ^ 2) * (2 * (p 0 * p 1)) := by ring
        _ ≤ (4 * h ^ 2 * A ^ 2) * (3 / 2) := mul_le_mul_of_nonneg_left (le_of_lt h2xy) (by positivity)
        _ = 6 * h ^ 2 * A ^ 2 := by ring
        _ ≤ 6 * h ^ 2 * bFun w := mul_le_mul_of_nonneg_left hA2_le_b (by positivity)
        _ = (6 * h) * (h * bFun w) := by ring
        _ ≤ (4 * wstar) * (h * bFun w) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (le_of_lt hh0) (bFun_nonneg w))
        _ = h * (4 * wstar * bFun w) := by ring
        _ ≤ h * (B * r) := mul_le_mul_of_nonneg_left hbw (le_of_lt hh0)
        _ = h * B * r := by ring
    have h2 : -(8 * h ^ 2 * (A * B * ((p 0) ^ 2 - (p 1) ^ 2))) ≤ h * B * r := by
      have h2a : |A * B * ((p 0) ^ 2 - (p 1) ^ 2)| ≤ B * r := by
        rw [abs_mul, abs_mul, abs_of_nonneg hA0, hB_abs]
        calc
          A * B * |(p 0) ^ 2 - (p 1) ^ 2| ≤ 1 * B * r := by
            have : A * B ≤ 1 * B := by nlinarith
            exact mul_le_mul this habs_u (abs_nonneg _) (by positivity)
          _ = B * r := by ring
      have h2b : -(A * B * ((p 0) ^ 2 - (p 1) ^ 2)) ≤ B * r := by
        linarith [neg_abs_le (A * B * ((p 0) ^ 2 - (p 1) ^ 2))]
      calc
        -(8 * h ^ 2 * (A * B * ((p 0) ^ 2 - (p 1) ^ 2)))
            = 8 * h ^ 2 * (-(A * B * ((p 0) ^ 2 - (p 1) ^ 2))) := by ring
        _ ≤ 8 * h ^ 2 * (B * r) := mul_le_mul_of_nonneg_left h2b (by positivity)
        _ = (8 * h) * (h * B * r) := by ring
        _ ≤ 1 * (h * B * r) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = h * B * r := one_mul _
    have h3 : 0 ≤ 8 * h ^ 2 * B ^ 2 * (p 0 * p 1) := by positivity
    have h4 : vFun (eulerStep GFun h p) - vFun p =
        4 * (h * B * r) + 8 * h ^ 2 * B ^ 2 * (p 0 * p 1) -
        8 * h ^ 2 * A ^ 2 * (p 0 * p 1) +
        8 * h ^ 2 * (A * B * ((p 0) ^ 2 - (p 1) ^ 2)) := by
      linarith [hv_step]
    have hnonneg : 0 ≤ h * B * r := by positivity
    linarith
  have hpos_term : 0 < h * B * r := by positivity
  refine ⟨by linarith, ?_⟩
  have hu := uFun_step_abs_le hp hwstar hw_abs hh0 hh1
  rw [hB_abs] at hu
  have hC : 0 ≤ 4 / wstar + 2 := by positivity
  exact le_trans hu (mul_le_mul_of_nonneg_left hv_inc hC)

private lemma norm_le_of_ridgeSet {p : E2} (hp : p ∈ ridgeSet) : ‖p‖ ≤ |uFun p| + 3 := by
  have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := norm_sq_E2 p
  have hr_sq : ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 = (uFun p) ^ 2 + (vFun p) ^ 2 := by
    dsimp [uFun, vFun]; ring
  have hv_le : vFun p ≤ 2 := by linarith [hp.2.2.2]
  have hv_pos : 0 ≤ vFun p := by linarith [hp.2.2.1]
  have hr_le : (p 0) ^ 2 + (p 1) ^ 2 ≤ |uFun p| + 2 := by
    have hle : ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 ≤ (|uFun p| + 2) ^ 2 := by
      rw [hr_sq]
      nlinarith [sq_abs (uFun p), abs_nonneg (uFun p)]
    nlinarith [abs_nonneg (uFun p), sq_nonneg (p 0), sq_nonneg (p 1)]
  have hnorm_sq_le : ‖p‖ ^ 2 ≤ |uFun p| + 2 := by linarith
  nlinarith [norm_nonneg p, abs_nonneg (uFun p)]

private lemma bounded_case_v_lt_one {x₀ : E2} (hv : vFun x₀ < 1)
    {h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1 / 200) :
    ∃ M : ℝ, ∀ n : ℕ, ‖(eulerStep GFun h)^[n] x₀‖ ≤ M := by
  by_cases hstay : ∀ k : ℕ, (eulerStep GFun h)^[k] x₀ ∈ ridgeSet
  · set wstar := 1 - vFun x₀
    have hwstar : 0 < wstar := by linarith
    set C := 4 / wstar + 2
    have hC : 0 ≤ C := by positivity
    have hind : ∀ n : ℕ,
        vFun ((eulerStep GFun h)^[n] x₀) ≤ vFun x₀ ∧
        |uFun ((eulerStep GFun h)^[n] x₀) - uFun x₀| ≤
          C * (vFun x₀ - vFun ((eulerStep GFun h)^[n] x₀)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        set p := (eulerStep GFun h)^[n] x₀
        have hp : p ∈ ridgeSet := hstay n
        have hw : vFun p - 1 ≤ -wstar := by dsimp [wstar]; linarith [ih.1]
        have hstep := step_neg_w hp hwstar hw hh0 hh
        refine ⟨by linarith [hstep.1, ih.1], ?_⟩
        have htri : |uFun (eulerStep GFun h p) - uFun x₀| ≤
            |uFun (eulerStep GFun h p) - uFun p| + |uFun p - uFun x₀| := by
          have : uFun (eulerStep GFun h p) - uFun x₀ =
              (uFun (eulerStep GFun h p) - uFun p) + (uFun p - uFun x₀) := by ring
          rw [this]
          exact abs_add_le _ _
        linarith [hstep.2, ih.2]
    refine ⟨|uFun x₀| + C + 3, ?_⟩
    intro n
    have hp := hstay n
    have hn := hind n
    have hdiff : vFun x₀ - vFun ((eulerStep GFun h)^[n] x₀) ≤ 1 := by
      linarith [hp.2.2.1]
    have hub : |uFun ((eulerStep GFun h)^[n] x₀)| ≤ |uFun x₀| + C := by
      have h1 : |uFun ((eulerStep GFun h)^[n] x₀)| - |uFun x₀| ≤
          |uFun ((eulerStep GFun h)^[n] x₀) - uFun x₀| := abs_sub_abs_le_abs_sub _ _
      have h2 : C * (vFun x₀ - vFun ((eulerStep GFun h)^[n] x₀)) ≤ C := by nlinarith
      linarith [hn.2]
    linarith [norm_le_of_ridgeSet hp]
  · push Not at hstay
    exact bounded_of_exists_not_mem_ridge hstay

private lemma bounded_case_v_gt_one {x₀ : E2} (hv : 1 < vFun x₀)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 200) (hh2 : h ≤ (vFun x₀ - 1) / 2) :
    ∃ M : ℝ, ∀ n : ℕ, ‖(eulerStep GFun h)^[n] x₀‖ ≤ M := by
  by_cases hstay : ∀ k : ℕ, (eulerStep GFun h)^[k] x₀ ∈ ridgeSet
  · set wstar := vFun x₀ - 1
    have hwstar : 0 < wstar := by linarith
    set C := 4 / wstar + 2
    have hC : 0 ≤ C := by positivity
    have hind : ∀ n : ℕ,
        vFun x₀ ≤ vFun ((eulerStep GFun h)^[n] x₀) ∧
        |uFun ((eulerStep GFun h)^[n] x₀) - uFun x₀| ≤
          C * (vFun ((eulerStep GFun h)^[n] x₀) - vFun x₀) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        set p := (eulerStep GFun h)^[n] x₀
        have hp : p ∈ ridgeSet := hstay n
        have hw : wstar ≤ vFun p - 1 := by dsimp [wstar]; linarith [ih.1]
        have hstep := step_pos_w hp hwstar hw hh0 hh1 hh2
        refine ⟨by linarith [hstep.1, ih.1], ?_⟩
        have htri : |uFun (eulerStep GFun h p) - uFun x₀| ≤
            |uFun (eulerStep GFun h p) - uFun p| + |uFun p - uFun x₀| := by
          have : uFun (eulerStep GFun h p) - uFun x₀ =
              (uFun (eulerStep GFun h p) - uFun p) + (uFun p - uFun x₀) := by ring
          rw [this]
          exact abs_add_le _ _
        linarith [hstep.2, ih.2]
    refine ⟨|uFun x₀| + C + 3, ?_⟩
    intro n
    have hp := hstay n
    have hn := hind n
    have hdiff : vFun ((eulerStep GFun h)^[n] x₀) - vFun x₀ ≤ 1 := by
      linarith [hp.2.2.2]
    have hub : |uFun ((eulerStep GFun h)^[n] x₀)| ≤ |uFun x₀| + C := by
      have h1 : |uFun ((eulerStep GFun h)^[n] x₀)| - |uFun x₀| ≤
          |uFun ((eulerStep GFun h)^[n] x₀) - uFun x₀| := abs_sub_abs_le_abs_sub _ _
      have h2 : C * (vFun ((eulerStep GFun h)^[n] x₀) - vFun x₀) ≤ C := by nlinarith
      linarith [hn.2]
    linarith [norm_le_of_ridgeSet hp]
  · push Not at hstay
    exact bounded_of_exists_not_mem_ridge hstay

private lemma euler_bounded (x₀ : E2) :
    ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
        ∃ M : ℝ, ∀ n : ℕ, ‖(eulerStep GFun h)^[n] x₀‖ ≤ M := by
  by_cases hx₀ : x₀ ∈ ridgeSet
  · rcases lt_trichotomy (vFun x₀) 1 with hlt | heq | hgt
    · refine ⟨1 / 200, by norm_num, ?_⟩
      intro h hh0 hh
      exact bounded_case_v_lt_one hlt hh0 hh
    · refine ⟨1 / 200, by norm_num, ?_⟩
      intro h hh0 hh
      set p₁ := eulerStep GFun h x₀
      by_cases hp₁ : p₁ ∈ ridgeSet
      · have hv₁ : vFun p₁ < 1 := by
          have hstep := vFun_eulerStep_sub (h := h) hx₀
          have hA_pos : 0 < AFun x₀ := by
            dsimp [AFun]
            rw [heq, sub_self, bFun_zero]
            positivity
          have hB_zero : BFun x₀ = 0 := by
            dsimp [BFun]
            rw [heq, sub_self, bDeriv_zero, mul_zero]
          have hxy : 0 < x₀ 0 * x₀ 1 := mul_pos hx₀.1 hx₀.2.1
          rw [hB_zero, heq] at hstep
          have hpos : 0 < 8 * h ^ 2 * ((AFun x₀) ^ 2 * (x₀ 0 * x₀ 1)) := by positivity
          have heq_step : vFun p₁ - 1 = -(8 * h ^ 2 * ((AFun x₀) ^ 2 * (x₀ 0 * x₀ 1))) := by
            dsimp [p₁]
            linarith [hstep]
          linarith
        obtain ⟨M₁, hM₁⟩ := bounded_case_v_lt_one hv₁ hh0 hh
        refine ⟨max ‖x₀‖ M₁, ?_⟩
        intro n
        cases n with
        | zero => exact le_max_left _ _
        | succ m =>
          rw [Function.iterate_succ_apply]
          exact le_trans (hM₁ m) (le_max_right _ _)
      · exact bounded_of_exists_not_mem_ridge ⟨1, by simpa [p₁] using hp₁⟩
    · refine ⟨min (1 / 200) ((vFun x₀ - 1) / 2), lt_min (by norm_num) (by linarith), ?_⟩
      intro h hh0 hh
      exact bounded_case_v_gt_one hgt hh0 (le_trans hh (min_le_left _ _))
        (le_trans hh (min_le_right _ _))
  · refine ⟨1, by norm_num, ?_⟩
    intro h _ _
    exact bounded_of_exists_not_mem_ridge ⟨0, by simpa using hx₀⟩

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_429676.main := by
  refine ⟨2, by norm_num, GFun, differentiable_GFun, ?_, euler_bounded⟩
  refine ⟨gamma, ?_, gamma_unbounded⟩
  intro t _
  exact (hasDerivAt_gamma t).hasDerivWithinAt

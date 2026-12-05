import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4

/-!
# Roth Asymptotic Calibration and 3-AP Extremizer Discharge of Sub-Linear 4-AP Scales

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4.H1` (eventual existence of
4-AP-free witnesses `A ⊆ [1, n]` balancing retained size against midpoint incidences) by proving:

1. **Exact 3-AP-free midpoint collapse (`threeAPFree_of_isAPFree3`, `isAPFree_four_of_three`,
   `midpoint_card_eq_self_of_isAPFree3`)**:
   Every 3-AP-free subset `A₀ ⊆ [1, n]` is automatically 4-AP-free and satisfies the exact
   diagonal midpoint count `|{(u, v) ∈ A₀ × A₀ : ∃ w ∈ A₀, u + v = 2 * w}| = |A₀|`, so its
   normalized midpoint multiplicity is `max 2 1 = 2`.
2. **Unconditional Roth density calibration (`r3_eventually_le_mul`,
   `eventually_two_le_two_rpow_logb`)**:
   Via `roth_3ap_theorem_nat`, `r 3 n / n → 0` as `n → ∞`, so for every `α > 0` eventually
   `2 ≤ 2 ^ (α * (logb 2 (1 / (r 3 n / n))) ^ 2)`.
3. **Unconditional discharge of all sub-linear 3-AP scales (`T(S) ≤ n`) and all sub-`2 / 3`-power
   scales (`r 4 n ≤ 4 * n * (r 3 n / n) ^ (2 / 3)`)**:
   Combining `H1` (`S.card ^ 3 ≤ 64 * max S.card T(S) * (r 3 n) ^ 2`) with `1 / 3 ≤ η` (`1 - η ≤ 2 / 3`),
   every scale `n` at which an extremal 4-AP-free set `S` has `T(S) ≤ n` satisfies
   `(r 4 n : ℝ) * (r 3 n / n) ^ η ≤ 4 * r 3 n`, so the **3-AP extremizer `A₀` (`|A₀| = r 3 n`)**
   itself witnesses `R4.H1` unconditionally! Only super-linear 3-AP scales (`n < T(S)`) remain in `H2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R2

open Erdos142 Filter Finset Real
open scoped Classical

/-- Unconditional 3-AP hypergraph sampling-and-deletion inequality on `[1, n]`:
every `S ⊆ Finset.Icc 1 n` (`1 ≤ n`) satisfies
`S.card ^ 3 ≤ 64 * max S.card T(S) * (r 3 n) ^ 2`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), 1 ≤ n → S ⊆ Finset.Icc 1 n →
    S.card ^ 3 ≤
      64 *
        max S.card
          (((S ×ˢ Finset.Icc 1 n).filter
            (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card) *
        (r 3 n) ^ 2

/-- Super-linear 3-AP witness extraction: restricts `R4.H1` strictly to scales `n` where an
extremal 4-AP-free subset `S ⊆ Finset.Icc 1 n` (`S.card = r 4 n`) has strictly more than `n`
positive-step 3-APs and satisfies `S.card ^ 3 ≤ 64 * T(S) * (r 3 n) ^ 2` and
`4 * n * (r 3 n / n) ^ (2 / 3) < S.card`. -/
def H2 : Prop :=
  ∃ η α K₀ : ℝ, 1 / 3 ≤ η ∧ 0 < α ∧ η + 2 * sqrt (2 * α) < 1 / 2 ∧ 0 < K₀ ∧
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ,
      1 ≤ n → S ⊆ Finset.Icc 1 n → (S : Set ℕ).IsAPOfLengthFree 4 → S.card = r 4 n →
      n < ((S ×ˢ Finset.Icc 1 n).filter (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card →
      S.card ^ 3 ≤
        64 *
          (((S ×ˢ Finset.Icc 1 n).filter
            (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card) *
          (r 3 n) ^ 2 →
      4 * (n : ℝ) * ((r 3 n : ℝ) / (n : ℝ)) ^ (2 / 3 : ℝ) < (S.card : ℝ) →
      ∃ A : Finset ℕ, A.Nonempty ∧ A ⊆ Finset.Icc 1 n ∧
        (A : Set ℕ).IsAPOfLengthFree 4 ∧
        (r 4 n : ℝ) * ((r 3 n : ℝ) / (n : ℝ)) ^ η ≤ K₀ * (A.card : ℝ) ∧
        max (2 : ℝ)
          (((((A ×ˢ A).filter (fun (u, v) => ∃ w ∈ A, u + v = 2 * w)).card : ℝ)) / (A.card : ℝ)) ≤
          (2 : ℝ) ^ (α * (logb 2 (1 / ((r 3 n : ℝ) / (n : ℝ)))) ^ 2)

/-- Existence of an extremal `k`-AP-free subset of `Finset.Icc 1 n` of cardinality `r k n`. -/
lemma exists_extremizer (k n : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k n := by
  let E : Set ℕ := {x : ℕ | ∃ (A : Finset ℕ) (_ : A ⊆ Finset.Icc 1 n)
    (_ : (A : Set ℕ).IsAPOfLengthFree k), A.card = x}
  have hne : E.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT ⟨a, d, hcard, _⟩
    have hTempty : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    rw [hTempty] at hcard
    simp at hcard
    rw [← hcard]
    norm_num
  have hbdd : BddAbove E := by
    refine ⟨n, ?_⟩
    rintro m ⟨A, hA, _, rfl⟩
    calc
      A.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hA
      _ = n := by simp
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨S, hS, hfree, hcard⟩

/-- A `3`-AP-free subset of `ℕ` contains no positive-step `3`-AP `{a, a + d, a + 2 * d}`. -/
lemma no_three_ap_of_isAPFree3 {S : Finset ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree 3)
    {a d : ℕ} (hd : 0 < d) : ¬ (a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S) := by
  rintro ⟨ha, hb, hc⟩
  let U : Finset ℕ := {a, a + d, a + 2 * d}
  have hU_sub : (U : Set ℕ) ⊆ (S : Set ℕ) := by
    intro z hz
    simp only [U, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hU_card : U.card = 3 := by
    dsimp [U]
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  have hU_enat : ENat.card (U : Set ℕ) = (3 : ℕ∞) := by
    rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hU_card]
    rfl
  have h31 : (3 : ℕ∞) ≤ 1 := by
    refine hfree (U : Set ℕ) hU_sub ⟨a, d, hU_enat, ?_⟩
    ext z
    simp only [U, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_setOf_eq, smul_eq_mul]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, by ring⟩
      · exact ⟨1, by decide, by ring⟩
      · exact ⟨2, by decide, by ring⟩
    · rintro ⟨i, hi, rfl⟩
      have hi3 : i < 3 := by exact_mod_cast hi
      interval_cases i <;> omega
  norm_num at h31

/-- Every `3`-AP-free subset of `ℕ` is `4`-AP-free. -/
lemma isAPFree_four_of_three {S : Finset ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree 3) :
    (S : Set ℕ).IsAPOfLengthFree 4 := by
  intro T hT ⟨a, d, hcard, hterms⟩
  have hmem (i : ℕ) (hi : i < 4) : a + i * d ∈ S := by
    apply hT
    rw [hterms]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  by_cases hd0 : d = 0
  · have hsub1 : T ⊆ ({a} : Set ℕ) := by
      rw [hterms, hd0]
      rintro _ ⟨i, -, rfl⟩
      simp
    rw [ENat.card_coe_set_eq] at hcard
    have hle1 : T.encard ≤ ({a} : Set ℕ).encard := Set.encard_le_encard hsub1
    rw [hcard, Set.encard_singleton] at hle1
    norm_num at hle1
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    exact False.elim (no_three_ap_of_isAPFree3 hfree hd
      ⟨by simpa using hmem 0 (by decide),
       by simpa using hmem 1 (by decide),
       by simpa using hmem 2 (by decide)⟩)

/-- Every `3`-AP-free finset in `ℕ` satisfies Mathlib's `ThreeAPFree`. -/
lemma threeAPFree_of_isAPFree3 {S : Finset ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree 3) :
    ThreeAPFree (S : Set ℕ) := by
  intro x hx y hy z hz hsum
  by_contra hne
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · let d := y - x
    have hd : 0 < d := by omega
    have hy_eq : x + d = y := by omega
    have hz_eq : x + 2 * d = z := by omega
    exact no_three_ap_of_isAPFree3 hfree hd ⟨hx, hy_eq.symm ▸ hy, hz_eq.symm ▸ hz⟩
  · let d := y - z
    have hd : 0 < d := by omega
    have hy_eq : z + d = y := by omega
    have hx_eq : z + 2 * d = x := by omega
    exact no_three_ap_of_isAPFree3 hfree hd ⟨hz, hy_eq.symm ▸ hy, hx_eq.symm ▸ hx⟩

/-- In a `3`-AP-free finset `A`, the midpoint incidence count equals `A.card`. -/
lemma midpoint_card_eq_self_of_isAPFree3 {A : Finset ℕ}
    (hfree : (A : Set ℕ).IsAPOfLengthFree 3) :
    ((A ×ˢ A).filter (fun (u, v) => ∃ w ∈ A, u + v = 2 * w)).card = A.card := by
  have h3 := threeAPFree_of_isAPFree3 hfree
  have heq :
      (A ×ˢ A).filter (fun (u, v) => ∃ w ∈ A, u + v = 2 * w) = A.image (fun u => (u, u)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv⟩, w, hw, huv⟩
      have huw : u = w := h3 hu hw hv (by omega)
      have hvw : v = w := by omega
      exact ⟨u, hu, rfl, huw.trans hvw.symm⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨⟨hx, hx⟩, x, hx, by ring⟩
  rw [heq]
  exact Finset.card_image_of_injective A (fun x y h => (Prod.mk.inj h).1)

/-- Roth's theorem transferred to `Erdos142.r 3 n`: for every `ε > 0`, eventually `r 3 n ≤ ε * n`. -/
lemma r3_eventually_le_mul {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (r 3 n : ℝ) ≤ ε * (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (max 1 (cornersTheoremBound ((ε / 2) / 3)))] with n hn
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hn_roth : cornersTheoremBound ((ε / 2) / 3) ≤ n := (le_max_right 1 _).trans hn
  obtain ⟨A₀, hA₀_sub, hA₀_free, hA₀_card⟩ := exists_extremizer 3 n
  let B : Finset ℕ := A₀.image (fun x => x - 1)
  have hB_range : B ⊆ Finset.range n := by
    intro y hy
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hy
    have hxI := Finset.mem_Icc.mp (hA₀_sub hxA)
    exact Finset.mem_range.mpr (by omega)
  have hB_card : B.card = r 3 n := by
    rw [← hA₀_card]
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    dsimp only at hxy
    have hx1 := (Finset.mem_Icc.mp (hA₀_sub hx)).1
    have hy1 := (Finset.mem_Icc.mp (hA₀_sub hy)).1
    omega
  have hB_free : ThreeAPFree (B : Set ℕ) := by
    have h3A := threeAPFree_of_isAPFree3 hA₀_free
    intro u hu v hv w hw hsum
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨z, hzA, rfl⟩ := Finset.mem_image.mp hw
    have hx1 := (Finset.mem_Icc.mp (hA₀_sub hxA)).1
    have hy1 := (Finset.mem_Icc.mp (hA₀_sub hyA)).1
    have hz1 := (Finset.mem_Icc.mp (hA₀_sub hzA)).1
    have hxyz : x + z = y + y := by omega
    have hxy := h3A hxA hyA hzA hxyz
    rw [hxy]
  by_contra! hgt
  have hge_half : (ε / 2) * (n : ℝ) ≤ (B.card : ℝ) := by
    rw [hB_card]
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact roth_3ap_theorem_nat (ε / 2) (by positivity) hn_roth B hB_range hge_half hB_free

/-- Eventual logarithmic incidence slack from Roth's theorem: for any `α > 0`, eventually
`2 ≤ 2 ^ (α * (logb 2 (1 / (r 3 n / n))) ^ 2)`. -/
lemma eventually_two_le_two_rpow_logb {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ≤ (2 : ℝ) ^ (α * (Real.logb 2 (1 / ((r 3 n : ℝ) / (n : ℝ)))) ^ 2) := by
  let M : ℝ := 1 / Real.sqrt α + 1
  have hM_pos : 0 < M := by positivity
  have hε_pos : 0 < (2 : ℝ) ^ (-M) := Real.rpow_pos_of_pos (by norm_num) (-M)
  filter_upwards [eventually_ge_atTop 1, r3_eventually_le_mul hε_pos] with n hn1 hr3
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr3_pos_nat : 0 < r 3 n :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4.r3_positive (by omega)
  have hr3_pos : 0 < (r 3 n : ℝ) := by exact_mod_cast hr3_pos_nat
  set q : ℝ := (r 3 n : ℝ) / (n : ℝ)
  have hq_pos : 0 < q := div_pos hr3_pos hn_pos
  have hq_le : q ≤ (2 : ℝ) ^ (-M) := by
    dsimp [q]
    rwa [div_le_iff₀ hn_pos]
  have hinv_ge : (2 : ℝ) ^ M ≤ 1 / q := by
    rw [le_div_iff₀ hq_pos]
    calc
      (2 : ℝ) ^ M * q ≤ (2 : ℝ) ^ M * (2 : ℝ) ^ (-M) :=
        mul_le_mul_of_nonneg_left hq_le (Real.rpow_pos_of_pos (by norm_num) M).le
      _ = (2 : ℝ) ^ (M + (-M)) := (Real.rpow_add (by norm_num) M (-M)).symm
      _ = 1 := by simp
  have hlogb_ge : M ≤ Real.logb 2 (1 / q) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos (by norm_num) M) hinv_ge
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
  have hM2_ge : 1 ≤ α * M ^ 2 := by
    have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    have hM_gt : 1 / Real.sqrt α ≤ M := by dsimp [M]; linarith
    have hsq : (1 / Real.sqrt α) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (by positivity) hM_gt 2
    have h1eq : α * (1 / Real.sqrt α) ^ 2 = 1 := by
      rw [div_pow, one_pow, Real.sq_sqrt hα.le]
      field_simp [hα.ne']
    nlinarith [mul_le_mul_of_nonneg_left hsq hα.le]
  have hexp_ge1 : 1 ≤ α * (Real.logb 2 (1 / q)) ^ 2 := by
    have hsq : M ^ 2 ≤ (Real.logb 2 (1 / q)) ^ 2 :=
      pow_le_pow_left₀ hM_pos.le hlogb_ge 2
    nlinarith [mul_le_mul_of_nonneg_left hsq hα.le]
  calc
    (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    _ ≤ (2 : ℝ) ^ (α * (Real.logb 2 (1 / q)) ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge1

/-- Cube-to-`2 / 3`-power conversion on `[0, ∞)`. -/
lemma le_four_mul_rpow_two_thirds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hcube : x ^ 3 ≤ 64 * y ^ 2) :
    x ≤ 4 * y ^ (2 / 3 : ℝ) := by
  by_cases hy0 : y = 0
  · subst hy0
    have hx3 : x ^ 3 ≤ 0 := by linarith
    have hx0 : x = 0 := by
      by_contra hne
      have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
      linarith [pow_pos hx_pos 3]
    rw [hx0]
    positivity
  · have hrhs_cube : (4 * y ^ (2 / 3 : ℝ)) ^ 3 = 64 * y ^ 2 := by
      rw [mul_pow]
      have h4 : (4 : ℝ) ^ 3 = 64 := by norm_num
      have hy_pow : (y ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = y ^ (2 : ℝ) := by
        rw [← Real.rpow_natCast (y ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hy]
        norm_num
      rw [h4, hy_pow, Real.rpow_two]
    rw [← hrhs_cube] at hcube
    have hrhs_nonneg : 0 ≤ 4 * y ^ (2 / 3 : ℝ) := by positivity
    by_contra! hgt
    have hlt_cube : (4 * y ^ (2 / 3 : ℝ)) ^ 3 < x ^ 3 :=
      pow_lt_pow_left₀ hgt hrhs_nonneg (by decide)
    linarith

/-- Main reduction bridge discharging sub-linear 3-AP scales via the 3-AP extremizer. -/
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4.H1 := by
  rintro hdel ⟨η, α, K₀, hη_ge, hα_pos, hgain, hK₀, hsuper⟩
  let K : ℝ := max 4 K₀
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left (4 : ℝ) K₀)
  refine ⟨η, α, K, by linarith, hα_pos.le, hgain, hK_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_two_le_two_rpow_logb hα_pos, hsuper] with
    n hn1 hlog_slack hsup_n
  obtain ⟨S, hS_sub, hS_free, hS_card⟩ := exists_extremizer 4 n
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr3_pos_nat : 0 < r 3 n :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4.r3_positive (by omega)
  have hr3_le_nat : r 3 n ≤ n :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4.r_le_length 3 n
  set q : ℝ := (r 3 n : ℝ) / (n : ℝ)
  have hq_pos : 0 < q := div_pos (by exact_mod_cast hr3_pos_nat) hn_pos
  have hq_le1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one hn_pos]
    exact_mod_cast hr3_le_nat
  -- Helper: whenever r 4 n ≤ 4 * n * q ^ (2 / 3), the 3-AP extremizer A₀ closes R4.H1 directly!
  have close_via_r3_extremizer
      (hbdd23 : (r 4 n : ℝ) ≤ 4 * (n : ℝ) * q ^ (2 / 3 : ℝ)) :
      ∃ A : Finset ℕ, A.Nonempty ∧ A ⊆ Finset.Icc 1 n ∧
        (A : Set ℕ).IsAPOfLengthFree 4 ∧
        (r 4 n : ℝ) * q ^ η ≤ K * (A.card : ℝ) ∧
        max (2 : ℝ)
          (((((A ×ˢ A).filter (fun (u, v) => ∃ w ∈ A, u + v = 2 * w)).card : ℝ)) / (A.card : ℝ)) ≤
          (2 : ℝ) ^ (α * (logb 2 (1 / q)) ^ 2) := by
    obtain ⟨A₀, hA₀_sub, hA₀_free3, hA₀_card⟩ := exists_extremizer 3 n
    have hA₀_ne : A₀.Nonempty := Finset.card_pos.mp (by omega)
    have hA₀_free4 : (A₀ : Set ℕ).IsAPOfLengthFree 4 := isAPFree_four_of_three hA₀_free3
    have hmid_eq :
        ((A₀ ×ˢ A₀).filter (fun (u, v) => ∃ w ∈ A₀, u + v = 2 * w)).card = A₀.card :=
      midpoint_card_eq_self_of_isAPFree3 hA₀_free3
    have hA₀_posR : 0 < (A₀.card : ℝ) := by exact_mod_cast (by omega : 0 < A₀.card)
    have hmid_div :
        ((((A₀ ×ˢ A₀).filter (fun (u, v) => ∃ w ∈ A₀, u + v = 2 * w)).card : ℝ)) / (A₀.card : ℝ) = 1 := by
      rw [hmid_eq, div_self hA₀_posR.ne']
    have hmax_eq2 :
        max (2 : ℝ)
          (((((A₀ ×ˢ A₀).filter (fun (u, v) => ∃ w ∈ A₀, u + v = 2 * w)).card : ℝ)) / (A₀.card : ℝ)) = 2 := by
      rw [hmid_div]
      exact max_eq_left (by norm_num)
    have hq_exp_le : q ^ (2 / 3 : ℝ) ≤ q ^ (1 - η) := by
      rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hq_pos]
      apply Real.exp_le_exp.mpr
      have hlog_nonpos : Real.log q ≤ 0 := Real.log_nonpos hq_pos.le hq_le1
      exact mul_le_mul_of_nonpos_left (by linarith) hlog_nonpos
    have h4_le_K : (4 : ℝ) ≤ K := le_max_left (4 : ℝ) K₀
    have hsize : (r 4 n : ℝ) * q ^ η ≤ K * (A₀.card : ℝ) := by
      calc
        (r 4 n : ℝ) * q ^ η
            ≤ (4 * (n : ℝ) * q ^ (2 / 3 : ℝ)) * q ^ η :=
              mul_le_mul_of_nonneg_right hbdd23 (Real.rpow_pos_of_pos hq_pos η).le
        _ ≤ (4 * (n : ℝ) * q ^ (1 - η)) * q ^ η := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hq_exp_le (by positivity))
                (Real.rpow_pos_of_pos hq_pos η).le
        _ = 4 * (n : ℝ) * (q ^ (1 - η) * q ^ η) := by ring
        _ = 4 * (n : ℝ) * q ^ ((1 - η) + η) := by rw [← Real.rpow_add hq_pos]
        _ = 4 * (n : ℝ) * q := by simp
        _ = 4 * (r 3 n : ℝ) := by
              dsimp [q]
              field_simp [hn_pos.ne']
        _ = 4 * (A₀.card : ℝ) := by rw [hA₀_card]
        _ ≤ K * (A₀.card : ℝ) := mul_le_mul_of_nonneg_right h4_le_K hA₀_posR.le
    refine ⟨A₀, hA₀_ne, hA₀_sub, hA₀_free4, hsize, ?_⟩
    rw [hmax_eq2]
    exact hlog_slack
  set T : ℕ := ((S ×ˢ Finset.Icc 1 n).filter (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card
  by_cases hT : T ≤ n
  · -- Sub-linear 3-AP regime T(S) ≤ n discharged unconditionally via H1 + A₀
    have hS_le_n : S.card ≤ n := by
      calc
        S.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hS_sub
        _ = n := by simp
    have hmax_le : max S.card T ≤ n := max_le hS_le_n hT
    have hdel_S := hdel n S hn1 hS_sub
    change S.card ^ 3 ≤ 64 * max S.card T * (r 3 n) ^ 2 at hdel_S
    have hcube_nat : S.card ^ 3 ≤ 64 * n * (r 3 n) ^ 2 :=
      hdel_S.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hmax_le))
    have hcube_real : (S.card : ℝ) ^ 3 ≤ 64 * (n : ℝ) * (r 3 n : ℝ) ^ 2 := by
      exact_mod_cast hcube_nat
    have hdiv_cube : ((S.card : ℝ) / (n : ℝ)) ^ 3 ≤ 64 * q ^ 2 := by
      dsimp [q]
      rw [div_pow, div_pow, div_le_iff₀ (pow_pos hn_pos 3)]
      have hrhs_eq : 64 * ((r 3 n : ℝ) ^ 2 / (n : ℝ) ^ 2) * (n : ℝ) ^ 3 =
          64 * (n : ℝ) * (r 3 n : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']
      linarith
    have hquot := le_four_mul_rpow_two_thirds (by positivity) hq_pos.le hdiv_cube
    have hmul := mul_le_mul_of_nonneg_right hquot hn_pos.le
    rw [div_mul_cancel₀ _ hn_pos.ne', hS_card] at hmul
    exact close_via_r3_extremizer (by linarith)
  · by_cases hdens : (S.card : ℝ) ≤ 4 * (n : ℝ) * q ^ (2 / 3 : ℝ)
    · rw [hS_card] at hdens
      exact close_via_r3_extremizer hdens
    · -- Super-linear, super-2/3-power regime passed to H2
      have hT_gt : n < T := Nat.lt_of_not_le hT
      have hdens_gt : 4 * (n : ℝ) * q ^ (2 / 3 : ℝ) < (S.card : ℝ) := lt_of_not_ge hdens
      have hS_le_n : S.card ≤ n := by
        calc
          S.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hS_sub
          _ = n := by simp
      have hmax_eq : max S.card T = T := max_eq_right (hS_le_n.trans hT_gt.le)
      have hdel_S := hdel n S hn1 hS_sub
      change S.card ^ 3 ≤ 64 * max S.card T * (r 3 n) ^ 2 at hdel_S
      rw [hmax_eq] at hdel_S
      obtain ⟨A, hAne, hAsub, hAfree, hsize0, hinc⟩ :=
        hsup_n S hn1 hS_sub hS_free hS_card hT_gt hdel_S hdens_gt
      have hK₀_le : K₀ ≤ K := le_max_right (4 : ℝ) K₀
      refine ⟨A, hAne, hAsub, hAfree, ?_, hinc⟩
      exact hsize0.trans (mul_le_mul_of_nonneg_right hK₀_le (Nat.cast_nonneg A.card))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R2

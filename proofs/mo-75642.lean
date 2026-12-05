import OMAStatements.S_mo_75642

/-!
# Proof for MO #75642: Distribution of `log_μ n` mod 1

Proves all four parts of `OMA.S_mo_75642.main`:
1. Density of `fracLog μ n` in `[0, 1)`.
2. Exact oscillation limits `liminf` and `limsup` of `empCDF μ α N`.
3. Non-uniform distribution via `liminf < limsup` using the algebraic identity
   `(1 - μ ^ α) * (1 - μ ^ (1 - α)) > 0`.
4. Generalized Benford law (`logCDF μ α N → α`).
-/

open Filter

namespace OMA.P_mo_75642

open OMA.S_mo_75642

private lemma base_gt_one {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) : 1 < μ⁻¹ :=
  one_lt_inv₀ h0 |>.mpr h1

private lemma fracLog_eq_fract_neg {μ : ℝ} (n : ℕ) :
    fracLog μ n = Int.fract (-(Real.log (n : ℝ) / Real.log μ⁻¹)) := by
  simp only [fracLog, Real.log_inv, div_neg, neg_neg]

private lemma lt_log_div_iff {b x y : ℝ} (hb : 1 < b) (hy : 0 < y) :
    x < Real.log y / Real.log b ↔ b ^ x < y := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hlog : 0 < Real.log b := Real.log_pos hb
  rw [lt_div_iff₀ hlog, ← Real.log_rpow hb0 x]
  exact Real.log_lt_log_iff (Real.rpow_pos_of_pos hb0 x) hy

private lemma log_div_lt_iff {b x y : ℝ} (hb : 1 < b) (hy : 0 < y) :
    Real.log y / Real.log b < x ↔ y < b ^ x := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hlog : 0 < Real.log b := Real.log_pos hb
  rw [div_lt_iff₀ hlog, ← Real.log_rpow hb0 x]
  exact Real.log_lt_log_iff hy (Real.rpow_pos_of_pos hb0 x)

private lemma le_log_div_iff {b x y : ℝ} (hb : 1 < b) (hy : 0 < y) :
    x ≤ Real.log y / Real.log b ↔ b ^ x ≤ y := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hlog : 0 < Real.log b := Real.log_pos hb
  rw [le_div_iff₀ hlog, ← Real.log_rpow hb0 x]
  exact Real.log_le_log_iff (Real.rpow_pos_of_pos hb0 x) hy

private lemma fract_neg_of_Ioo {x : ℝ} {k : ℕ} (h1 : (k : ℝ) < x) (h2 : x < (k + 1 : ℝ)) :
    Int.fract (-x) = (k + 1 : ℝ) - x := by
  have hf : Int.floor (-x) = -((k : ℤ) + 1) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [Int.fract, hf]
  push_cast
  ring

private lemma dense_part {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) :
    ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      ∃ n : ℕ, 1 ≤ n ∧ u < fracLog μ n ∧ fracLog μ n < v := by
  intro u v hu huv hv
  set b := μ⁻¹
  have hb : 1 < b := base_gt_one h0 h1
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hdiff : 0 < b ^ (1 - u) - b ^ (1 - v) := by
    apply sub_pos.mpr
    exact Real.rpow_lt_rpow_of_exponent_lt hb (by linarith)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (b ^ (1 - u) - b ^ (1 - v))) hb
  have hk_mul : 1 < b ^ (k : ℝ) * (b ^ (1 - u) - b ^ (1 - v)) := by
    rw [← Real.rpow_natCast b k] at hk
    have := mul_lt_mul_of_pos_right hk hdiff
    rwa [div_mul_cancel₀ _ (ne_of_gt hdiff)] at this
  have hgap : b ^ ((k : ℝ) + 1 - v) + 1 < b ^ ((k : ℝ) + 1 - u) := by
    have h1v : b ^ ((k : ℝ) + 1 - v) = b ^ (k : ℝ) * b ^ (1 - v) := by
      rw [← Real.rpow_add hb0]; ring_nf
    have h1u : b ^ ((k : ℝ) + 1 - u) = b ^ (k : ℝ) * b ^ (1 - u) := by
      rw [← Real.rpow_add hb0]; ring_nf
    rw [h1v, h1u]
    linarith
  let n : ℕ := Nat.floor (b ^ ((k : ℝ) + 1 - v)) + 1
  have hn_pos : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_gt : b ^ ((k : ℝ) + 1 - v) < (n : ℝ) := by
    push_cast [n]
    exact Nat.lt_floor_add_one _
  have hn_lt : (n : ℝ) < b ^ ((k : ℝ) + 1 - u) := by
    have hle : (n : ℝ) ≤ b ^ ((k : ℝ) + 1 - v) + 1 := by
      push_cast [n]
      linarith [Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hb0 ((k : ℝ) + 1 - v)))]
    exact lt_of_le_of_lt hle hgap
  have hx_gt : (k : ℝ) + 1 - v < Real.log (n : ℝ) / Real.log b :=
    (lt_log_div_iff hb hn_real_pos).mpr hn_gt
  have hx_lt : Real.log (n : ℝ) / Real.log b < (k : ℝ) + 1 - u :=
    (log_div_lt_iff hb hn_real_pos).mpr hn_lt
  have hx_k : (k : ℝ) < Real.log (n : ℝ) / Real.log b := by linarith
  have hx_k1 : Real.log (n : ℝ) / Real.log b < (k + 1 : ℝ) := by linarith
  refine ⟨n, hn_pos, ?_, ?_⟩
  · rw [fracLog_eq_fract_neg, fract_neg_of_Ioo hx_k hx_k1]
    linarith
  · rw [fracLog_eq_fract_neg, fract_neg_of_Ioo hx_k hx_k1]
    linarith

private lemma fracLog_lt_char {μ α : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    fracLog μ n < α ↔
      (∃ j : ℕ, (n : ℝ) = (μ⁻¹) ^ (j : ℝ)) ∨
      (∃ j : ℕ, (μ⁻¹) ^ ((j : ℝ) + 1 - α) < (n : ℝ) ∧
        (n : ℝ) < (μ⁻¹) ^ ((j + 1 : ℕ) : ℝ)) := by
  set b := μ⁻¹
  have hb : 1 < b := base_gt_one h0 h1
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hx0 : 0 ≤ Real.log (n : ℝ) / Real.log b :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (le_of_lt (Real.log_pos hb))
  set j : ℕ := Nat.floor (Real.log (n : ℝ) / Real.log b)
  have hj1 : (j : ℝ) ≤ Real.log (n : ℝ) / Real.log b := Nat.floor_le hx0
  have hj2 : Real.log (n : ℝ) / Real.log b < (j + 1 : ℝ) := Nat.lt_floor_add_one _
  have hb_j1 : b ^ (j : ℝ) ≤ (n : ℝ) := (le_log_div_iff hb hn0).mp hj1
  have hb_j2 : (n : ℝ) < b ^ ((j + 1 : ℕ) : ℝ) := by
    have := (log_div_lt_iff hb hn0).mp hj2
    simpa [Nat.cast_add, Nat.cast_one] using this
  constructor
  · intro hlt
    rcases eq_or_lt_of_le hb_j1 with heq | hgt
    · exact Or.inl ⟨j, heq.symm⟩
    · have hx_gt : (j : ℝ) < Real.log (n : ℝ) / Real.log b :=
        (lt_log_div_iff hb hn0).mpr hgt
      have hfl : fracLog μ n = (j + 1 : ℝ) - Real.log (n : ℝ) / Real.log b := by
        rw [fracLog_eq_fract_neg]
        exact fract_neg_of_Ioo hx_gt hj2
      rw [hfl] at hlt
      have hx_alpha : (j : ℝ) + 1 - α < Real.log (n : ℝ) / Real.log b := by linarith
      exact Or.inr ⟨j, (lt_log_div_iff hb hn0).mp hx_alpha, hb_j2⟩
  · intro h
    rcases h with ⟨m, hm⟩ | ⟨m, hm1, hm2⟩
    · have hx_eq : Real.log (n : ℝ) / Real.log b = (m : ℝ) := by
        rw [hm, Real.log_rpow hb0, mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos hb))]
      rw [fracLog_eq_fract_neg, hx_eq]
      have hz : Int.fract (-(m : ℝ)) = 0 := by
        have : -(m : ℝ) = ((-(m : ℤ) : ℤ) : ℝ) := by push_cast; ring
        rw [this, Int.fract_intCast]
      linarith
    · have hx1 : (m : ℝ) + 1 - α < Real.log (n : ℝ) / Real.log b :=
        (lt_log_div_iff hb hn0).mpr hm1
      have hx2 : Real.log (n : ℝ) / Real.log b < (m + 1 : ℝ) := by
        have := (log_div_lt_iff hb hn0).mpr hm2
        simpa [Nat.cast_add, Nat.cast_one] using this
      have hx_m : (m : ℝ) < Real.log (n : ℝ) / Real.log b := by linarith
      rw [fracLog_eq_fract_neg, fract_neg_of_Ioo hx_m hx2]
      linarith

private lemma card_Ico_real {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    B - A - 1 ≤ ((Finset.Ico (Nat.floor A + 1) (Nat.ceil B)).card : ℝ) ∧
      ((Finset.Ico (Nat.floor A + 1) (Nat.ceil B)).card : ℝ) ≤ B - A + 1 := by
  have hB : 0 ≤ B := le_trans hA hAB
  rw [Nat.card_Ico]
  have hf1 : A < (Nat.floor A : ℝ) + 1 := Nat.lt_floor_add_one A
  have hf2 : (Nat.floor A : ℝ) ≤ A := Nat.floor_le hA
  have hc1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
  have hc2 : (Nat.ceil B : ℝ) < B + 1 := Nat.ceil_lt_add_one hB
  rcases le_or_gt (Nat.floor A + 1) (Nat.ceil B) with hle | hlt
  · have hcast : ((Nat.ceil B - (Nat.floor A + 1) : ℕ) : ℝ) =
        (Nat.ceil B : ℝ) - ((Nat.floor A : ℝ) + 1) := by
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [hcast]
    constructor <;> linarith
  · have hsub : Nat.ceil B - (Nat.floor A + 1) = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt)
    rw [hsub, Nat.cast_zero]
    have hlt_r : (Nat.ceil B : ℝ) < (Nat.floor A : ℝ) + 1 := by exact_mod_cast hlt
    constructor <;> linarith

private lemma full_block_eq_Ico {b α : ℝ} {N j k : ℕ}
    (hb : 1 < b) (hjk : j < k) (hNk : b ^ (k : ℝ) ≤ (N : ℝ)) :
    (Finset.Icc 1 N).filter (fun n : ℕ => b ^ ((j : ℝ) + 1 - α) < (n : ℝ) ∧
        (n : ℝ) < b ^ ((j + 1 : ℕ) : ℝ)) =
      Finset.Ico (Nat.floor (b ^ ((j : ℝ) + 1 - α)) + 1)
        (Nat.ceil (b ^ ((j + 1 : ℕ) : ℝ))) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hB_le : b ^ ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    exact (Real.rpow_le_rpow_left_iff hb).mpr hj1 |>.trans hNk
  have hceil : Nat.ceil (b ^ ((j + 1 : ℕ) : ℝ)) ≤ N := Nat.ceil_le.mpr hB_le
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨_, hAn, hnB⟩
    have h1 : Nat.floor (b ^ ((j : ℝ) + 1 - α)) + 1 ≤ n := by
      by_contra h
      push Not at h
      have : (n : ℝ) ≤ (Nat.floor (b ^ ((j : ℝ) + 1 - α)) : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp h
      linarith [Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hb0 ((j : ℝ) + 1 - α)))]
    have h2 : n < Nat.ceil (b ^ ((j + 1 : ℕ) : ℝ)) := by
      by_contra h
      push Not at h
      have : b ^ ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h)
      linarith
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hn1 : 1 ≤ n := le_trans (Nat.succ_le_succ (Nat.zero_le _)) h1
    have hnN : n ≤ N := le_trans (le_of_lt h2) hceil
    have hAn : b ^ ((j : ℝ) + 1 - α) < (n : ℝ) := by
      have : (Nat.floor (b ^ ((j : ℝ) + 1 - α)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.lt_floor_add_one (b ^ ((j : ℝ) + 1 - α))]
    have hnB : (n : ℝ) < b ^ ((j + 1 : ℕ) : ℝ) := by
      by_contra h
      push Not at h
      exact absurd (Nat.ceil_le.mpr h) (not_le_of_gt h2)
    exact ⟨⟨hn1, hnN⟩, hAn, hnB⟩

private lemma U_eq_b {μ α : ℝ} (h0 : 0 < μ) (h1 : μ < 1) :
    (1 - μ ^ α) / (1 - μ) = (μ⁻¹ - μ⁻¹ ^ (1 - α)) / (μ⁻¹ - 1) := by
  set b := μ⁻¹
  have hb : 1 < b := base_gt_one h0 h1
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hmu_ne : 1 - μ ≠ 0 := sub_ne_zero.mpr (ne_of_gt h1)
  have hb_ne : b - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hb)
  have h1a : b ^ (1 - α) = μ ^ α * b := by
    have hsub : b ^ (1 - α) = b ^ (1 : ℝ) * b ^ (-α) := by
      rw [← Real.rpow_add hb0]; ring_nf
    rw [hsub, Real.rpow_one, Real.inv_rpow (le_of_lt h0), Real.rpow_neg (le_of_lt h0), inv_inv]
    ring
  rw [h1a]
  field_simp [hmu_ne, hb_ne]
  have hbm : b * μ = 1 := inv_mul_cancel₀ (ne_of_gt h0)
  rw [← sub_eq_zero]
  calc (1 - μ ^ α) * (b - 1) - (1 - μ ^ α) * (1 - μ) * b
      = (b * μ - 1) * (1 - μ ^ α) := by ring
    _ = 0 := by rw [hbm]; ring

private lemma L_eq_U {μ α : ℝ} (h0 : 0 < μ) (h1 : μ < 1) :
    (μ ^ (-α) - 1) / (μ ^ (-1 : ℝ) - 1) = ((1 - μ ^ α) / (1 - μ)) * (μ⁻¹) ^ (α - 1) := by
  set b := μ⁻¹
  have hb : 1 < b := base_gt_one h0 h1
  have hmu_ne : 1 - μ ≠ 0 := sub_ne_zero.mpr (ne_of_gt h1)
  have hmu_inv_ne : μ ^ (-1 : ℝ) - 1 ≠ 0 := by
    rw [Real.rpow_neg_one]; exact sub_ne_zero.mpr (ne_of_gt hb)
  have hba : b ^ (α - 1) = μ ^ (1 - α) := by
    rw [Real.inv_rpow (le_of_lt h0), ← Real.rpow_neg (le_of_lt h0)]; ring_nf
  have h1' : μ ^ (-1 : ℝ) - 1 = (1 - μ) / μ := by
    rw [Real.rpow_neg_one]; field_simp [ne_of_gt h0]
  have h2' : μ ^ (-α) - 1 = (μ ^ (1 - α) - μ) / μ := by
    have hm : μ ^ (-α) * μ = μ ^ (1 - α) := by
      conv_lhs => rhs; rw [← Real.rpow_one μ]
      rw [← Real.rpow_add h0]; congr 1; ring
    field_simp [ne_of_gt h0]
    linarith [hm]
  rw [h1', h2', div_div_div_cancel_right₀ (ne_of_gt h0), hba]
  have hmul : μ ^ α * μ ^ (1 - α) = μ := by
    rw [← Real.rpow_add h0]; ring_nf; exact Real.rpow_one μ
  field_simp [hmu_ne]
  linarith [hmul]

private lemma geom_block_sum {μ α : ℝ} (h0 : 0 < μ) (h1 : μ < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, ((μ⁻¹) ^ ((j + 1 : ℕ) : ℝ) - (μ⁻¹) ^ ((j : ℝ) + 1 - α)) =
      ((1 - μ ^ α) / (1 - μ)) * ((μ⁻¹) ^ (k : ℝ) - 1) := by
  set b := μ⁻¹
  have hb : 1 < b := base_gt_one h0 h1
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hterm : ∀ j : ℕ, b ^ ((j + 1 : ℕ) : ℝ) - b ^ ((j : ℝ) + 1 - α) =
      (b - b ^ (1 - α)) * b ^ j := by
    intro j
    rw [← Real.rpow_natCast b j]
    have ha1 : b ^ ((j + 1 : ℕ) : ℝ) = b * b ^ (j : ℝ) := by
      have : ((j + 1 : ℕ) : ℝ) = 1 + (j : ℝ) := by push_cast; ring
      rw [this, Real.rpow_add hb0, Real.rpow_one]
    have ha2 : b ^ ((j : ℝ) + 1 - α) = b ^ (1 - α) * b ^ (j : ℝ) := by
      have : (j : ℝ) + 1 - α = (1 - α) + (j : ℝ) := by ring
      rw [this, Real.rpow_add hb0]
    rw [ha1, ha2]
    ring
  simp_rw [hterm, ← Finset.mul_sum, geom_sum_eq (ne_of_gt hb) k, U_eq_b h0 h1, Real.rpow_natCast]
  ring

open Classical in
private lemma count_bounds {μ α : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) {N : ℕ} (hN : 1 ≤ N) :
    let b := μ⁻¹
    let k := Nat.floor (Real.log (N : ℝ) / Real.log b)
    let U := (1 - μ ^ α) / (1 - μ)
    let C := (((Finset.Icc 1 N).filter fun n => fracLog μ n < α).card : ℝ)
    let topCard := ((Finset.Ico (Nat.floor (b ^ ((k : ℝ) + 1 - α)) + 1) (N + 1)).card : ℝ)
    U * (b ^ (k : ℝ) - 1) - (k : ℝ) + topCard ≤ C ∧
      C ≤ U * (b ^ (k : ℝ) - 1) + 2 * (k : ℝ) + 1 + topCard := by
  intro b k U C topCard
  have hb : 1 < b := base_gt_one h0 h1
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hx0 : 0 ≤ Real.log (N : ℝ) / Real.log b :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hN)) (le_of_lt (Real.log_pos hb))
  have hNk : b ^ (k : ℝ) ≤ (N : ℝ) := (le_log_div_iff hb hN0).mp (Nat.floor_le hx0)
  have hNk1 : (N : ℝ) < b ^ ((k + 1 : ℕ) : ℝ) := by
    have := (log_div_lt_iff hb hN0).mp (Nat.lt_floor_add_one _)
    simpa [Nat.cast_add, Nat.cast_one] using this
  let S : Finset ℕ := (Finset.Icc 1 N).filter fun n => fracLog μ n < α
  let I : ℕ → Finset ℕ := fun j =>
    (Finset.Icc 1 N).filter fun n =>
      b ^ ((j : ℝ) + 1 - α) < (n : ℝ) ∧ (n : ℝ) < b ^ ((j + 1 : ℕ) : ℝ)
  let P : Finset ℕ := (Finset.Icc 1 N).filter fun n => ∃ j : ℕ, (n : ℝ) = b ^ (j : ℝ)
  have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ) I := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hni hnj
    simp only [I, Finset.mem_filter] at hni hnj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hi2 : (n : ℝ) < b ^ ((i + 1 : ℕ) : ℝ) := hni.2.2
      have hj1 : b ^ ((j : ℝ) + 1 - α) < (n : ℝ) := hnj.2.1
      have hexp : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) + 1 - α := by
        have : (i + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
        push_cast; linarith
      have : b ^ ((i + 1 : ℕ) : ℝ) ≤ b ^ ((j : ℝ) + 1 - α) :=
        (Real.rpow_le_rpow_left_iff hb).mpr hexp
      linarith
    · have hj2 : (n : ℝ) < b ^ ((j + 1 : ℕ) : ℝ) := hnj.2.2
      have hi1 : b ^ ((i : ℝ) + 1 - α) < (n : ℝ) := hni.2.1
      have hexp : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) + 1 - α := by
        have : (j + 1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hlt
        push_cast; linarith
      have : b ^ ((j + 1 : ℕ) : ℝ) ≤ b ^ ((i : ℝ) + 1 - α) :=
        (Real.rpow_le_rpow_left_iff hb).mpr hexp
      linarith
  have hsub_union : (Finset.range (k + 1)).biUnion I ⊆ S := by
    rw [Finset.biUnion_subset]
    intro j _ n hn
    simp only [I, S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, (fracLog_lt_char h0 h1 hα0 hα1 hn.1.1).mpr (Or.inr ⟨j, hn.2⟩)⟩
  have hsup : S ⊆ P ∪ (Finset.range (k + 1)).biUnion I := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases (fracLog_lt_char h0 h1 hα0 hα1 hn.1.1).mp hn.2 with ⟨j, hj⟩ | ⟨j, hj1, hj2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, ⟨j, hj⟩⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr ?_, ?_⟩)
      · by_contra hge
        push Not at hge
        have hexp : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) + 1 - α := by
          have : (k + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hge
          push_cast; linarith
        have hle : b ^ ((k + 1 : ℕ) : ℝ) ≤ b ^ ((j : ℝ) + 1 - α) :=
          (Real.rpow_le_rpow_left_iff hb).mpr hexp
        have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.1.2
        linarith
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, hj1, hj2⟩
  have hP_card : P.card ≤ k + 1 := by
    have hP_sub : P ⊆ (Finset.range (k + 1)).image (fun j : ℕ => Nat.floor (b ^ (j : ℝ))) := by
      intro n hn
      simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at hn ⊢
      rcases hn.2 with ⟨j, hj⟩
      refine ⟨j, ?_, ?_⟩
      · by_contra hge
        have hge' : k + 1 ≤ j := Nat.le_of_not_lt hge
        have : b ^ ((k + 1 : ℕ) : ℝ) ≤ b ^ (j : ℝ) :=
          (Real.rpow_le_rpow_left_iff hb).mpr (by exact_mod_cast hge')
        have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.1.2
        linarith
      · rw [← hj, Nat.floor_natCast]
    exact (Finset.card_le_card hP_sub).trans (Finset.card_image_le.trans (by simp))
  have hIk_eq : I k = Finset.Ico (Nat.floor (b ^ ((k : ℝ) + 1 - α)) + 1) (N + 1) := by
    ext n
    simp only [I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨_, hnN⟩, hAn, _⟩
      have h1' : Nat.floor (b ^ ((k : ℝ) + 1 - α)) + 1 ≤ n := by
        by_contra h
        push Not at h
        have : (n : ℝ) ≤ (Nat.floor (b ^ ((k : ℝ) + 1 - α)) : ℝ) := by
          exact_mod_cast Nat.lt_succ_iff.mp h
        linarith [Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hb0 ((k : ℝ) + 1 - α)))]
      exact ⟨h1', Nat.lt_succ_of_le hnN⟩
    · rintro ⟨h1', h2'⟩
      have hn1 : 1 ≤ n := le_trans (Nat.succ_le_succ (Nat.zero_le _)) h1'
      have hnN : n ≤ N := Nat.lt_succ_iff.mp h2'
      have hAn : b ^ ((k : ℝ) + 1 - α) < (n : ℝ) := by
        have : (Nat.floor (b ^ ((k : ℝ) + 1 - α)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1'
        linarith [Nat.lt_floor_add_one (b ^ ((k : ℝ) + 1 - α))]
      have hnB : (n : ℝ) < b ^ ((k + 1 : ℕ) : ℝ) :=
        lt_of_le_of_lt (by exact_mod_cast hnN) hNk1
      exact ⟨⟨hn1, hnN⟩, hAn, hnB⟩
  have hbi : ((Finset.range (k + 1)).biUnion I).card =
      (∑ j ∈ Finset.range k, (I j).card) + (I k).card := by
    rw [Finset.card_biUnion (fun x hx y hy hxy => hdisj hx hy hxy)]
    exact Finset.sum_range_succ (fun j => (I j).card) k
  have hgeom := geom_block_sum (α := α) h0 h1 k
  have h_sum_bounds :
      U * (b ^ (k : ℝ) - 1) - (k : ℝ) ≤ ∑ j ∈ Finset.range k, ((I j).card : ℝ) ∧
      ∑ j ∈ Finset.range k, ((I j).card : ℝ) ≤ U * (b ^ (k : ℝ) - 1) + (k : ℝ) := by
    have hlow : ∀ j ∈ Finset.range k,
        (b ^ ((j + 1 : ℕ) : ℝ) - b ^ ((j : ℝ) + 1 - α)) - 1 ≤ ((I j).card : ℝ) := by
      intro j hj
      dsimp only [I]
      rw [full_block_eq_Ico hb (Finset.mem_range.mp hj) hNk]
      have hAB : b ^ ((j : ℝ) + 1 - α) ≤ b ^ ((j + 1 : ℕ) : ℝ) :=
        (Real.rpow_le_rpow_left_iff hb).mpr (by push_cast; linarith)
      exact (card_Ico_real (le_of_lt (Real.rpow_pos_of_pos hb0 _)) hAB).1
    have hup : ∀ j ∈ Finset.range k,
        ((I j).card : ℝ) ≤ (b ^ ((j + 1 : ℕ) : ℝ) - b ^ ((j : ℝ) + 1 - α)) + 1 := by
      intro j hj
      dsimp only [I]
      rw [full_block_eq_Ico hb (Finset.mem_range.mp hj) hNk]
      have hAB : b ^ ((j : ℝ) + 1 - α) ≤ b ^ ((j + 1 : ℕ) : ℝ) :=
        (Real.rpow_le_rpow_left_iff hb).mpr (by push_cast; linarith)
      exact (card_Ico_real (le_of_lt (Real.rpow_pos_of_pos hb0 _)) hAB).2
    constructor
    · calc U * (b ^ (k : ℝ) - 1) - (k : ℝ)
          = ∑ j ∈ Finset.range k, ((b ^ ((j + 1 : ℕ) : ℝ) - b ^ ((j : ℝ) + 1 - α)) - 1) := by
            rw [Finset.sum_sub_distrib, hgeom, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        _ ≤ ∑ j ∈ Finset.range k, ((I j).card : ℝ) := Finset.sum_le_sum hlow
    · calc ∑ j ∈ Finset.range k, ((I j).card : ℝ)
          ≤ ∑ j ∈ Finset.range k, ((b ^ ((j + 1 : ℕ) : ℝ) - b ^ ((j : ℝ) + 1 - α)) + 1) :=
            Finset.sum_le_sum hup
        _ = U * (b ^ (k : ℝ) - 1) + (k : ℝ) := by
            rw [Finset.sum_add_distrib, hgeom, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hC1 : ((Finset.range (k + 1)).biUnion I).card ≤ S.card := Finset.card_le_card hsub_union
  have hC2 : S.card ≤ P.card + ((Finset.range (k + 1)).biUnion I).card :=
    (Finset.card_le_card hsup).trans (Finset.card_union_le _ _)
  have hC1_r : ((∑ j ∈ Finset.range k, (I j).card : ℕ) : ℝ) + ((I k).card : ℝ) ≤ C := by
    dsimp only [C]
    exact_mod_cast (hbi ▸ hC1)
  have hC2_r : C ≤ (P.card : ℝ) + (((∑ j ∈ Finset.range k, (I j).card : ℕ) : ℝ) + ((I k).card : ℝ)) := by
    dsimp only [C]
    exact_mod_cast (hbi ▸ hC2)
  have hP_r : (P.card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hP_card
  have hIk_r : ((I k).card : ℝ) = topCard := by rw [hIk_eq]
  push_cast at hC1_r hC2_r
  rw [hIk_r] at hC1_r hC2_r
  constructor <;> linarith [h_sum_bounds.1, h_sum_bounds.2]

private lemma global_empCDF_bounds {μ α : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) {N : ℕ} (hN : 1 ≤ N) :
    let b := μ⁻¹
    let k := Nat.floor (Real.log (N : ℝ) / Real.log b)
    let L := (μ ^ (-α) - 1) / (μ ^ (-1 : ℝ) - 1)
    let U := (1 - μ ^ α) / (1 - μ)
    L - (2 * (k : ℝ) + U + 2) / b ^ (k : ℝ) ≤ empCDF μ α N ∧
      empCDF μ α N ≤ U + (2 * (k : ℝ) + U + 2) / b ^ (k : ℝ) := by
  intro b k L U
  have hb : 1 < b := base_gt_one h0 h1
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hbk_pos : 0 < b ^ (k : ℝ) := Real.rpow_pos_of_pos hb0 _
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hx0 : 0 ≤ Real.log (N : ℝ) / Real.log b :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hN)) (le_of_lt (Real.log_pos hb))
  have hNk : b ^ (k : ℝ) ≤ (N : ℝ) := (le_log_div_iff hb hN0).mp (Nat.floor_le hx0)
  have hNk1 : (N : ℝ) < b ^ ((k + 1 : ℕ) : ℝ) := by
    have := (log_div_lt_iff hb hN0).mp (Nat.lt_floor_add_one _)
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hU_pos : 0 ≤ U :=
    div_nonneg (sub_nonneg.mpr (Real.rpow_le_one (le_of_lt h0) (le_of_lt h1) (le_of_lt hα0)))
      (sub_nonneg.mpr (le_of_lt h1))
  have hL_rel : L = U * b ^ (α - 1) := L_eq_U h0 h1
  have hU_rel : U = 1 + (U - b ^ (1 - α)) * b⁻¹ := by
    have hU_b : U = (b - b ^ (1 - α)) / (b - 1) := U_eq_b h0 h1
    have hb_ne : b - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hb)
    have hb0_ne : b ≠ 0 := ne_of_gt hb0
    rw [hU_b]
    field_simp [hb_ne, hb0_ne]
    ring
  have hslope_neg : U - b ^ (1 - α) ≤ 0 := by
    have hU_b : U = (b - b ^ (1 - α)) / (b - 1) := U_eq_b h0 h1
    have hb_ne : b - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hb)
    have h2a : b ^ (2 - α) = b * b ^ (1 - α) := by
      conv_rhs => lhs; rw [← Real.rpow_one b]
      rw [← Real.rpow_add hb0]; ring_nf
    have hU_lt : U - b ^ (1 - α) = (b - b ^ (2 - α)) / (b - 1) := by
      rw [hU_b, h2a]
      field_simp [hb_ne]
      ring
    rw [hU_lt]
    apply div_nonpos_of_nonpos_of_nonneg
    · have : b ≤ b ^ (2 - α) := by
        conv_lhs => rw [← Real.rpow_one b]
        exact (Real.rpow_le_rpow_left_iff hb).mpr (by linarith)
      linarith
    · linarith
  have hcb := count_bounds h0 h1 hα0 hα1 hN
  dsimp only at hcb
  set topCard := ((Finset.Ico (Nat.floor (b ^ ((k : ℝ) + 1 - α)) + 1) (N + 1)).card : ℝ)
  set C := (((Finset.Icc 1 N).filter fun n => fracLog μ n < α).card : ℝ)
  have hemp : empCDF μ α N = C / (N : ℝ) := rfl
  rw [hemp]
  rcases le_or_gt (N : ℝ) (b ^ ((k : ℝ) + 1 - α)) with hle | hgt
  · have htop0 : topCard = 0 := by
      have hle_nat : N + 1 ≤ Nat.floor (b ^ ((k : ℝ) + 1 - α)) + 1 := by
        have : N ≤ Nat.floor (b ^ ((k : ℝ) + 1 - α)) := by
          rw [Nat.le_floor_iff (le_of_lt (Real.rpow_pos_of_pos hb0 _))]
          exact hle
        omega
      simp [topCard, Nat.card_Ico, Nat.sub_eq_zero_of_le hle_nat]
    have hC_low : U * b ^ (k : ℝ) - (2 * (k : ℝ) + U + 2) ≤ C := by
      have := hcb.1
      rw [htop0] at this
      linarith
    have hC_up : C ≤ U * b ^ (k : ℝ) + (2 * (k : ℝ) + U + 2) := by
      have := hcb.2
      rw [htop0] at this
      linarith
    constructor
    · have h1' : L ≤ U * (b ^ (k : ℝ) / (N : ℝ)) := by
        rw [hL_rel]
        apply mul_le_mul_of_nonneg_left _ hU_pos
        rw [le_div_iff₀ hN0]
        calc b ^ (α - 1) * (N : ℝ) ≤ b ^ (α - 1) * b ^ ((k : ℝ) + 1 - α) :=
              mul_le_mul_of_nonneg_left hle (le_of_lt (Real.rpow_pos_of_pos hb0 _))
          _ = b ^ (k : ℝ) := by rw [← Real.rpow_add hb0]; ring_nf
      have h2' : (2 * (k : ℝ) + U + 2) / (N : ℝ) ≤ (2 * (k : ℝ) + U + 2) / b ^ (k : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hbk_pos hNk
      have h3' : U * (b ^ (k : ℝ) / (N : ℝ)) - (2 * (k : ℝ) + U + 2) / (N : ℝ) ≤ C / (N : ℝ) := by
        rw [mul_div_assoc', ← sub_div]
        exact div_le_div_of_nonneg_right hC_low (le_of_lt hN0)
      linarith
    · have h1' : U * (b ^ (k : ℝ) / (N : ℝ)) ≤ U := by
        apply mul_le_of_le_one_right hU_pos
        exact (div_le_one hN0).mpr hNk
      have h2' : (2 * (k : ℝ) + U + 2) / (N : ℝ) ≤ (2 * (k : ℝ) + U + 2) / b ^ (k : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hbk_pos hNk
      have h3' : C / (N : ℝ) ≤ U * (b ^ (k : ℝ) / (N : ℝ)) + (2 * (k : ℝ) + U + 2) / (N : ℝ) := by
        rw [mul_div_assoc', ← add_div]
        exact div_le_div_of_nonneg_right hC_up (le_of_lt hN0)
      linarith
  · have htop_bounds :
        (N : ℝ) - b ^ ((k : ℝ) + 1 - α) - 1 ≤ topCard ∧
          topCard ≤ (N : ℝ) - b ^ ((k : ℝ) + 1 - α) + 1 := by
      dsimp only [topCard]
      rw [Nat.card_Ico]
      have hf1 : b ^ ((k : ℝ) + 1 - α) < (Nat.floor (b ^ ((k : ℝ) + 1 - α)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hf2 : (Nat.floor (b ^ ((k : ℝ) + 1 - α)) : ℝ) ≤ b ^ ((k : ℝ) + 1 - α) :=
        Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hb0 _))
      rcases le_or_gt (Nat.floor (b ^ ((k : ℝ) + 1 - α)) + 1) (N + 1) with hle' | hlt'
      · have hcast : ((N + 1 - (Nat.floor (b ^ ((k : ℝ) + 1 - α)) + 1) : ℕ) : ℝ) =
            (N : ℝ) - (Nat.floor (b ^ ((k : ℝ) + 1 - α)) : ℝ) := by
          rw [Nat.cast_sub hle']; push_cast; ring
        rw [hcast]
        constructor <;> linarith
      · have hsub0 : N + 1 - (Nat.floor (b ^ ((k : ℝ) + 1 - α)) + 1) = 0 :=
          Nat.sub_eq_zero_of_le (le_of_lt hlt')
        rw [hsub0, Nat.cast_zero]
        have hlt_r : (N : ℝ) + 1 < (Nat.floor (b ^ ((k : ℝ) + 1 - α)) : ℝ) + 1 := by exact_mod_cast hlt'
        constructor <;> linarith
    have hbk_split : b ^ ((k : ℝ) + 1 - α) = b ^ (1 - α) * b ^ (k : ℝ) := by
      rw [← Real.rpow_add hb0]; ring_nf
    have hC_low : (N : ℝ) + (U - b ^ (1 - α)) * b ^ (k : ℝ) - (2 * (k : ℝ) + U + 2) ≤ C := by
      linarith [hcb.1, htop_bounds.1]
    have hC_up : C ≤ (N : ℝ) + (U - b ^ (1 - α)) * b ^ (k : ℝ) + (2 * (k : ℝ) + U + 2) := by
      linarith [hcb.2, htop_bounds.2]
    have hx_low : b⁻¹ ≤ b ^ (k : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN0]
      have hNk1' : (N : ℝ) ≤ b * b ^ (k : ℝ) := by
        have : b ^ ((k + 1 : ℕ) : ℝ) = b * b ^ (k : ℝ) := by
          have : ((k + 1 : ℕ) : ℝ) = 1 + (k : ℝ) := by push_cast; ring
          rw [this, Real.rpow_add hb0, Real.rpow_one]
        linarith
      calc b⁻¹ * (N : ℝ) ≤ b⁻¹ * (b * b ^ (k : ℝ)) := mul_le_mul_of_nonneg_left hNk1' (by positivity)
        _ = b ^ (k : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hb0), one_mul]
    have hx_up : b ^ (k : ℝ) / (N : ℝ) ≤ b ^ (α - 1) := by
      rw [div_le_iff₀ hN0]
      calc b ^ (k : ℝ) = b ^ (α - 1) * b ^ ((k : ℝ) + 1 - α) := by
            rw [← Real.rpow_add hb0]; ring_nf
        _ ≤ b ^ (α - 1) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left (le_of_lt hgt) (le_of_lt (Real.rpow_pos_of_pos hb0 _))
    have hlin_low : L ≤ 1 + (U - b ^ (1 - α)) * (b ^ (k : ℝ) / (N : ℝ)) := by
      have : 1 + (U - b ^ (1 - α)) * b ^ (α - 1) = L := by
        rw [hL_rel, sub_mul]
        have hba : b ^ (1 - α) * b ^ (α - 1) = 1 := by
          rw [← Real.rpow_add hb0]; ring_nf; exact Real.rpow_zero b
        rw [hba]
        ring
      rw [← this]
      linarith [mul_le_mul_of_nonpos_left hx_up hslope_neg]
    have hlin_up : 1 + (U - b ^ (1 - α)) * (b ^ (k : ℝ) / (N : ℝ)) ≤ U := by
      conv_rhs => rw [hU_rel]
      linarith [mul_le_mul_of_nonpos_left hx_low hslope_neg]
    have h2' : (2 * (k : ℝ) + U + 2) / (N : ℝ) ≤ (2 * (k : ℝ) + U + 2) / b ^ (k : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hbk_pos hNk
    constructor
    · have h3' : 1 + (U - b ^ (1 - α)) * (b ^ (k : ℝ) / (N : ℝ)) -
          (2 * (k : ℝ) + U + 2) / (N : ℝ) ≤ C / (N : ℝ) := by
        have hdiv : ((N : ℝ) + (U - b ^ (1 - α)) * b ^ (k : ℝ) -
            (2 * (k : ℝ) + U + 2)) / (N : ℝ) ≤ C / (N : ℝ) :=
          div_le_div_of_nonneg_right hC_low (le_of_lt hN0)
        have heq : ((N : ℝ) + (U - b ^ (1 - α)) * b ^ (k : ℝ) - (2 * (k : ℝ) + U + 2)) / (N : ℝ) =
            1 + (U - b ^ (1 - α)) * (b ^ (k : ℝ) / (N : ℝ)) - (2 * (k : ℝ) + U + 2) / (N : ℝ) := by
          field_simp [ne_of_gt hN0]
        linarith
      linarith
    · have h3' : C / (N : ℝ) ≤ 1 + (U - b ^ (1 - α)) * (b ^ (k : ℝ) / (N : ℝ)) +
          (2 * (k : ℝ) + U + 2) / (N : ℝ) := by
        have hdiv : C / (N : ℝ) ≤ ((N : ℝ) + (U - b ^ (1 - α)) * b ^ (k : ℝ) +
            (2 * (k : ℝ) + U + 2)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hC_up (le_of_lt hN0)
        have heq : ((N : ℝ) + (U - b ^ (1 - α)) * b ^ (k : ℝ) + (2 * (k : ℝ) + U + 2)) / (N : ℝ) =
            1 + (U - b ^ (1 - α)) * (b ^ (k : ℝ) / (N : ℝ)) + (2 * (k : ℝ) + U + 2) / (N : ℝ) := by
          field_simp [ne_of_gt hN0]
        linarith
      linarith

private lemma err_tendsto_zero {b c : ℝ} (hb : 1 < b) :
    Tendsto (fun k : ℕ => (2 * (k : ℝ) + c) / b ^ (k : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) / b ^ (k : ℝ)) atTop (nhds 0) := by
    simpa [Real.rpow_natCast] using tendsto_pow_const_div_const_pow_of_one_lt 1 hb
  have h2 : Tendsto (fun k : ℕ => c / b ^ (k : ℝ)) atTop (nhds 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb)).congr
      (fun k => by rw [Real.rpow_natCast])
  have h3 : (fun k : ℕ => (2 * (k : ℝ) + c) / b ^ (k : ℝ)) =
      fun k : ℕ => 2 * ((k : ℝ) / b ^ (k : ℝ)) + c / b ^ (k : ℝ) := by
    ext k; ring
  rw [h3]
  simpa using (tendsto_const_nhds.mul h1).add h2

private lemma empCDF_bdd_below (μ α : ℝ) :
    IsBoundedUnder (· ≥ ·) atTop (fun N => empCDF μ α N) := by
  refine ⟨0, eventually_atTop.mpr ⟨0, fun N _ => ?_⟩⟩
  change 0 ≤ empCDF μ α N
  dsimp only [empCDF]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma empCDF_bdd_above (μ α : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun N => empCDF μ α N) := by
  refine ⟨1, eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
  have hcard : ((Finset.Icc 1 N).filter fun n => fracLog μ n < α).card ≤ N := by
    calc _ ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      _ = N := by simp [Nat.card_Icc]
  change empCDF μ α N ≤ 1
  dsimp only [empCDF]
  rw [div_le_one (by exact_mod_cast hN)]
  exact_mod_cast hcard

private lemma liminf_empCDF {μ α : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.liminf (fun N : ℕ => empCDF μ α N) atTop =
      (μ ^ (-α) - 1) / (μ ^ (-1 : ℝ) - 1) := by
  set b := μ⁻¹
  set L := (μ ^ (-α) - 1) / (μ ^ (-1 : ℝ) - 1)
  set U := (1 - μ ^ α) / (1 - μ)
  have hb : 1 < b := base_gt_one h0 h1
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hU_pos : 0 ≤ U :=
    div_nonneg (sub_nonneg.mpr (Real.rpow_le_one (le_of_lt h0) (le_of_lt h1) (le_of_lt hα0)))
      (sub_nonneg.mpr (le_of_lt h1))
  have h_ge : L ≤ Filter.liminf (fun N : ℕ => empCDF μ α N) atTop := by
    apply le_of_forall_lt
    intro y hy
    let y' := (y + L) / 2
    have hy' : 0 < L - y' := by dsimp only [y']; linarith
    have hyy' : y < y' := by dsimp only [y']; linarith
    have herr : Tendsto (fun k : ℕ => (2 * (k : ℝ) + U + 2) / b ^ (k : ℝ)) atTop (nhds 0) :=
      (err_tendsto_zero (c := U + 2) hb).congr (fun k => by rw [Real.rpow_natCast]; ring)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (herr.eventually (Metric.ball_mem_nhds 0 hy'))
    have h_mono : Tendsto (fun N : ℕ => Real.log (N : ℝ) / Real.log b) atTop atTop :=
      Tendsto.atTop_div_const (Real.log_pos hb) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (h_mono.eventually_ge_atTop (K : ℝ))
    have h_ev : ∀ᶠ N in atTop, y' ≤ empCDF μ α N := by
      refine eventually_atTop.mpr ⟨max 1 N0, fun N hN => ?_⟩
      have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
      have hNK : (K : ℝ) ≤ Real.log (N : ℝ) / Real.log b := hN0 N (le_trans (le_max_right _ _) hN)
      set k := Nat.floor (Real.log (N : ℝ) / Real.log b)
      have hkK : K ≤ k := Nat.le_floor hNK
      have hball := hK k hkK
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) (le_of_lt (Real.rpow_pos_of_pos hb0 _)))] at hball
      have hgb := global_empCDF_bounds h0 h1 hα0 hα1 hN1
      linarith [hgb.1]
    have hbdd_set : BddAbove {a | ∀ᶠ N in atTop, a ≤ empCDF μ α N} := by
      refine ⟨1, fun a ha => ?_⟩
      obtain ⟨N, hN1, haN⟩ := (eventually_ge_atTop 1 |>.and ha).exists
      have hcard : ((Finset.Icc 1 N).filter fun n => fracLog μ n < α).card ≤ N := by
        calc _ ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
          _ = N := by simp [Nat.card_Icc]
      have hle1 : empCDF μ α N ≤ 1 := by
        dsimp only [empCDF]
        rw [div_le_one (by exact_mod_cast hN1)]
        exact_mod_cast hcard
      exact le_trans haN hle1
    exact lt_of_lt_of_le hyy' (le_csSup hbdd_set h_ev)
  let M : ℕ → ℕ := fun k => Nat.floor (b ^ ((k : ℝ) + 1 - α))
  have hM_top : Tendsto M atTop atTop := by
    refine tendsto_nat_floor_atTop.comp ?_
    have : (fun k : ℕ => b ^ ((k : ℝ) + 1 - α)) = fun k => b ^ (1 - α) * b ^ k := by
      ext k; rw [← Real.rpow_natCast b k, ← Real.rpow_add hb0]; ring_nf
    rw [this]
    exact Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hb0 _) (tendsto_pow_atTop_atTop_of_one_lt hb)
  have hM_lim : Tendsto (fun k => empCDF μ α (M k)) atTop (nhds L) := by
    have hL_rel : L = U * b ^ (α - 1) := L_eq_U h0 h1
    have herr : Tendsto (fun k : ℕ => (2 * (k : ℝ) + U + 2) / b ^ (k : ℝ)) atTop (nhds 0) :=
      (err_tendsto_zero (c := U + 2) hb).congr (fun k => by rw [Real.rpow_natCast]; ring)
    have hratio : Tendsto (fun k : ℕ => U * (b ^ (k : ℝ) / (M k : ℝ))) atTop (nhds L) := by
      rw [hL_rel]
      apply Tendsto.const_mul U
      have h_inv_ratio : Tendsto (fun k : ℕ => (M k : ℝ) / b ^ (k : ℝ)) atTop (nhds (b ^ (1 - α))) := by
        have h1' : Tendsto (fun k : ℕ => b ^ (1 - α) - 1 / b ^ (k : ℝ)) atTop (nhds (b ^ (1 - α))) := by
          have hd : Tendsto (fun k : ℕ => 1 / b ^ (k : ℝ)) atTop (nhds 0) :=
            (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb)).congr
              (fun k => by rw [Real.rpow_natCast])
          simpa using tendsto_const_nhds.sub hd
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1' tendsto_const_nhds ?_ ?_
        · filter_upwards with k
          have hbk0 : 0 < b ^ (k : ℝ) := Real.rpow_pos_of_pos hb0 _
          have hle : b ^ ((k : ℝ) + 1 - α) - 1 < (M k : ℝ) := by
            have := Nat.lt_floor_add_one (b ^ ((k : ℝ) + 1 - α))
            linarith
          have hsplit : b ^ ((k : ℝ) + 1 - α) = b ^ (1 - α) * b ^ (k : ℝ) := by
            rw [← Real.rpow_add hb0]; ring_nf
          have hdiv := div_le_div_of_nonneg_right (le_of_lt hle) (le_of_lt hbk0)
          rw [sub_div, hsplit, mul_div_cancel_right₀ _ (ne_of_gt hbk0)] at hdiv
          exact hdiv
        · filter_upwards with k
          have hbk0 : 0 < b ^ (k : ℝ) := Real.rpow_pos_of_pos hb0 _
          have hle : (M k : ℝ) ≤ b ^ ((k : ℝ) + 1 - α) :=
            Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hb0 _))
          have hsplit : b ^ ((k : ℝ) + 1 - α) = b ^ (1 - α) * b ^ (k : ℝ) := by
            rw [← Real.rpow_add hb0]; ring_nf
          rw [div_le_iff₀ hbk0, ← hsplit]
          exact hle
      have h_inv := h_inv_ratio.inv₀ (ne_of_gt (Real.rpow_pos_of_pos hb0 _))
      have heq_exp : (b ^ (1 - α))⁻¹ = b ^ (α - 1) := by
        rw [← Real.rpow_neg (le_of_lt hb0)]; ring_nf
      rw [heq_exp] at h_inv
      exact h_inv.congr (fun k => by rw [inv_div])
    have h1m_pos : 0 < b ^ (1 - α) - 1 := by
      apply sub_pos.mpr
      conv_lhs => rw [← Real.rpow_zero b]
      exact Real.rpow_lt_rpow_of_exponent_lt hb (by linarith)
    obtain ⟨K0, hK0⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop (1 / (b ^ (1 - α) - 1) + 1))
    have hMk_props : ∀ k ≥ max 1 K0, 1 ≤ M k ∧ b ^ (k : ℝ) ≤ (M k : ℝ) ∧
        Nat.floor (Real.log (M k : ℝ) / Real.log b) = k := by
      intro k hk
      have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
      have hkK0 : K0 ≤ k := le_trans (le_max_right _ _) hk
      have hbk_ge : 1 / (b ^ (1 - α) - 1) + 1 ≤ b ^ k := hK0 k hkK0
      have hbk_le_Mk : b ^ (k : ℝ) ≤ (M k : ℝ) := by
        have hdiff : 1 ≤ (b ^ (1 - α) - 1) * b ^ (k : ℝ) := by
          rw [Real.rpow_natCast]
          have := mul_le_mul_of_nonneg_left hbk_ge (le_of_lt h1m_pos)
          rw [mul_add, mul_div_cancel₀ _ (ne_of_gt h1m_pos)] at this
          linarith
        have hsplit : b ^ ((k : ℝ) + 1 - α) = b ^ (1 - α) * b ^ (k : ℝ) := by
          rw [← Real.rpow_add hb0]; ring_nf
        have hfl : b ^ ((k : ℝ) + 1 - α) - 1 < (M k : ℝ) := by
          have := Nat.lt_floor_add_one (b ^ ((k : ℝ) + 1 - α))
          linarith
        linarith
      have hMk1 : 1 ≤ M k := by
        have : (1 : ℝ) ≤ (M k : ℝ) := le_trans (Real.one_le_rpow (le_of_lt hb) (Nat.cast_nonneg k)) hbk_le_Mk
        exact_mod_cast this
      have hM0 : (0 : ℝ) < (M k : ℝ) := by exact_mod_cast hMk1
      have hk_floor : Nat.floor (Real.log (M k : ℝ) / Real.log b) = k := by
        rw [Nat.floor_eq_iff]
        · constructor
          · exact (le_log_div_iff hb hM0).mpr hbk_le_Mk
          · rw [log_div_lt_iff hb hM0]
            exact lt_of_le_of_lt (Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hb0 _)))
              (Real.rpow_lt_rpow_of_exponent_lt hb (by linarith))
        · exact div_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ (M k : ℝ) from by exact_mod_cast hMk1))
            (le_of_lt (Real.log_pos hb))
      exact ⟨hMk1, hbk_le_Mk, hk_floor⟩
    have hlow_seq : ∀ᶠ (k : ℕ) in atTop, L - (2 * (k : ℝ) + U + 2) / b ^ (k : ℝ) ≤ empCDF μ α (M k) := by
      filter_upwards [eventually_ge_atTop (max 1 K0)] with k hk
      obtain ⟨hMk1, _, hk_floor⟩ := hMk_props k hk
      have hgb := global_empCDF_bounds h0 h1 hα0 hα1 hMk1
      dsimp only at hgb
      rw [hk_floor] at hgb
      exact hgb.1
    have hup_seq : ∀ᶠ (k : ℕ) in atTop, empCDF μ α (M k) ≤
        U * (b ^ (k : ℝ) / (M k : ℝ)) + (2 * (k : ℝ) + U + 2) / b ^ (k : ℝ) := by
      filter_upwards [eventually_ge_atTop (max 1 K0)] with k hk
      obtain ⟨hMk1, hbk_le, hk_floor⟩ := hMk_props k hk
      have hM0 : (0 : ℝ) < (M k : ℝ) := by exact_mod_cast hMk1
      have hcb := count_bounds h0 h1 hα0 hα1 hMk1
      dsimp only at hcb
      rw [hk_floor] at hcb
      have htop0 : ((Finset.Ico (Nat.floor (b ^ ((k : ℝ) + 1 - α)) + 1) (M k + 1)).card : ℝ) = 0 := by
        simp [M]
      have hC_up : (((Finset.Icc 1 (M k)).filter fun n => fracLog μ n < α).card : ℝ) ≤
          U * b ^ (k : ℝ) + (2 * (k : ℝ) + U + 2) := by
        have := hcb.2
        rw [htop0] at this
        linarith
      have hdiv_err : (2 * (k : ℝ) + U + 2) / (M k : ℝ) ≤ (2 * (k : ℝ) + U + 2) / b ^ (k : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hb0 _) hbk_le
      have hemp_up : empCDF μ α (M k) ≤ U * (b ^ (k : ℝ) / (M k : ℝ)) + (2 * (k : ℝ) + U + 2) / (M k : ℝ) := by
        dsimp only [empCDF]
        rw [mul_div_assoc', ← add_div]
        exact div_le_div_of_nonneg_right hC_up (le_of_lt hM0)
      linarith
    have h_low_lim : Tendsto (fun k : ℕ => L - (2 * (k : ℝ) + U + 2) / b ^ (k : ℝ)) atTop (nhds L) := by
      simpa using tendsto_const_nhds.sub (err_tendsto_zero (c := U + 2) hb |>.congr (fun k => by rw [Real.rpow_natCast]; ring))
    have h_up_lim : Tendsto (fun k : ℕ => U * (b ^ (k : ℝ) / (M k : ℝ)) + (2 * (k : ℝ) + U + 2) / b ^ (k : ℝ))
        atTop (nhds L) := by
      simpa using hratio.add (err_tendsto_zero (c := U + 2) hb |>.congr (fun k => by rw [Real.rpow_natCast]; ring))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low_lim h_up_lim hlow_seq hup_seq
  have h_le : Filter.liminf (fun N : ℕ => empCDF μ α N) atTop ≤ L := by
    apply le_of_forall_gt
    intro y hy
    let y' := (L + y) / 2
    have hy' : L < y' := by dsimp only [y']; linarith
    have hyy' : y' < y := by dsimp only [y']; linarith
    have hfreq : ∃ᶠ N in atTop, empCDF μ α N ≤ y' := by
      rw [frequently_atTop]
      intro N0
      obtain ⟨K2, hK2⟩ := eventually_atTop.mp (hM_lim.eventually (gt_mem_nhds hy'))
      obtain ⟨K3, hK3⟩ := eventually_atTop.mp (hM_top.eventually_ge_atTop N0)
      exact ⟨M (max K2 K3), hK3 _ (le_max_right _ _), le_of_lt (hK2 _ (le_max_left _ _))⟩
    exact lt_of_le_of_lt (liminf_le_of_frequently_le hfreq (empCDF_bdd_below μ α)) hyy'
  exact le_antisymm h_le h_ge

open Classical in
private lemma limsup_empCDF {μ α : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.limsup (fun N : ℕ => empCDF μ α N) atTop =
      (1 - μ ^ α) / (1 - μ) := by
  set b := μ⁻¹
  set U := (1 - μ ^ α) / (1 - μ)
  have hb : 1 < b := base_gt_one h0 h1
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hU_pos : 0 ≤ U :=
    div_nonneg (sub_nonneg.mpr (Real.rpow_le_one (le_of_lt h0) (le_of_lt h1) (le_of_lt hα0)))
      (sub_nonneg.mpr (le_of_lt h1))
  have h_le : Filter.limsup (fun N : ℕ => empCDF μ α N) atTop ≤ U := by
    apply le_of_forall_gt
    intro y hy
    let y' := (U + y) / 2
    have hy' : 0 < y' - U := by dsimp only [y']; linarith
    have hyy' : y' < y := by dsimp only [y']; linarith
    have herr : Tendsto (fun k : ℕ => (2 * (k : ℝ) + U + 2) / b ^ (k : ℝ)) atTop (nhds 0) :=
      (err_tendsto_zero (c := U + 2) hb).congr (fun k => by rw [Real.rpow_natCast]; ring)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (herr.eventually (Metric.ball_mem_nhds 0 hy'))
    have h_mono : Tendsto (fun N : ℕ => Real.log (N : ℝ) / Real.log b) atTop atTop :=
      Tendsto.atTop_div_const (Real.log_pos hb) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (h_mono.eventually_ge_atTop (K : ℝ))
    have h_ev : ∀ᶠ N in atTop, empCDF μ α N ≤ y' := by
      refine eventually_atTop.mpr ⟨max 1 N0, fun N hN => ?_⟩
      have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
      have hNK : (K : ℝ) ≤ Real.log (N : ℝ) / Real.log b := hN0 N (le_trans (le_max_right _ _) hN)
      set k := Nat.floor (Real.log (N : ℝ) / Real.log b)
      have hkK : K ≤ k := Nat.le_floor hNK
      have hball := hK k hkK
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) (le_of_lt (Real.rpow_pos_of_pos hb0 _)))] at hball
      have hgb := global_empCDF_bounds h0 h1 hα0 hα1 hN1
      linarith [hgb.2]
    have hbdd_set : BddBelow {a | ∀ᶠ N in atTop, empCDF μ α N ≤ a} := by
      refine ⟨0, fun a ha => ?_⟩
      obtain ⟨N, hN⟩ := ha.exists
      exact le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hN
    exact lt_of_le_of_lt (csInf_le hbdd_set h_ev) hyy'
  let M' : ℕ → ℕ := fun k => Nat.floor (b ^ (k : ℝ))
  have hM'_top : Tendsto M' atTop atTop := by
    refine tendsto_nat_floor_atTop.comp ?_
    exact (tendsto_pow_atTop_atTop_of_one_lt hb).congr (fun k => by rw [Real.rpow_natCast])
  have hM'_lim : Tendsto (fun k => empCDF μ α (M' k)) atTop (nhds U) := by
    have hratio : Tendsto (fun k : ℕ => b ^ (k : ℝ) / (M' k : ℝ)) atTop (nhds 1) := by
      have h_inv_ratio : Tendsto (fun k : ℕ => (M' k : ℝ) / b ^ (k : ℝ)) atTop (nhds 1) := by
        have h1' : Tendsto (fun k : ℕ => 1 - 1 / b ^ (k : ℝ)) atTop (nhds 1) := by
          have hd : Tendsto (fun k : ℕ => 1 / b ^ (k : ℝ)) atTop (nhds 0) :=
            (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb)).congr
              (fun k => by rw [Real.rpow_natCast])
          simpa using tendsto_const_nhds.sub hd
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1' tendsto_const_nhds ?_ ?_
        · filter_upwards with k
          have hbk0 : 0 < b ^ (k : ℝ) := Real.rpow_pos_of_pos hb0 _
          have hle : b ^ (k : ℝ) - 1 < (M' k : ℝ) := by
            have := Nat.lt_floor_add_one (b ^ (k : ℝ))
            linarith
          have hdiv := div_le_div_of_nonneg_right (le_of_lt hle) (le_of_lt hbk0)
          rwa [sub_div, div_self (ne_of_gt hbk0)] at hdiv
        · filter_upwards with k
          have hbk0 : 0 < b ^ (k : ℝ) := Real.rpow_pos_of_pos hb0 _
          exact (div_le_one hbk0).mpr (Nat.floor_le (le_of_lt hbk0))
      simpa using (h_inv_ratio.inv₀ one_ne_zero).congr (fun k => by rw [inv_div, Real.rpow_natCast])
    obtain ⟨K1, hK1⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop
        (max (2 / (1 - b⁻¹) + 2) (1 / (1 - b ^ (-α)) + 1)))
    have hlow_seq : ∀ᶠ (k : ℕ) in atTop,
        U * (b ^ (k : ℝ) / (M' k : ℝ)) - (2 * (k : ℝ) + U + 4) / (M' k : ℝ) ≤
          empCDF μ α (M' k) := by
      filter_upwards [eventually_ge_atTop (max 2 K1)] with k hk
      have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
      have hkK1 : K1 ≤ k := le_trans (le_max_right _ _) hk
      have hbk_ge : 2 / (1 - b⁻¹) + 2 ≤ b ^ k := le_trans (le_max_left _ _) (hK1 k hkK1)
      have hbk_ge2 : 1 / (1 - b ^ (-α)) + 1 ≤ b ^ k := le_trans (le_max_right _ _) (hK1 k hkK1)
      have hbk_le : b ^ ((k - 1 : ℕ) : ℝ) + 1 ≤ (M' k : ℝ) := by
        have hstep : b ^ ((k - 1 : ℕ) : ℝ) = b⁻¹ * b ^ k := by
          rw [← Real.rpow_natCast b k]
          have : ((k - 1 : ℕ) : ℝ) = -1 + (k : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
          rw [this, Real.rpow_add hb0, Real.rpow_neg_one]
        have h1m : 0 < 1 - b⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
        have hdiff_ge : 2 ≤ (1 - b⁻¹) * b ^ k := by
          have := mul_le_mul_of_nonneg_left hbk_ge (le_of_lt h1m)
          rw [mul_add, mul_div_cancel₀ _ (ne_of_gt h1m)] at this
          linarith [inv_lt_one_of_one_lt₀ hb]
        have hbk_lt : b ^ k - 1 < (M' k : ℝ) := by
          rw [← Real.rpow_natCast b k]
          have := Nat.lt_floor_add_one (b ^ (k : ℝ))
          linarith
        linarith
      have hMk1 : 1 ≤ M' k := by
        have : (1 : ℝ) ≤ (M' k : ℝ) := by
          have := Real.one_le_rpow (le_of_lt hb) (Nat.cast_nonneg (k - 1))
          linarith
        exact_mod_cast this
      have hM0 : (0 : ℝ) < (M' k : ℝ) := by exact_mod_cast hMk1
      let S := (Finset.Icc 1 (M' k)).filter fun n => fracLog μ n < α
      let I_full : ℕ → Finset ℕ := fun j =>
        Finset.Ico (Nat.floor (b ^ ((j : ℝ) + 1 - α)) + 1)
          (Nat.ceil (b ^ ((j + 1 : ℕ) : ℝ)))
      let I_top := Finset.Ico (Nat.floor (b ^ ((k : ℝ) - α)) + 1) (M' k)
      have hsub_full : ∀ j ∈ Finset.range (k - 1), I_full j ⊆ S := by
        intro j hj n hn
        simp only [I_full, Finset.mem_Ico] at hn
        have hj' : j < k - 1 := Finset.mem_range.mp hj
        have hB_le : b ^ ((j + 1 : ℕ) : ℝ) ≤ (M' k : ℝ) := by
          have h1' : ((j + 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : j + 1 ≤ k - 1)
          exact ((Real.rpow_le_rpow_left_iff hb).mpr h1').trans (by linarith)
        have hn1 : 1 ≤ n := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hn.1
        have hnM : n ≤ M' k := le_trans (le_of_lt hn.2) (Nat.ceil_le.mpr hB_le)
        have hAn : b ^ ((j : ℝ) + 1 - α) < (n : ℝ) := by
          have : (Nat.floor (b ^ ((j : ℝ) + 1 - α)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
          linarith [Nat.lt_floor_add_one (b ^ ((j : ℝ) + 1 - α))]
        have hnB : (n : ℝ) < b ^ ((j + 1 : ℕ) : ℝ) := by
          by_contra h
          push Not at h
          exact absurd (Nat.ceil_le.mpr h) (not_le_of_gt hn.2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnM⟩,
          (fracLog_lt_char h0 h1 hα0 hα1 hn1).mpr (Or.inr ⟨j, hAn, hnB⟩)⟩
      have hsub_top : I_top ⊆ S := by
        intro n hn
        simp only [I_top, Finset.mem_Ico] at hn
        have hn1 : 1 ≤ n := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hn.1
        have hnM : n ≤ M' k := le_of_lt hn.2
        have hAn : b ^ (((k - 1 : ℕ) : ℝ) + 1 - α) < (n : ℝ) := by
          have hexp : ((k - 1 : ℕ) : ℝ) + 1 - α = (k : ℝ) - α := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
          rw [hexp]
          have : (Nat.floor (b ^ ((k : ℝ) - α)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
          linarith [Nat.lt_floor_add_one (b ^ ((k : ℝ) - α))]
        have hnB : (n : ℝ) < b ^ (((k - 1) + 1 : ℕ) : ℝ) := by
          have hkk : (k - 1) + 1 = k := by omega
          rw [hkk]
          have hlt_M : (n : ℝ) < (M' k : ℝ) := by exact_mod_cast hn.2
          exact lt_of_lt_of_le hlt_M (Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hb0 _)))
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnM⟩,
          (fracLog_lt_char h0 h1 hα0 hα1 hn1).mpr (Or.inr ⟨k - 1, hAn, hnB⟩)⟩
      have hdisj_full : Set.PairwiseDisjoint (Finset.range (k - 1) : Set ℕ) I_full := by
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro n hni hnj
        simp only [I_full, Finset.mem_Ico] at hni hnj
        have hbi : ∀ {m : ℕ}, n ∈ I_full m →
            b ^ ((m : ℝ) + 1 - α) < (n : ℝ) ∧ (n : ℝ) < b ^ ((m + 1 : ℕ) : ℝ) := by
          intro m hm
          simp only [I_full, Finset.mem_Ico] at hm
          refine ⟨?_, ?_⟩
          · have : (Nat.floor (b ^ ((m : ℝ) + 1 - α)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hm.1
            linarith [Nat.lt_floor_add_one (b ^ ((m : ℝ) + 1 - α))]
          · by_contra h
            push Not at h
            exact absurd (Nat.ceil_le.mpr h) (not_le_of_gt hm.2)
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · have hi := (hbi (Finset.mem_Ico.mpr hni)).2
          have hj := (hbi (Finset.mem_Ico.mpr hnj)).1
          have hij' : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
          have : b ^ ((i + 1 : ℕ) : ℝ) ≤ b ^ ((j : ℝ) + 1 - α) :=
            (Real.rpow_le_rpow_left_iff hb).mpr (by linarith)
          linarith
        · have hj := (hbi (Finset.mem_Ico.mpr hnj)).2
          have hi := (hbi (Finset.mem_Ico.mpr hni)).1
          have hij' : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i)
          have : b ^ ((j + 1 : ℕ) : ℝ) ≤ b ^ ((i : ℝ) + 1 - α) :=
            (Real.rpow_le_rpow_left_iff hb).mpr (by linarith)
          linarith
      have hdisj_top : Disjoint ((Finset.range (k - 1)).biUnion I_full) I_top := by
        rw [Finset.disjoint_left]
        intro n hn_u hn_t
        rw [Finset.mem_biUnion] at hn_u
        rcases hn_u with ⟨j, hj, hnj⟩
        simp only [I_full, Finset.mem_Ico] at hnj
        simp only [I_top, Finset.mem_Ico] at hn_t
        have hj' : j < k - 1 := Finset.mem_range.mp hj
        have hB : (n : ℝ) < b ^ ((j + 1 : ℕ) : ℝ) := by
          by_contra h
          push Not at h
          exact absurd (Nat.ceil_le.mpr h) (not_le_of_gt hnj.2)
        have hA : b ^ ((k : ℝ) - α) < (n : ℝ) := by
          have : (Nat.floor (b ^ ((k : ℝ) - α)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_t.1
          linarith [Nat.lt_floor_add_one (b ^ ((k : ℝ) - α))]
        have hexp : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) - α := by
          have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          have hjk' : ((j + 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : j + 1 ≤ k - 1)
          linarith
        have : b ^ ((j + 1 : ℕ) : ℝ) ≤ b ^ ((k : ℝ) - α) :=
          (Real.rpow_le_rpow_left_iff hb).mpr hexp
        linarith
      have hcard_ge : (∑ j ∈ Finset.range (k - 1), (I_full j).card) + I_top.card ≤ S.card := by
        rw [← Finset.card_biUnion (fun x hx y hy hxy => hdisj_full hx hy hxy),
            ← Finset.card_union_of_disjoint hdisj_top]
        apply Finset.card_le_card
        apply Finset.union_subset
        · rw [Finset.biUnion_subset]; exact hsub_full
        · exact hsub_top
      have hsum_full : U * (b ^ ((k - 1 : ℕ) : ℝ) - 1) - ((k - 1 : ℕ) : ℝ) ≤
          ∑ j ∈ Finset.range (k - 1), ((I_full j).card : ℝ) := by
        have hgeom := geom_block_sum (α := α) h0 h1 (k - 1)
        have hlow : ∀ j ∈ Finset.range (k - 1),
            (b ^ ((j + 1 : ℕ) : ℝ) - b ^ ((j : ℝ) + 1 - α)) - 1 ≤ ((I_full j).card : ℝ) := by
          intro j _
          have hAB : b ^ ((j : ℝ) + 1 - α) ≤ b ^ ((j + 1 : ℕ) : ℝ) :=
            (Real.rpow_le_rpow_left_iff hb).mpr (by push_cast; linarith)
          exact (card_Ico_real (le_of_lt (Real.rpow_pos_of_pos hb0 _)) hAB).1
        calc U * (b ^ ((k - 1 : ℕ) : ℝ) - 1) - ((k - 1 : ℕ) : ℝ)
            = ∑ j ∈ Finset.range (k - 1), ((b ^ ((j + 1 : ℕ) : ℝ) - b ^ ((j : ℝ) + 1 - α)) - 1) := by
              rw [Finset.sum_sub_distrib, hgeom, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          _ ≤ ∑ j ∈ Finset.range (k - 1), ((I_full j).card : ℝ) := Finset.sum_le_sum hlow
      have htop_low : b ^ (k : ℝ) - b ^ ((k : ℝ) - α) - 2 ≤ (I_top.card : ℝ) := by
        have hceil_eq : Nat.ceil (M' k : ℝ) = M' k := Nat.ceil_natCast (M' k)
        have hM_low : b ^ (k : ℝ) - 1 < (M' k : ℝ) := by
          have := Nat.lt_floor_add_one (b ^ (k : ℝ))
          linarith
        have hAB : b ^ ((k : ℝ) - α) ≤ (M' k : ℝ) := by
          have h1m : 0 < 1 - b ^ (-α) := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hb (neg_neg_of_pos hα0))
          have hdiff : 1 ≤ (1 - b ^ (-α)) * b ^ (k : ℝ) := by
            rw [Real.rpow_natCast]
            have := mul_le_mul_of_nonneg_left hbk_ge2 (le_of_lt h1m)
            rw [mul_add, mul_div_cancel₀ _ (ne_of_gt h1m)] at this
            linarith
          have hsub : b ^ ((k : ℝ) - α) = b ^ (-α) * b ^ (k : ℝ) := by
            have : (k : ℝ) - α = (-α) + (k : ℝ) := by ring
            rw [this, Real.rpow_add hb0]
          linarith
        have hci := card_Ico_real (le_of_lt (Real.rpow_pos_of_pos hb0 _)) hAB
        rw [hceil_eq] at hci
        linarith [hci.1]
      have hcomb : U * b ^ (k : ℝ) = U * b ^ ((k - 1 : ℕ) : ℝ) + (b ^ (k : ℝ) - b ^ ((k : ℝ) - α)) := by
        have hstep : b ^ ((k - 1 : ℕ) : ℝ) = b⁻¹ * b ^ (k : ℝ) := by
          have hk1_cast : ((k - 1 : ℕ) : ℝ) = -1 + (k : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
          rw [hk1_cast, Real.rpow_add hb0, Real.rpow_neg_one]
        have hstep2 : b ^ ((k : ℝ) - α) = b ^ (-α) * b ^ (k : ℝ) := by
          have : (k : ℝ) - α = (-α) + (k : ℝ) := by ring
          rw [this, Real.rpow_add hb0]
        rw [hstep, hstep2]
        dsimp only [U]
        rw [U_eq_b h0 h1]
        change (b - b ^ (1 - α)) / (b - 1) * b ^ (k : ℝ) =
            (b - b ^ (1 - α)) / (b - 1) * (b⁻¹ * b ^ (k : ℝ)) + (b ^ (k : ℝ) - b ^ (-α) * b ^ (k : ℝ))
        have hb_ne : b - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hb)
        have hba : b ^ (-α) * b = b ^ (1 - α) := by
          have : b ^ (1 - α) = b ^ (-α) * b ^ (1 : ℝ) := by
            rw [← Real.rpow_add hb0]; ring_nf
          rw [this, Real.rpow_one]
        have hb_ne0 : b ≠ 0 := ne_of_gt hb0
        have h1m : (b - b ^ (1 - α)) / (b - 1) = (b - b ^ (1 - α)) / (b - 1) * b⁻¹ + (1 - b ^ (-α)) := by
          rw [← hba]
          have : b ^ (-α) * b ≠ 0 := ne_of_gt (mul_pos (Real.rpow_pos_of_pos hb0 _) hb0)
          field_simp [hb_ne, hb_ne0]
          ring
        calc (b - b ^ (1 - α)) / (b - 1) * b ^ (k : ℝ)
            = ((b - b ^ (1 - α)) / (b - 1) * b⁻¹ + (1 - b ^ (-α))) * b ^ (k : ℝ) := by rw [← h1m]
          _ = (b - b ^ (1 - α)) / (b - 1) * (b⁻¹ * b ^ (k : ℝ)) +
                (b ^ (k : ℝ) - b ^ (-α) * b ^ (k : ℝ)) := by ring
      have hS_r : (∑ j ∈ Finset.range (k - 1), ((I_full j).card : ℝ)) + (I_top.card : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast hcard_ge
      have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have hU_le : U ≤ 1 := by
        rw [div_le_one (sub_pos.mpr h1)]
        have : μ ≤ μ ^ α := by
          conv_lhs => rw [← Real.rpow_one μ]
          exact Real.rpow_le_rpow_of_exponent_ge h0 (le_of_lt h1) (le_of_lt hα1)
        linarith
      have hC_low : U * b ^ (k : ℝ) - (2 * (k : ℝ) + U + 4) ≤ (S.card : ℝ) := by
        linarith [hS_r, hsum_full, htop_low, hcomb, hk_le]
      have hdiv := div_le_div_of_nonneg_right hC_low (le_of_lt hM0)
      have heq : (U * b ^ (k : ℝ) - (2 * (k : ℝ) + U + 4)) / (M' k : ℝ) =
          U * (b ^ (k : ℝ) / (M' k : ℝ)) - (2 * (k : ℝ) + U + 4) / (M' k : ℝ) := by
        rw [sub_div, mul_div_assoc']
      rw [heq] at hdiv
      exact hdiv
    have hup_seq : ∀ᶠ k in atTop, empCDF μ α (M' k) ≤
        U * (b ^ (k : ℝ) / (M' k : ℝ)) + (2 * (k : ℝ) + U + 4) / (M' k : ℝ) := by
      filter_upwards [eventually_ge_atTop (max 2 K1)] with k hk
      have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
      have hkK1 : K1 ≤ k := le_trans (le_max_right _ _) hk
      have hbk_ge : 2 / (1 - b⁻¹) + 2 ≤ b ^ k := le_trans (le_max_left _ _) (hK1 k hkK1)
      have hbk_le : b ^ ((k - 1 : ℕ) : ℝ) + 1 ≤ (M' k : ℝ) := by
        have hstep : b ^ ((k - 1 : ℕ) : ℝ) = b⁻¹ * b ^ k := by
          rw [← Real.rpow_natCast b k]
          have : 1 ≤ k := by omega
          have : ((k - 1 : ℕ) : ℝ) = -1 + (k : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
          rw [this, Real.rpow_add hb0, Real.rpow_neg_one]
        have h1m : 0 < 1 - b⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
        have hdiff_ge : 2 ≤ (1 - b⁻¹) * b ^ k := by
          have := mul_le_mul_of_nonneg_left hbk_ge (le_of_lt h1m)
          rw [mul_add, mul_div_cancel₀ _ (ne_of_gt h1m)] at this
          linarith
        have hbk_lt : b ^ k - 1 < (M' k : ℝ) := by
          rw [← Real.rpow_natCast b k]
          have := Nat.lt_floor_add_one (b ^ (k : ℝ))
          linarith
        linarith
      have hMk1 : 1 ≤ M' k := by
        have : (1 : ℝ) ≤ (M' k : ℝ) := by
          have := Real.one_le_rpow (le_of_lt hb) (Nat.cast_nonneg (k - 1))
          linarith
        exact_mod_cast this
      have hM0 : (0 : ℝ) < (M' k : ℝ) := by exact_mod_cast hMk1
      let S : Finset ℕ := (Finset.Icc 1 (M' k)).filter fun n => fracLog μ n < α
      let I_full : ℕ → Finset ℕ := fun j =>
        Finset.Ico (Nat.floor (b ^ ((j : ℝ) + 1 - α)) + 1)
          (Nat.ceil (b ^ ((j + 1 : ℕ) : ℝ)))
      let P : Finset ℕ := (Finset.Icc 1 (M' k)).filter fun n => ∃ j : ℕ, (n : ℝ) = b ^ (j : ℝ)
      have hsup : S ⊆ P ∪ (Finset.range k).biUnion I_full := by
        intro n hn
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
        rcases (fracLog_lt_char h0 h1 hα0 hα1 hn.1.1).mp hn.2 with ⟨j, hj⟩ | ⟨j, hj1, hj2⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, ⟨j, hj⟩⟩)
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr ?_, ?_⟩)
          · by_contra hge
            push Not at hge
            have hexp : (k : ℝ) ≤ (j : ℝ) + 1 - α := by
              have : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hge
              linarith
            have hle : b ^ (k : ℝ) ≤ b ^ ((j : ℝ) + 1 - α) :=
              (Real.rpow_le_rpow_left_iff hb).mpr hexp
            have hnM : (n : ℝ) ≤ (M' k : ℝ) := by exact_mod_cast hn.1.2
            have hMle : (M' k : ℝ) ≤ b ^ (k : ℝ) := Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hb0 _))
            linarith
          · simp only [I_full, Finset.mem_Ico]
            constructor
            · by_contra h
              push Not at h
              have : (n : ℝ) ≤ (Nat.floor (b ^ ((j : ℝ) + 1 - α)) : ℝ) := by
                exact_mod_cast Nat.lt_succ_iff.mp h
              linarith [Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hb0 ((j : ℝ) + 1 - α)))]
            · by_contra h
              push Not at h
              have : b ^ ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h)
              linarith
      have hP_card : P.card ≤ k + 1 := by
        have hP_sub : P ⊆ (Finset.range (k + 1)).image (fun j : ℕ => Nat.floor (b ^ (j : ℝ))) := by
          intro n hn
          simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at hn ⊢
          rcases hn.2 with ⟨j, hj⟩
          refine ⟨j, ?_, ?_⟩
          · by_contra hge
            have hge' : k + 1 ≤ j := Nat.le_of_not_lt hge
            have : b ^ ((k + 1 : ℕ) : ℝ) ≤ b ^ (j : ℝ) :=
              (Real.rpow_le_rpow_left_iff hb).mpr (by exact_mod_cast hge')
            have hnM : (n : ℝ) ≤ (M' k : ℝ) := by exact_mod_cast hn.1.2
            have hMle : (M' k : ℝ) ≤ b ^ (k : ℝ) := Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hb0 _))
            have hkk1 : b ^ (k : ℝ) < b ^ ((k + 1 : ℕ) : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt hb (by push_cast; linarith)
            linarith
          · rw [← hj, Nat.floor_natCast]
        exact (Finset.card_le_card hP_sub).trans (Finset.card_image_le.trans (by simp))
      have hsum_full : ∑ j ∈ Finset.range k, ((I_full j).card : ℝ) ≤ U * (b ^ (k : ℝ) - 1) + (k : ℝ) := by
        have hgeom := geom_block_sum (α := α) h0 h1 k
        have hup : ∀ j ∈ Finset.range k,
            ((I_full j).card : ℝ) ≤ (b ^ ((j + 1 : ℕ) : ℝ) - b ^ ((j : ℝ) + 1 - α)) + 1 := by
          intro j _
          have hAB : b ^ ((j : ℝ) + 1 - α) ≤ b ^ ((j + 1 : ℕ) : ℝ) :=
            (Real.rpow_le_rpow_left_iff hb).mpr (by push_cast; linarith)
          exact (card_Ico_real (le_of_lt (Real.rpow_pos_of_pos hb0 _)) hAB).2
        calc ∑ j ∈ Finset.range k, ((I_full j).card : ℝ)
            ≤ ∑ j ∈ Finset.range k, ((b ^ ((j + 1 : ℕ) : ℝ) - b ^ ((j : ℝ) + 1 - α)) + 1) :=
              Finset.sum_le_sum hup
          _ = U * (b ^ (k : ℝ) - 1) + (k : ℝ) := by
              rw [Finset.sum_add_distrib, hgeom, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hC_card : S.card ≤ P.card + ∑ j ∈ Finset.range k, (I_full j).card :=
        (Finset.card_le_card hsup).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      have hC_r : (S.card : ℝ) ≤ (P.card : ℝ) + ∑ j ∈ Finset.range k, ((I_full j).card : ℝ) := by
        exact_mod_cast hC_card
      have hP_r : (P.card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hP_card
      have hC_up : (S.card : ℝ) ≤ U * b ^ (k : ℝ) + (2 * (k : ℝ) + U + 4) := by
        linarith [hC_r, hP_r, hsum_full]
      have hdiv := div_le_div_of_nonneg_right hC_up (le_of_lt hM0)
      have heq : (U * b ^ (k : ℝ) + (2 * (k : ℝ) + U + 4)) / (M' k : ℝ) =
          U * (b ^ (k : ℝ) / (M' k : ℝ)) + (2 * (k : ℝ) + U + 4) / (M' k : ℝ) := by
        rw [add_div, mul_div_assoc']
      rw [heq] at hdiv
      exact hdiv
    have h_err_seq : Tendsto (fun k : ℕ => (2 * (k : ℝ) + U + 4) / (M' k : ℝ)) atTop (nhds 0) := by
      have h1' : Tendsto (fun k : ℕ => ((2 * (k : ℝ) + U + 4) / b ^ (k : ℝ)) * (b ^ (k : ℝ) / (M' k : ℝ)))
          atTop (nhds (0 * 1)) :=
        ((err_tendsto_zero (c := U + 4) hb).congr (fun k => by rw [Real.rpow_natCast]; ring)).mul hratio
      rw [mul_one] at h1'
      refine h1'.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hbk0 : b ^ (k : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hb0 _)
      field_simp [hbk0]
    have h_low_lim : Tendsto (fun k : ℕ => U * (b ^ (k : ℝ) / (M' k : ℝ)) - (2 * (k : ℝ) + U + 4) / (M' k : ℝ))
        atTop (nhds U) := by
      simpa using (hratio.const_mul U).sub h_err_seq
    have h_up_lim : Tendsto (fun k : ℕ => U * (b ^ (k : ℝ) / (M' k : ℝ)) + (2 * (k : ℝ) + U + 4) / (M' k : ℝ))
        atTop (nhds U) := by
      simpa using (hratio.const_mul U).add h_err_seq
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low_lim h_up_lim hlow_seq hup_seq
  have h_ge : U ≤ Filter.limsup (fun N : ℕ => empCDF μ α N) atTop := by
    apply le_of_forall_lt
    intro y hy
    let y' := (y + U) / 2
    have hy' : y' < U := by dsimp only [y']; linarith
    have hyy' : y < y' := by dsimp only [y']; linarith
    have hfreq : ∃ᶠ N in atTop, y' ≤ empCDF μ α N := by
      rw [frequently_atTop]
      intro N0
      obtain ⟨K2, hK2⟩ := eventually_atTop.mp (hM'_lim.eventually (lt_mem_nhds hy'))
      obtain ⟨K3, hK3⟩ := eventually_atTop.mp (hM'_top.eventually_ge_atTop N0)
      exact ⟨M' (max K2 K3), hK3 _ (le_max_right _ _), le_of_lt (hK2 _ (le_max_left _ _))⟩
    exact lt_of_lt_of_le hyy' (le_limsup_of_frequently_le hfreq (empCDF_bdd_above μ α))
  exact le_antisymm h_le h_ge

private lemma liminf_lt_limsup {μ α : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) :
    (μ ^ (-α) - 1) / (μ ^ (-1 : ℝ) - 1) < (1 - μ ^ α) / (1 - μ) := by
  have hx0 : μ ^ α < 1 := Real.rpow_lt_one (le_of_lt h0) h1 hα0
  have hy0 : μ ^ (1 - α) < 1 := Real.rpow_lt_one (le_of_lt h0) h1 (sub_pos.mpr hα1)
  have hprod : 0 < (1 - μ ^ α) * (1 - μ ^ (1 - α)) := mul_pos (sub_pos.mpr hx0) (sub_pos.mpr hy0)
  have hmu_pos : 0 < 1 - μ := sub_pos.mpr h1
  have hxy : μ ^ α * μ ^ (1 - α) = μ := by
    rw [← Real.rpow_add h0]; ring_nf; exact Real.rpow_one μ
  have hsub_pos : 0 < ((1 - μ ^ α) - (μ ^ (1 - α) - μ)) / (1 - μ) := by
    apply div_pos _ hmu_pos
    linarith [hprod, hxy]
  have heq : (1 - μ ^ α) / (1 - μ) - (μ ^ (-α) - 1) / (μ ^ (-1 : ℝ) - 1) =
      ((1 - μ ^ α) - (μ ^ (1 - α) - μ)) / (1 - μ) := by
    have hL : (μ ^ (-α) - 1) / (μ ^ (-1 : ℝ) - 1) = (μ ^ (1 - α) - μ) / (1 - μ) := by
      have h1' : μ ^ (-1 : ℝ) - 1 = (1 - μ) / μ := by
        rw [Real.rpow_neg_one]; field_simp [ne_of_gt h0]
      have h2' : μ ^ (-α) - 1 = (μ ^ (1 - α) - μ) / μ := by
        have hm : μ ^ (-α) * μ = μ ^ (1 - α) := by
          conv_lhs => rhs; rw [← Real.rpow_one μ]
          rw [← Real.rpow_add h0]; congr 1; ring
        field_simp [ne_of_gt h0]
        linarith [hm]
      rw [h1', h2', div_div_div_cancel_right₀ (ne_of_gt h0)]
    rw [hL]
    ring
  linarith

private lemma harmonic_sum_lower {L R : ℕ} (hL : 1 ≤ L) (hLR : L ≤ R) :
    Real.log (R : ℝ) - Real.log (L : ℝ) ≤ ∑ n ∈ Finset.Ico L R, (n : ℝ)⁻¹ := by
  induction R, hLR using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast le_trans hL hm
    have hlog_step : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ (m : ℝ)⁻¹ := by
      have hdiv : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 + (m : ℝ)⁻¹ := by
        push_cast; field_simp [ne_of_gt hm_pos]
      rw [← Real.log_div (by positivity) (ne_of_gt hm_pos), hdiv]
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (m : ℝ)⁻¹)
      linarith
    linarith

private lemma harmonic_sum_upper_from_two {L R : ℕ} (hL : 2 ≤ L) (hLR : L ≤ R) :
    ∑ n ∈ Finset.Ico L R, (n : ℝ)⁻¹ ≤ Real.log ((R - 1 : ℕ) : ℝ) - Real.log ((L - 1 : ℕ) : ℝ) := by
  induction R, hLR using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    have hm2 : 2 ≤ m := le_trans hL hm
    have hm1 : 1 ≤ m - 1 := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
    have hlog_step : (m : ℝ)⁻¹ ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hdiv : ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 - (m : ℝ)⁻¹ := by
        rw [hcast]; field_simp [ne_of_gt hm_pos]
      have hle := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div (ne_of_gt hm1_pos) (ne_of_gt hm_pos), hdiv] at hle
      linarith
    have hsucc : (m + 1) - 1 = m := by omega
    rw [hsucc]
    linarith

private lemma harmonic_sum_Ico_upper {L R : ℕ} (hL : 1 ≤ L) (hLR : L < R) :
    ∑ n ∈ Finset.Ico L R, (n : ℝ)⁻¹ ≤
      Real.log ((R - 1 : ℕ) : ℝ) - Real.log (L : ℝ) + (L : ℝ)⁻¹ := by
  have h1 : Finset.Ico L R = insert L (Finset.Ico (L + 1) R) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [h1, Finset.sum_insert (by simp)]
  have h2 := harmonic_sum_upper_from_two (by omega : 2 ≤ L + 1) hLR
  have hL1 : (L + 1) - 1 = L := by omega
  rw [hL1] at h2
  linarith

private lemma block_harmonic_bounds {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    Real.log B - Real.log A - A⁻¹ ≤
      ∑ n ∈ Finset.Ico (Nat.floor A + 1) (Nat.ceil B), (n : ℝ)⁻¹ ∧
    ∑ n ∈ Finset.Ico (Nat.floor A + 1) (Nat.ceil B), (n : ℝ)⁻¹ ≤
      Real.log B - Real.log A + A⁻¹ := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  set L := Nat.floor A + 1
  set R := Nat.ceil B
  have hL1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hL_gt : A < (L : ℝ) := by
    push_cast [L]; exact Nat.lt_floor_add_one A
  have hL_le : (L : ℝ) ≤ A + 1 := by
    push_cast [L]; linarith [Nat.floor_le (le_of_lt hA0)]
  have hinv_le : (L : ℝ)⁻¹ ≤ A⁻¹ := inv_anti₀ hA0 (le_of_lt hL_gt)
  rcases le_or_gt R L with hRL | hLR
  · have hsum0 : ∑ n ∈ Finset.Ico L R, (n : ℝ)⁻¹ = 0 := by
      simp [Finset.Ico_eq_empty_of_le hRL]
    rw [hsum0]
    have hB_le : B ≤ A + 1 := by
      have : (R : ℝ) ≤ (L : ℝ) := by exact_mod_cast hRL
      linarith [Nat.le_ceil B]
    have hlog_le : Real.log B - Real.log A ≤ A⁻¹ := by
      have h1 : Real.log B - Real.log A ≤ Real.log (A + 1) - Real.log A :=
        sub_le_sub_right (Real.log_le_log hB0 hB_le) _
      have h2 : Real.log (A + 1) - Real.log A ≤ A⁻¹ := by
        have hdiv : (A + 1) / A = 1 + A⁻¹ := by field_simp [ne_of_gt hA0]
        rw [← Real.log_div (by positivity) (ne_of_gt hA0), hdiv]
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + A⁻¹)]
      linarith
    have hlog_ge : 0 ≤ Real.log B - Real.log A := sub_nonneg.mpr (Real.log_le_log hA0 hAB)
    constructor <;> linarith
  · have hsum_low : Real.log (R : ℝ) - Real.log (L : ℝ) ≤ ∑ n ∈ Finset.Ico L R, (n : ℝ)⁻¹ :=
      harmonic_sum_lower hL1 (le_of_lt hLR)
    have hsum_up : ∑ n ∈ Finset.Ico L R, (n : ℝ)⁻¹ ≤
        Real.log ((R - 1 : ℕ) : ℝ) - Real.log (L : ℝ) + (L : ℝ)⁻¹ :=
      harmonic_sum_Ico_upper hL1 hLR
    have hR_ge : B ≤ (R : ℝ) := Nat.le_ceil B
    have hR1_pos : 1 ≤ R - 1 := by omega
    have hR1_lt : ((R - 1 : ℕ) : ℝ) < B := by
      have hR_lt : (R : ℝ) < B + 1 := Nat.ceil_lt_add_one (le_of_lt hB0)
      have : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hlog_low : Real.log B - Real.log (A + 1) ≤ Real.log (R : ℝ) - Real.log (L : ℝ) :=
      sub_le_sub (Real.log_le_log hB0 hR_ge) (Real.log_le_log (by positivity) hL_le)
    have hlog_A1 : Real.log (A + 1) - Real.log A ≤ A⁻¹ := by
      have hdiv : (A + 1) / A = 1 + A⁻¹ := by field_simp [ne_of_gt hA0]
      rw [← Real.log_div (by positivity) (ne_of_gt hA0), hdiv]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + A⁻¹)]
    have hlog_up : Real.log ((R - 1 : ℕ) : ℝ) - Real.log (L : ℝ) ≤ Real.log B - Real.log A :=
      sub_le_sub (Real.log_le_log (by exact_mod_cast hR1_pos) (le_of_lt hR1_lt))
        (Real.log_le_log hA0 (le_of_lt hL_gt))
    constructor <;> linarith

open Classical in
private lemma logCDF_tendsto {μ α : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun N : ℕ => logCDF μ α N) atTop (nhds α) := by
  set b := μ⁻¹
  have hb : 1 < b := base_gt_one h0 h1
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb
  let C0 : ℝ := 2 * (1 - b⁻¹)⁻¹ + Real.log b + 1 + α * Real.log b
  have hbound : ∀ᶠ N in atTop, |logCDF μ α N - α| ≤ C0 / Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with N hN2
    have hN1 : 1 ≤ N := le_trans (by norm_num) hN2
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
    have hx0 : 0 ≤ Real.log (N : ℝ) / Real.log b :=
      div_nonneg (le_of_lt hlogN_pos) (le_of_lt hlogb_pos)
    set k := Nat.floor (Real.log (N : ℝ) / Real.log b)
    have hk1 : (k : ℝ) ≤ Real.log (N : ℝ) / Real.log b := Nat.floor_le hx0
    have hk2 : Real.log (N : ℝ) / Real.log b < (k + 1 : ℝ) := Nat.lt_floor_add_one _
    have hNk : b ^ (k : ℝ) ≤ (N : ℝ) := (le_log_div_iff hb hN0).mp hk1
    have hNk1 : (N : ℝ) < b ^ ((k + 1 : ℕ) : ℝ) := by
      have := (log_div_lt_iff hb hN0).mp hk2
      simpa [Nat.cast_add, Nat.cast_one] using this
    let S : Finset ℕ := (Finset.Icc 1 N).filter fun n => fracLog μ n < α
    let I : ℕ → Finset ℕ := fun j =>
      (Finset.Icc 1 N).filter fun n =>
        b ^ ((j : ℝ) + 1 - α) < (n : ℝ) ∧ (n : ℝ) < b ^ ((j + 1 : ℕ) : ℝ)
    let P : Finset ℕ := (Finset.Icc 1 N).filter fun n => ∃ j : ℕ, (n : ℝ) = b ^ (j : ℝ)
    let J : Finset ℕ := Finset.Ico (Nat.floor (b ^ (k : ℝ)) + 1) (N + 1)
    have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ) I := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hni hnj
      simp only [I, Finset.mem_filter, Finset.mem_Icc] at hni hnj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have hij' : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
        have : b ^ ((i + 1 : ℕ) : ℝ) ≤ b ^ ((j : ℝ) + 1 - α) :=
          (Real.rpow_le_rpow_left_iff hb).mpr (by linarith)
        linarith [hni.2.2, hnj.2.1]
      · have hij' : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i)
        have : b ^ ((j + 1 : ℕ) : ℝ) ≤ b ^ ((i : ℝ) + 1 - α) :=
          (Real.rpow_le_rpow_left_iff hb).mpr (by linarith)
        linarith [hnj.2.2, hni.2.1]
    have hsub_union : (Finset.range k).biUnion I ⊆ S := by
      rw [Finset.biUnion_subset]
      intro j _ n hn
      simp only [I, S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1, (fracLog_lt_char h0 h1 hα0 hα1 hn.1.1).mpr (Or.inr ⟨j, hn.2⟩)⟩
    have hsup : S ⊆ P ∪ ((Finset.range k).biUnion I ∪ J) := by
      intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases (fracLog_lt_char h0 h1 hα0 hα1 hn.1.1).mp hn.2 with ⟨j, hj⟩ | ⟨j, hj1, hj2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, ⟨j, hj⟩⟩)
      · refine Finset.mem_union_right _ ?_
        rcases lt_or_ge j k with hjk | hjk
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjk,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, hj1, hj2⟩⟩)
        · refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨?_, Nat.lt_succ_of_le hn.1.2⟩)
          have hk_le : b ^ (k : ℝ) ≤ b ^ ((j : ℝ) + 1 - α) :=
            (Real.rpow_le_rpow_left_iff hb).mpr (by
              have : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjk
              linarith)
          have hn_gt : b ^ (k : ℝ) < (n : ℝ) := lt_of_le_of_lt hk_le hj1
          by_contra h
          push Not at h
          have : (n : ℝ) ≤ (Nat.floor (b ^ (k : ℝ)) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp h
          linarith [Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hb0 (k : ℝ)))]
    have hP_sum : ∑ n ∈ P, (n : ℝ)⁻¹ ≤ (1 - b⁻¹)⁻¹ := by
      let j_of : ℕ → ℕ := fun n => Nat.floor (Real.log (n : ℝ) / Real.log b)
      have hj_eq : ∀ n ∈ P, (n : ℝ) = b ^ (j_of n : ℝ) := by
        intro n hn
        simp only [P, Finset.mem_filter] at hn
        rcases hn.2 with ⟨j, hj⟩
        have hj_fl : j_of n = j := by
          dsimp only [j_of]
          rw [hj, Real.log_rpow hb0, mul_div_cancel_right₀ _ (ne_of_gt hlogb_pos), Nat.floor_natCast]
        rwa [hj_fl]
      have hj_inj : Set.InjOn j_of P := by
        intro x hx y hy hxy
        have hx' := hj_eq x hx
        have hy' := hj_eq y hy
        rw [hxy] at hx'
        exact Nat.cast_injective (hx'.trans hy'.symm)
      have hj_mem : ∀ n ∈ P, j_of n ∈ Finset.range (k + 1) := by
        intro n hn
        rw [Finset.mem_range]
        have hn_le : (n : ℝ) ≤ (N : ℝ) := by
          simp only [P, Finset.mem_filter, Finset.mem_Icc] at hn
          exact_mod_cast hn.1.2
        have h_lt : b ^ (j_of n : ℝ) < b ^ ((k + 1 : ℕ) : ℝ) := by
          rw [← hj_eq n hn]
          exact lt_of_le_of_lt hn_le hNk1
        have hexp : (j_of n : ℝ) < ((k + 1 : ℕ) : ℝ) := (Real.rpow_lt_rpow_left_iff hb).mp h_lt
        exact_mod_cast hexp
      have hsum_img : ∑ n ∈ P, (n : ℝ)⁻¹ = ∑ j ∈ P.image j_of, b⁻¹ ^ j := by
        symm
        rw [Finset.sum_image (fun x hx y hy h => hj_inj hx hy h)]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [hj_eq n hn, Real.rpow_natCast b (j_of n), inv_pow]
      have hgeom_p : ∑ j ∈ Finset.range (k + 1), b⁻¹ ^ j ≤ (1 - b⁻¹)⁻¹ := by
        rw [geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hb))]
        have h1m : 0 < 1 - b⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
        rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ h1m, inv_mul_cancel₀ (ne_of_gt h1m)]
        linarith [pow_nonneg (inv_nonneg.mpr (le_of_lt hb0)) (k + 1)]
      calc ∑ n ∈ P, (n : ℝ)⁻¹ = ∑ j ∈ P.image j_of, b⁻¹ ^ j := hsum_img
        _ ≤ ∑ j ∈ Finset.range (k + 1), b⁻¹ ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hj_mem)
            (fun _ _ _ => pow_nonneg (inv_nonneg.mpr (le_of_lt hb0)) _)
        _ ≤ (1 - b⁻¹)⁻¹ := hgeom_p
    have hJ_sum : ∑ n ∈ J, (n : ℝ)⁻¹ ≤ Real.log b + 1 := by
      set L := Nat.floor (b ^ (k : ℝ)) + 1
      have hL1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
      have hL_gt : b ^ (k : ℝ) < (L : ℝ) := by
        push_cast [L]; exact Nat.lt_floor_add_one _
      rcases le_or_gt (N + 1) L with hNL | hLN
      · have hJ0 : J = ∅ := Finset.Ico_eq_empty_of_le hNL
        rw [hJ0, Finset.sum_empty]
        positivity
      · have hup := harmonic_sum_Ico_upper hL1 hLN
        have hN_eq : (N + 1) - 1 = N := by omega
        rw [hN_eq] at hup
        have h1' : Real.log (N : ℝ) - Real.log (L : ℝ) ≤ Real.log b := by
          have hlogN : Real.log (N : ℝ) ≤ Real.log (b ^ ((k + 1 : ℕ) : ℝ)) :=
            Real.log_le_log hN0 (le_of_lt hNk1)
          have hlogL : Real.log (b ^ (k : ℝ)) ≤ Real.log (L : ℝ) :=
            Real.log_le_log (Real.rpow_pos_of_pos hb0 _) (le_of_lt hL_gt)
          have hlog_diff : Real.log (b ^ ((k + 1 : ℕ) : ℝ)) - Real.log (b ^ (k : ℝ)) = Real.log b := by
            rw [Real.log_rpow hb0, Real.log_rpow hb0]
            push_cast
            ring
          linarith
        have h2' : (L : ℝ)⁻¹ ≤ 1 := by
          rw [inv_le_one₀ (by exact_mod_cast hL1)]
          exact_mod_cast hL1
        linarith
    have hI_sum_bounds :
        α * (k : ℝ) * Real.log b - (1 - b⁻¹)⁻¹ ≤ ∑ j ∈ Finset.range k, ∑ n ∈ I j, (n : ℝ)⁻¹ ∧
        ∑ j ∈ Finset.range k, ∑ n ∈ I j, (n : ℝ)⁻¹ ≤ α * (k : ℝ) * Real.log b + (1 - b⁻¹)⁻¹ := by
      have h_each : ∀ j ∈ Finset.range k,
          α * Real.log b - (b ^ ((j : ℝ) + 1 - α))⁻¹ ≤ ∑ n ∈ I j, (n : ℝ)⁻¹ ∧
          ∑ n ∈ I j, (n : ℝ)⁻¹ ≤ α * Real.log b + (b ^ ((j : ℝ) + 1 - α))⁻¹ := by
        intro j hj
        dsimp only [I]
        rw [full_block_eq_Ico hb (Finset.mem_range.mp hj) hNk]
        have hA1 : 1 ≤ b ^ ((j : ℝ) + 1 - α) := Real.one_le_rpow (le_of_lt hb) (by linarith)
        have hAB : b ^ ((j : ℝ) + 1 - α) ≤ b ^ ((j + 1 : ℕ) : ℝ) :=
          (Real.rpow_le_rpow_left_iff hb).mpr (by push_cast; linarith)
        have hbh := block_harmonic_bounds hA1 hAB
        have hlog_diff : Real.log (b ^ ((j + 1 : ℕ) : ℝ)) - Real.log (b ^ ((j : ℝ) + 1 - α)) =
            α * Real.log b := by
          rw [Real.log_rpow hb0, Real.log_rpow hb0]
          push_cast
          ring
        rwa [hlog_diff] at hbh
      have h_err_sum : ∑ j ∈ Finset.range k, (b ^ ((j : ℝ) + 1 - α))⁻¹ ≤ (1 - b⁻¹)⁻¹ := by
        have hterm : ∀ j : ℕ, (b ^ ((j : ℝ) + 1 - α))⁻¹ ≤ b⁻¹ ^ j := by
          intro j
          rw [← Real.rpow_neg (le_of_lt hb0), ← Real.rpow_natCast b⁻¹, Real.inv_rpow (le_of_lt hb0),
              ← Real.rpow_neg (le_of_lt hb0)]
          exact (Real.rpow_le_rpow_left_iff hb).mpr (by linarith)
        have hgeom : ∑ j ∈ Finset.range k, b⁻¹ ^ j ≤ (1 - b⁻¹)⁻¹ := by
          rw [geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hb))]
          have h1m : 0 < 1 - b⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
          rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ h1m, inv_mul_cancel₀ (ne_of_gt h1m)]
          linarith [pow_nonneg (inv_nonneg.mpr (le_of_lt hb0)) k]
        exact (Finset.sum_le_sum (fun j _ => hterm j)).trans hgeom
      have h_sum_const : ∑ _j ∈ Finset.range k, (α * Real.log b) = α * (k : ℝ) * Real.log b := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      constructor
      · calc α * (k : ℝ) * Real.log b - (1 - b⁻¹)⁻¹
            ≤ ∑ _j ∈ Finset.range k, (α * Real.log b) -
                ∑ j ∈ Finset.range k, (b ^ ((j : ℝ) + 1 - α))⁻¹ := by
              rw [h_sum_const]; linarith
          _ = ∑ j ∈ Finset.range k, (α * Real.log b - (b ^ ((j : ℝ) + 1 - α))⁻¹) := by
              rw [Finset.sum_sub_distrib]
          _ ≤ ∑ j ∈ Finset.range k, ∑ n ∈ I j, (n : ℝ)⁻¹ :=
              Finset.sum_le_sum (fun j hj => (h_each j hj).1)
      · calc ∑ j ∈ Finset.range k, ∑ n ∈ I j, (n : ℝ)⁻¹
            ≤ ∑ j ∈ Finset.range k, (α * Real.log b + (b ^ ((j : ℝ) + 1 - α))⁻¹) :=
              Finset.sum_le_sum (fun j hj => (h_each j hj).2)
          _ = ∑ _j ∈ Finset.range k, (α * Real.log b) +
                ∑ j ∈ Finset.range k, (b ^ ((j : ℝ) + 1 - α))⁻¹ := by
              rw [Finset.sum_add_distrib]
          _ ≤ α * (k : ℝ) * Real.log b + (1 - b⁻¹)⁻¹ := by
              rw [h_sum_const]; linarith
    have hbi_sum : ∑ n ∈ (Finset.range k).biUnion I, (n : ℝ)⁻¹ =
        ∑ j ∈ Finset.range k, ∑ n ∈ I j, (n : ℝ)⁻¹ :=
      Finset.sum_biUnion (fun x hx y hy hxy => hdisj hx hy hxy)
    have hS_low : α * (k : ℝ) * Real.log b - (1 - b⁻¹)⁻¹ ≤ ∑ n ∈ S, (n : ℝ)⁻¹ := by
      have h1' : ∑ n ∈ (Finset.range k).biUnion I, (n : ℝ)⁻¹ ≤ ∑ n ∈ S, (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun _ _ _ => by positivity)
      linarith [hbi_sum, hI_sum_bounds.1]
    have hS_up : ∑ n ∈ S, (n : ℝ)⁻¹ ≤
        α * (k : ℝ) * Real.log b + 2 * (1 - b⁻¹)⁻¹ + Real.log b + 1 := by
      have h1' : ∑ n ∈ S, (n : ℝ)⁻¹ ≤ ∑ n ∈ P ∪ ((Finset.range k).biUnion I ∪ J), (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsup (fun _ _ _ => by positivity)
      have hunion_le : ∀ A B : Finset ℕ,
          ∑ n ∈ A ∪ B, (n : ℝ)⁻¹ ≤ (∑ n ∈ A, (n : ℝ)⁻¹) + ∑ n ∈ B, (n : ℝ)⁻¹ := by
        intro A B
        have hui := Finset.sum_union_inter (f := fun n : ℕ => (n : ℝ)⁻¹) (s₁ := A) (s₂ := B)
        have hinter : 0 ≤ ∑ n ∈ A ∩ B, (n : ℝ)⁻¹ := Finset.sum_nonneg (fun _ _ => by positivity)
        linarith
      have h2' := (hunion_le P ((Finset.range k).biUnion I ∪ J)).trans
        (add_le_add le_rfl (hunion_le ((Finset.range k).biUnion I) J))
      linarith [h1', h2', hP_sum, hJ_sum, hbi_sum, hI_sum_bounds.2]
    have hlogN_low : (k : ℝ) * Real.log b ≤ Real.log (N : ℝ) := by
      rwa [le_div_iff₀ hlogb_pos] at hk1
    have hlogN_up : Real.log (N : ℝ) < ((k : ℝ) + 1) * Real.log b := by
      rwa [div_lt_iff₀ hlogb_pos] at hk2
    have hdiff_bound : |∑ n ∈ S, (n : ℝ)⁻¹ - α * Real.log (N : ℝ)| ≤ C0 := by
      rw [abs_le]
      have h_mul_low : α * (k : ℝ) * Real.log b ≤ α * Real.log (N : ℝ) := by
        nlinarith [hα0, hlogN_low]
      have h_mul_up : α * Real.log (N : ℝ) < α * (k : ℝ) * Real.log b + α * Real.log b := by
        nlinarith [hα0, hlogN_up]
      have h1m_pos : 0 < (1 - b⁻¹)⁻¹ := inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hb))
      constructor <;> dsimp only [C0] <;> linarith
    have hcdf_eq : logCDF μ α N - α = (∑ n ∈ S, (n : ℝ)⁻¹ - α * Real.log (N : ℝ)) / Real.log (N : ℝ) := by
      dsimp only [logCDF]
      rw [show ((Finset.Icc 1 N).filter fun n => fracLog μ n < α) = S from rfl]
      field_simp [ne_of_gt hlogN_pos]
    rw [hcdf_eq, abs_div, abs_of_pos hlogN_pos]
    exact div_le_div_of_nonneg_right hdiff_bound (le_of_lt hlogN_pos)
  have hzero : Tendsto (fun N : ℕ => C0 / Real.log (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hzero.eventually (Metric.ball_mem_nhds 0 hε))
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hbound
  refine ⟨max 2 (max N0 N1), fun N hN => ?_⟩
  have hNb := hN1 N (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hball := hN0 N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (le_trans (le_max_left _ _) hN : 2 ≤ N))
  have hC0_nn : 0 ≤ C0 := by
    have : 0 < (1 - b⁻¹)⁻¹ := inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hb))
    dsimp only [C0]
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC0_nn (le_of_lt hlogN_pos))] at hball
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hNb hball

theorem main_proof :
    ∀ μ : ℝ, 0 < μ → μ < 1 →
      (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
        ∃ n : ℕ, 1 ≤ n ∧ u < fracLog μ n ∧ fracLog μ n < v) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        Filter.liminf (fun N : ℕ => empCDF μ α N) Filter.atTop =
          (μ ^ (-α) - 1) / (μ ^ (-1 : ℝ) - 1) ∧
        Filter.limsup (fun N : ℕ => empCDF μ α N) Filter.atTop =
          (1 - μ ^ α) / (1 - μ) ∧
        (¬ Filter.Tendsto (fun N : ℕ => empCDF μ α N) Filter.atTop (nhds α)) ∧
        Filter.Tendsto (fun N : ℕ => logCDF μ α N) Filter.atTop (nhds α)) := by
  intro μ h0 h1
  refine ⟨dense_part h0 h1, fun α hα0 hα1 => ?_⟩
  have hliminf := liminf_empCDF h0 h1 hα0 hα1
  have hlimsup := limsup_empCDF h0 h1 hα0 hα1
  have hneq : ¬ Filter.Tendsto (fun N : ℕ => empCDF μ α N) Filter.atTop (nhds α) := by
    intro ht
    have hlt := liminf_lt_limsup h0 h1 hα0 hα1
    rw [← hliminf, ← hlimsup, ht.liminf_eq, ht.limsup_eq] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hliminf, hlimsup, hneq, logCDF_tendsto h0 h1 hα0 hα1⟩

end OMA.P_mo_75642

theorem OMA.solution : type_of% @OMA.S_mo_75642.main :=
  OMA.P_mo_75642.main_proof

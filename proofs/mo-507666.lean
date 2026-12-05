import OMAStatements.S_mo_507666

-- Problem: A series related to $\log192-\sqrt{3}\pi$
-- Upstream: formal-conjectures statements/mo-507666.lean:0 (declaration OMA.S_mo_507666.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA_mo_507666

open Filter Topology MeasureTheory

/-! ### Part 1: Power series infrastructure and ODEs -/

private lemma summable_poly_geom (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => ((k + 1 : ℝ) ^ m) * r ^ k) := by
  by_cases hr : r = 0
  · subst hr
    refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    simp only [Finset.mem_singleton] at hk
    simp [zero_pow hk]
  · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    refine summable_of_ratio_test_tendsto_lt_one (l := r) hr1 ?_ ?_
    · filter_upwards with k
      positivity
    · have h1 : Tendsto (fun k : ℕ => (((k + 1 + 1 : ℝ) / (k + 1 : ℝ)) ^ m) * r) atTop (𝓝 ((1 ^ m) * r)) := by
        have hq : Tendsto (fun k : ℕ => (k + 1 + 1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 1) := by
          have hrew : (fun k : ℕ => (k + 1 + 1 : ℝ) / (k + 1 : ℝ)) =
              (fun k : ℕ => 1 + 1 / ((k : ℝ) + 1)) := by
            ext k
            have hne : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp
          rw [hrew]
          have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.add h0
        exact (hq.pow m).mul tendsto_const_nhds
      rw [one_pow, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards with k
      have hp1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hp2 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
      have hpr : (0 : ℝ) < r ^ k := pow_pos hrp k
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      push_cast
      rw [div_pow, pow_succ]
      field_simp

private def PolyBound (a : ℕ → ℝ) : Prop :=
  ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k : ℕ, |a k| ≤ C * ((k + 1 : ℝ) ^ m)

private lemma polyBound_shift_mul {a : ℕ → ℝ} (ha : PolyBound a) :
    PolyBound (fun k => ((k + 1 : ℝ)) * a (k + 1)) := by
  rcases ha with ⟨m, C, hC, hbd⟩
  refine ⟨m + 1, C * 2 ^ m, by positivity, fun k => ?_⟩
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  have hk1 := hbd (k + 1)
  push_cast at hk1 ⊢
  have h2 : (k : ℝ) + 1 + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith
  have h2p : ((k : ℝ) + 1 + 1) ^ m ≤ (2 * ((k : ℝ) + 1)) ^ m :=
    pow_le_pow_left₀ (by positivity) h2 m
  rw [mul_pow] at h2p
  calc ((k : ℝ) + 1) * |a (k + 1)|
      ≤ ((k : ℝ) + 1) * (C * ((k : ℝ) + 1 + 1) ^ m) :=
        mul_le_mul_of_nonneg_left hk1 (by positivity)
    _ ≤ ((k : ℝ) + 1) * (C * (2 ^ m * ((k : ℝ) + 1) ^ m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2p hC) (by positivity)
    _ = C * 2 ^ m * ((k : ℝ) + 1) ^ (m + 1) := by rw [pow_succ]; ring

private lemma pser_summable {a : ℕ → ℝ} (ha : PolyBound a) {x : ℝ} (hx : |x| < 1) :
    Summable (fun k : ℕ => a k * x ^ k) := by
  rcases ha with ⟨m, C, hC, hbd⟩
  have hsum : Summable (fun k : ℕ => C * (((k + 1 : ℝ) ^ m) * |x| ^ k)) :=
    (summable_poly_geom m (abs_nonneg x) hx).mul_left C
  refine Summable.of_norm_bounded hsum fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |a k| * |x| ^ k ≤ (C * ((k + 1 : ℝ) ^ m)) * |x| ^ k :=
        mul_le_mul_of_nonneg_right (hbd k) (pow_nonneg (abs_nonneg x) k)
    _ = C * (((k + 1 : ℝ) ^ m) * |x| ^ k) := by ring

private lemma pser_hasDerivAt {a : ℕ → ℝ} (ha : PolyBound a) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun y => ∑' k : ℕ, a k * y ^ k)
      (∑' k : ℕ, ((k + 1 : ℝ) * a (k + 1)) * x ^ k) x := by
  set r : ℝ := (|x| + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hxr : |x| < r := by dsimp only [r]; linarith
  have hx_mem : x ∈ Set.Ioo (-r) r := abs_lt.mp hxr
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := by constructor <;> linarith
  rcases ha with ⟨m, C, hC, hbd⟩
  let u : ℕ → ℝ := fun n =>
    match n with
    | 0 => 0
    | k + 1 => C * 2 ^ m * (((k + 1 : ℝ) ^ (m + 1)) * r ^ k)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_poly_geom (m + 1) hr0.le hr1).mul_left (C * 2 ^ m)
  have hderiv : HasDerivAt (fun y : ℝ => ∑' n : ℕ, a n * y ^ n)
      (∑' n : ℕ, a n * ((n : ℝ) * x ^ (n - 1))) x := by
    refine hasDerivAt_tsum_of_isPreconnected (F := ℝ)
      (g := fun n y => a n * y ^ n) (g' := fun n y => a n * ((n : ℝ) * y ^ (n - 1)))
      hu isOpen_Ioo isPreconnected_Ioo ?_ ?_ h0_mem ?_ hx_mem
    · intro n y _
      have h1 : HasDerivAt (fun y : ℝ => y ^ n) ((n : ℝ) * y ^ (n - 1)) y := hasDerivAt_pow n y
      exact h1.const_mul (a n)
    · intro n y hy
      cases n with
      | zero =>
        simp [u]
      | succ k =>
        simp only [u, Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_pow]
        have hyr : |y| ≤ r := (abs_lt.mpr hy).le
        have hk1 := hbd (k + 1)
        push_cast at hk1 ⊢
        have h2 : (k : ℝ) + 1 + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith
        have h2p : ((k : ℝ) + 1 + 1) ^ m ≤ (2 * ((k : ℝ) + 1)) ^ m :=
          pow_le_pow_left₀ (by positivity) h2 m
        rw [mul_pow] at h2p
        have hykp : |y| ^ k ≤ r ^ k := pow_le_pow_left₀ (abs_nonneg y) hyr k
        have hposk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
        calc |a (k + 1)| * (|(k : ℝ) + 1| * |y| ^ k)
            = |a (k + 1)| * (((k : ℝ) + 1) * |y| ^ k) := by rw [abs_of_nonneg hposk]
          _ ≤ (C * ((k : ℝ) + 1 + 1) ^ m) * (((k : ℝ) + 1) * r ^ k) :=
              mul_le_mul hk1 (mul_le_mul_of_nonneg_left hykp hposk) (by positivity) (by positivity)
          _ ≤ (C * (2 ^ m * ((k : ℝ) + 1) ^ m)) * (((k : ℝ) + 1) * r ^ k) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2p hC) (by positivity)
          _ = C * 2 ^ m * (((k : ℝ) + 1) ^ (m + 1) * r ^ k) := by rw [pow_succ]; ring
    · exact pser_summable ⟨m, C, hC, hbd⟩ (by norm_num)
  have hshift : (∑' n : ℕ, a n * ((n : ℝ) * x ^ (n - 1))) =
      ∑' k : ℕ, ((k + 1 : ℝ) * a (k + 1)) * x ^ k := by
    have hs : Summable (fun n : ℕ => a n * ((n : ℝ) * x ^ (n - 1))) := by
      rw [← summable_nat_add_iff 1]
      have hs2 := pser_summable (polyBound_shift_mul ⟨m, C, hC, hbd⟩) hx
      refine hs2.congr fun k => ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one]
    congr 1; ext k; ring
  rwa [hshift] at hderiv

private lemma pser_eval_zero (a : ℕ → ℝ) : (∑' k : ℕ, a k * (0 : ℝ) ^ k) = a 0 := by
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

/-! ### Coefficients c, h, d, g -/

private noncomputable def cSeq (k : ℕ) : ℝ :=
  (((2 * k).choose k : ℝ) ^ 2 * ((3 * k).choose k : ℝ)) / (108 : ℝ) ^ k

private noncomputable def hSeq (k : ℕ) : ℝ :=
  3 * (harmonic (3 * k) : ℝ) + 2 * (harmonic (2 * k) : ℝ) - 5 * (harmonic k : ℝ)

private noncomputable def dSeq : ℕ → ℝ
  | 0 => 1
  | k + 1 => (((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) / (((k : ℝ) + 1) ^ 2)) * dSeq k

private noncomputable def gSeq (k : ℕ) : ℝ :=
  3 * (harmonic (3 * k) : ℝ) - 3 * (harmonic k : ℝ)

private lemma cSeq_zero : cSeq 0 = 1 := by
  simp [cSeq]

private lemma choose_two_succ (k : ℕ) :
    ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℝ)) =
      2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
  have h1 : (2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial =
      (2 * (k + 1)).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
    have hs : 2 * (k + 1) - (k + 1) = k + 1 := by omega
    rwa [hs] at h
  have h2 : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    have hs : 2 * k - k = k := by omega
    rwa [hs] at h
  have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [e1, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hnat : (2 * (k + 1)).choose (k + 1) * (k + 1) * (k.factorial * k.factorial) =
      2 * (2 * k + 1) * (2 * k).choose k * (k.factorial * k.factorial) := by
    have h1' : (2 * (k + 1)).choose (k + 1) * (k + 1) * (k + 1) * (k.factorial * k.factorial) =
        (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * (k.factorial * k.factorial)) := by
      calc (2 * (k + 1)).choose (k + 1) * (k + 1) * (k + 1) * (k.factorial * k.factorial)
          = (2 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) * ((k + 1) * k.factorial) := by ring
        _ = (2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial := by
            rw [Nat.factorial_succ]
        _ = (2 * (k + 1)).factorial := h1
        _ = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := hfac
        _ = (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by rw [h2]
        _ = (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * (k.factorial * k.factorial)) := by ring
    have hcancel : (k + 1) * ((2 * (k + 1)).choose (k + 1) * (k + 1) * (k.factorial * k.factorial)) =
        (k + 1) * (2 * (2 * k + 1) * (2 * k).choose k * (k.factorial * k.factorial)) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hcancel
  have hpos : 0 < k.factorial * k.factorial := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k)
  have hnat2 : (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k :=
    Nat.eq_of_mul_eq_mul_right hpos hnat
  exact_mod_cast hnat2

private lemma choose_three_succ (k : ℕ) :
    ((3 * (k + 1)).choose (k + 1) : ℝ) * (2 * (k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) =
      3 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * ((3 * k).choose k : ℝ) := by
  have h1 : (3 * (k + 1)).choose (k + 1) * (k + 1).factorial * (2 * (k + 1)).factorial =
      (3 * (k + 1)).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 3 * (k + 1) by omega)
    have hs : 3 * (k + 1) - (k + 1) = 2 * (k + 1) := by omega
    rwa [hs] at h
  have h2 : (3 * k).choose k * k.factorial * (2 * k).factorial = (3 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
    have hs : 3 * k - k = 2 * k := by omega
    rwa [hs] at h
  have hfac3 : (3 * (k + 1)).factorial =
      (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial := by
    have e1 : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
    rw [e1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfac2 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [e1, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have h1' : (k + 1) * ((3 * (k + 1)).choose (k + 1) * (2 * k + 1) * (2 * (k + 1))) *
      (k.factorial * (2 * k).factorial) =
      (k + 1) * (3 * (3 * k + 1) * (3 * k + 2) * (3 * k).choose k) *
      (k.factorial * (2 * k).factorial) := by
    calc (k + 1) * ((3 * (k + 1)).choose (k + 1) * (2 * k + 1) * (2 * (k + 1))) *
            (k.factorial * (2 * k).factorial)
        = (3 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) *
            ((2 * k + 2) * (2 * k + 1) * (2 * k).factorial) := by ring
      _ = (3 * (k + 1)).choose (k + 1) * (k + 1).factorial * (2 * (k + 1)).factorial := by
          rw [Nat.factorial_succ, ← hfac2]
      _ = (3 * (k + 1)).factorial := h1
      _ = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial := hfac3
      _ = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * ((3 * k).choose k * k.factorial * (2 * k).factorial) := by
          rw [h2]
      _ = (k + 1) * (3 * (3 * k + 1) * (3 * k + 2) * (3 * k).choose k) *
            (k.factorial * (2 * k).factorial) := by ring
  have hpos : 0 < k.factorial * (2 * k).factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (2 * k))
  have hnat1 := Nat.eq_of_mul_eq_mul_right hpos h1'
  have hnat2 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hnat1
  exact_mod_cast hnat2

private lemma cSeq_succ (k : ℕ) :
    cSeq (k + 1) =
      (((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) / (((k : ℝ) + 1) ^ 3)) * cSeq k := by
  unfold cSeq
  have h2 := choose_two_succ k
  have h3 := choose_three_succ k
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2k1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h108 : (108 : ℝ) ^ k ≠ 0 := by positivity
  have hc2 : ((2 * (k + 1)).choose (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) / ((k : ℝ) + 1) := by
    rw [eq_div_iff hk1]; exact h2
  have hc3 : ((3 * (k + 1)).choose (k + 1) : ℝ) =
      3 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * ((3 * k).choose k : ℝ) /
        ((2 * (k : ℝ) + 1) * (2 * ((k : ℝ) + 1))) := by
    rw [eq_div_iff (mul_ne_zero h2k1 (by positivity))]; linarith
  rw [hc2, hc3, pow_succ]
  field_simp
  ring

private lemma cSeq_pos (k : ℕ) : 0 < cSeq k := by
  induction k with
  | zero => rw [cSeq_zero]; positivity
  | succ k ih =>
    rw [cSeq_succ]
    positivity

private lemma cSeq_le_one (k : ℕ) : cSeq k ≤ 1 := by
  induction k with
  | zero => rw [cSeq_zero]
  | succ k ih =>
    rw [cSeq_succ]
    have hnum : ((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) ≤ ((k : ℝ) + 1) ^ 3 := by
      have h1 : (k : ℝ) + 1 / 2 ≤ (k : ℝ) + 1 := by linarith
      have h2 : (k : ℝ) + 1 / 3 ≤ (k : ℝ) + 1 := by linarith
      have h3 : (k : ℝ) + 2 / 3 ≤ (k : ℝ) + 1 := by linarith
      have h12 : ((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 3) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      calc ((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3)
          ≤ (((k : ℝ) + 1) * ((k : ℝ) + 1)) * ((k : ℝ) + 1) :=
            mul_le_mul h12 h3 (by positivity) (by positivity)
        _ = ((k : ℝ) + 1) ^ 3 := by ring
    have hratio : ((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) / ((k : ℝ) + 1) ^ 3 ≤ 1 :=
      (div_le_one (by positivity)).mpr hnum
    calc _ ≤ 1 * cSeq k := mul_le_mul_of_nonneg_right hratio (cSeq_pos k).le
      _ ≤ 1 := by linarith

private lemma hSeq_zero : hSeq 0 = 0 := by
  simp [hSeq]

private lemma harmonic_cast_succ (n : ℕ) :
    (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + 1 / ((n : ℝ) + 1) := by
  rw [harmonic_succ]
  push_cast
  rw [one_div]

private lemma hSeq_succ (k : ℕ) :
    hSeq (k + 1) - hSeq k =
      1 / ((k : ℝ) + 1 / 2) + 1 / ((k : ℝ) + 1 / 3) + 1 / ((k : ℝ) + 2 / 3) - 3 / ((k : ℝ) + 1) := by
  unfold hSeq
  have h3 : 3 * (k + 1) = ((3 * k + 1) + 1) + 1 := by omega
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h3, h2, harmonic_cast_succ, harmonic_cast_succ, harmonic_cast_succ,
      harmonic_cast_succ, harmonic_cast_succ, harmonic_cast_succ]
  push_cast
  have hp1 : (3 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hp2 : (3 * (k : ℝ) + 2) ≠ 0 := by positivity
  have hp3 : (3 * (k : ℝ) + 3) ≠ 0 := by positivity
  have hp4 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hp5 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  have hp6 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hp7 : ((k : ℝ) + 1 / 2) ≠ 0 := by positivity
  have hp8 : ((k : ℝ) + 1 / 3) ≠ 0 := by positivity
  have hp9 : ((k : ℝ) + 2 / 3) ≠ 0 := by positivity
  field_simp
  ring

private lemma hSeq_nonneg_and_le (k : ℕ) : 0 ≤ hSeq k ∧ hSeq k ≤ 6 * (k : ℝ) := by
  induction k with
  | zero => simp [hSeq_zero]
  | succ k ih =>
    have hstep := hSeq_succ k
    have hlo : 0 ≤ hSeq (k + 1) - hSeq k := by
      rw [hstep]
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1 / 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1 / 3) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h3 : 1 / ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 2 / 3) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h3e : 3 / ((k : ℝ) + 1) = 3 * (1 / ((k : ℝ) + 1)) := by ring
      linarith
    have hhi : hSeq (k + 1) - hSeq k ≤ 6 := by
      rw [hstep]
      rcases k with _ | k'
      · norm_num
      · have hk1 : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
        have a1 : 1 / (((k' + 1 : ℕ) : ℝ) + 1 / 2) ≤ 1 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have a2 : 1 / (((k' + 1 : ℕ) : ℝ) + 1 / 3) ≤ 1 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have a3 : 1 / (((k' + 1 : ℕ) : ℝ) + 2 / 3) ≤ 1 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have a4 : (0 : ℝ) ≤ 3 / (((k' + 1 : ℕ) : ℝ) + 1) := by positivity
        linarith
    push_cast
    constructor <;> linarith

private lemma dSeq_pos (k : ℕ) : 0 < dSeq k := by
  induction k with
  | zero => simp [dSeq]
  | succ k ih => simp only [dSeq]; positivity

private lemma dSeq_le_one (k : ℕ) : dSeq k ≤ 1 := by
  induction k with
  | zero => simp [dSeq]
  | succ k ih =>
    simp only [dSeq]
    have hnum : ((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) ≤ ((k : ℝ) + 1) ^ 2 := by
      have h1 : (k : ℝ) + 1 / 3 ≤ (k : ℝ) + 1 := by linarith
      have h2 : (k : ℝ) + 2 / 3 ≤ (k : ℝ) + 1 := by linarith
      nlinarith
    have hratio : ((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) / ((k : ℝ) + 1) ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr hnum
    calc _ ≤ 1 * dSeq k := mul_le_mul_of_nonneg_right hratio (dSeq_pos k).le
      _ ≤ 1 := by linarith

private lemma gSeq_zero : gSeq 0 = 0 := by
  simp [gSeq]

private lemma gSeq_succ (k : ℕ) :
    gSeq (k + 1) - gSeq k =
      1 / ((k : ℝ) + 1 / 3) + 1 / ((k : ℝ) + 2 / 3) - 2 / ((k : ℝ) + 1) := by
  unfold gSeq
  have h3 : 3 * (k + 1) = ((3 * k + 1) + 1) + 1 := by omega
  rw [h3, harmonic_cast_succ, harmonic_cast_succ, harmonic_cast_succ, harmonic_cast_succ]
  push_cast
  have hp1 : (3 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hp2 : (3 * (k : ℝ) + 2) ≠ 0 := by positivity
  have hp3 : (3 * (k : ℝ) + 3) ≠ 0 := by positivity
  have hp4 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hp5 : ((k : ℝ) + 1 / 3) ≠ 0 := by positivity
  have hp6 : ((k : ℝ) + 2 / 3) ≠ 0 := by positivity
  field_simp
  ring

private lemma gSeq_nonneg_and_le (k : ℕ) : 0 ≤ gSeq k ∧ gSeq k ≤ 5 * (k : ℝ) := by
  induction k with
  | zero => simp [gSeq_zero]
  | succ k ih =>
    have hstep := gSeq_succ k
    have hlo : 0 ≤ gSeq (k + 1) - gSeq k := by
      rw [hstep]
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1 / 3) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 2 / 3) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2e : 2 / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
      linarith
    have hhi : gSeq (k + 1) - gSeq k ≤ 5 := by
      rw [hstep]
      have h1 : 1 / ((k : ℝ) + 1 / 3) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h2 : 1 / ((k : ℝ) + 2 / 3) ≤ 3 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h3 : (0 : ℝ) ≤ 2 / ((k : ℝ) + 1) := by positivity
      linarith
    push_cast
    constructor <;> linarith

private lemma polyBound_cSeq : PolyBound cSeq :=
  ⟨0, 1, by norm_num, fun k => by
    rw [abs_of_pos (cSeq_pos k), pow_zero, mul_one]; exact cSeq_le_one k⟩

private lemma polyBound_chSeq : PolyBound (fun k => cSeq k * hSeq k) :=
  ⟨1, 6, by norm_num, fun k => by
    have h0 := hSeq_nonneg_and_le k
    rw [abs_of_nonneg (mul_nonneg (cSeq_pos k).le h0.1), pow_one]
    calc cSeq k * hSeq k ≤ 1 * (6 * (k : ℝ)) :=
          mul_le_mul (cSeq_le_one k) h0.2 h0.1 (by norm_num)
      _ ≤ 6 * ((k : ℝ) + 1) := by linarith⟩

private lemma polyBound_dSeq : PolyBound dSeq :=
  ⟨0, 1, by norm_num, fun k => by
    rw [abs_of_pos (dSeq_pos k), pow_zero, mul_one]; exact dSeq_le_one k⟩

private lemma polyBound_dgSeq : PolyBound (fun k => dSeq k * gSeq k) :=
  ⟨1, 5, by norm_num, fun k => by
    have h0 := gSeq_nonneg_and_le k
    rw [abs_of_nonneg (mul_nonneg (dSeq_pos k).le h0.1), pow_one]
    calc dSeq k * gSeq k ≤ 1 * (5 * (k : ℝ)) :=
          mul_le_mul (dSeq_le_one k) h0.2 h0.1 (by norm_num)
      _ ≤ 5 * ((k : ℝ) + 1) := by linarith⟩

private lemma polyBound_mul_nat {a : ℕ → ℝ} (ha : PolyBound a) :
    PolyBound (fun k => (k : ℝ) * a k) := by
  rcases ha with ⟨m, C, hC, hbd⟩
  refine ⟨m + 1, C, hC, fun k => ?_⟩
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  calc (k : ℝ) * |a k| ≤ ((k : ℝ) + 1) * (C * ((k : ℝ) + 1) ^ m) :=
        mul_le_mul (by linarith) (hbd k) (abs_nonneg _) (by positivity)
    _ = C * ((k : ℝ) + 1) ^ (m + 1) := by rw [pow_succ]; ring

private lemma polyBound_mul_nat_sub1 {a : ℕ → ℝ} (ha : PolyBound a) :
    PolyBound (fun k => (k : ℝ) * ((k : ℝ) - 1) * a k) := by
  rcases ha with ⟨m, C, hC, hbd⟩
  refine ⟨m + 2, C, hC, fun k => ?_⟩
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  have hk1 : |(k : ℝ) - 1| ≤ (k : ℝ) + 1 := by
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  calc (k : ℝ) * |(k : ℝ) - 1| * |a k|
      ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) * (C * ((k : ℝ) + 1) ^ m) :=
        mul_le_mul (mul_le_mul (by linarith) hk1 (abs_nonneg _) (by positivity))
          (hbd k) (abs_nonneg _) (by positivity)
    _ = C * ((k : ℝ) + 1) ^ (m + 2) := by rw [pow_add]; ring

private lemma polyBound_mul_nat_sub12 {a : ℕ → ℝ} (ha : PolyBound a) :
    PolyBound (fun k => (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * a k) := by
  rcases ha with ⟨m, C, hC, hbd⟩
  refine ⟨m + 3, C, hC, fun k => ?_⟩
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  have hprod : (k : ℝ) * |(k : ℝ) - 1| * |(k : ℝ) - 2| ≤ ((k : ℝ) + 1) ^ 3 := by
    rcases k with _ | _ | k'
    · norm_num
    · norm_num
    · have h1 : |(((k' + 2 : ℕ) : ℝ)) - 1| ≤ ((k' + 2 : ℕ) : ℝ) + 1 := by
        rw [abs_le]; push_cast; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k']
      have h2 : |(((k' + 2 : ℕ) : ℝ)) - 2| ≤ ((k' + 2 : ℕ) : ℝ) + 1 := by
        rw [abs_le]; push_cast; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k']
      have h0 : (((k' + 2 : ℕ) : ℝ)) ≤ ((k' + 2 : ℕ) : ℝ) + 1 := by linarith
      calc (((k' + 2 : ℕ) : ℝ)) * |(((k' + 2 : ℕ) : ℝ)) - 1| * |(((k' + 2 : ℕ) : ℝ)) - 2|
          ≤ (((k' + 2 : ℕ) : ℝ) + 1) * (((k' + 2 : ℕ) : ℝ) + 1) * (((k' + 2 : ℕ) : ℝ) + 1) :=
            mul_le_mul (mul_le_mul h0 h1 (abs_nonneg _) (by positivity)) h2 (abs_nonneg _) (by positivity)
        _ = (((k' + 2 : ℕ) : ℝ) + 1) ^ 3 := by ring
  calc (k : ℝ) * |(k : ℝ) - 1| * |(k : ℝ) - 2| * |a k|
      ≤ ((k : ℝ) + 1) ^ 3 * (C * ((k : ℝ) + 1) ^ m) :=
        mul_le_mul hprod (hbd k) (abs_nonneg _) (by positivity)
    _ = C * ((k : ℝ) + 1) ^ (m + 3) := by rw [pow_add]; ring

/-! ### The functions Y0, Y1t, Y1, F0, F1t, f0, f1 -/

private noncomputable def Y0 (x : ℝ) : ℝ := ∑' k : ℕ, cSeq k * x ^ k
private noncomputable def Y1t (x : ℝ) : ℝ := ∑' k : ℕ, (cSeq k * hSeq k) * x ^ k
private noncomputable def Y1 (x : ℝ) : ℝ :=
  Y0 x * Real.log |x| + Y1t x - Real.log 108 * Y0 x

private noncomputable def F0 (z : ℝ) : ℝ := ∑' k : ℕ, dSeq k * z ^ k
private noncomputable def F1t (z : ℝ) : ℝ := ∑' k : ℕ, (dSeq k * gSeq k) * z ^ k

private noncomputable def f0 (b : ℝ) : ℝ := F0 (-b)
private noncomputable def f1 (b : ℝ) : ℝ :=
  -f0 b * Real.log b - F1t (-b) + Real.log 27 * f0 b

private noncomputable def pserD1 (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℝ) * a (k + 1)) * x ^ k

private noncomputable def pserD2 (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (((k + 1 : ℝ) * ((k + 2 : ℝ) * a (k + 2)))) * x ^ k

private noncomputable def pserD3 (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (((k + 1 : ℝ) * ((k + 2 : ℝ) * ((k + 3 : ℝ) * a (k + 3))))) * x ^ k

private lemma pser_hasDerivAt_1 {a : ℕ → ℝ} (ha : PolyBound a) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun y => ∑' k : ℕ, a k * y ^ k) (pserD1 a x) x :=
  pser_hasDerivAt ha hx

private lemma pser_hasDerivAt_2 {a : ℕ → ℝ} (ha : PolyBound a) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (pserD1 a) (pserD2 a x) x := by
  have h := pser_hasDerivAt (polyBound_shift_mul ha) hx
  refine h.congr_deriv ?_
  unfold pserD2
  congr 1; ext k; push_cast; ring

private lemma pser_hasDerivAt_3 {a : ℕ → ℝ} (ha : PolyBound a) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (pserD2 a) (pserD3 a x) x := by
  have ha2 : PolyBound (fun k => ((k + 1 : ℝ) * ((k + 2 : ℝ) * a (k + 2)))) := by
    have h := polyBound_shift_mul (polyBound_shift_mul ha)
    rcases h with ⟨m, C, hC, hbd⟩
    refine ⟨m, C, hC, fun k => ?_⟩
    convert hbd k using 2; push_cast; ring
  have h := pser_hasDerivAt ha2 hx
  refine h.congr_deriv ?_
  unfold pserD3
  congr 1; ext k; push_cast; ring

private lemma x_mul_pserD1 {a : ℕ → ℝ} (ha : PolyBound a) {x : ℝ} (hx : |x| < 1) :
    x * pserD1 a x = ∑' k : ℕ, ((k : ℝ) * a k) * x ^ k := by
  unfold pserD1
  rw [← tsum_mul_left]
  have hs := pser_summable (polyBound_mul_nat ha) hx
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add, pow_succ, Nat.cast_add, Nat.cast_one]
  congr 1; ext k; ring

private lemma x2_mul_pserD2 {a : ℕ → ℝ} (ha : PolyBound a) {x : ℝ} (hx : |x| < 1) :
    x ^ 2 * pserD2 a x = ∑' k : ℕ, ((k : ℝ) * ((k : ℝ) - 1) * a k) * x ^ k := by
  unfold pserD2
  rw [← tsum_mul_left]
  have hs := pser_summable (polyBound_mul_nat_sub1 ha) hx
  rw [hs.tsum_eq_zero_add]
  have hs1 := (summable_nat_add_iff 1).mpr hs
  rw [hs1.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one, sub_self, mul_zero]
  congr 1; ext k; rw [pow_succ, pow_succ]; ring

private lemma x3_mul_pserD3 {a : ℕ → ℝ} (ha : PolyBound a) {x : ℝ} (hx : |x| < 1) :
    x ^ 3 * pserD3 a x = ∑' k : ℕ, ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * a k) * x ^ k := by
  unfold pserD3
  rw [← tsum_mul_left]
  have hs := pser_summable (polyBound_mul_nat_sub12 ha) hx
  rw [hs.tsum_eq_zero_add]
  have hs1 := (summable_nat_add_iff 1).mpr hs
  rw [hs1.tsum_eq_zero_add]
  have hs2 := (summable_nat_add_iff 1).mpr hs1
  rw [hs2.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one, sub_self, mul_zero]
  have hz2 : ((1 : ℝ) + 1 - 2) = 0 := by norm_num
  rw [hz2]
  simp only [mul_zero, zero_mul, zero_add]
  congr 1; ext k; rw [pow_succ, pow_succ, pow_succ]; ring

-- Helper: z * pserD2 a z + pserD1 a z = ∑' k, ((k+1)^2 * a(k+1)) * z^k
private lemma pser_L2_head {a : ℕ → ℝ} (ha : PolyBound a) {z : ℝ} (hz : |z| < 1) :
    z * pserD2 a z + pserD1 a z = ∑' k : ℕ, (((k : ℝ) + 1) ^ 2 * a (k + 1)) * z ^ k := by
  have hs1 := pser_summable (polyBound_shift_mul ha) hz
  have hs2 := pser_summable (polyBound_mul_nat (polyBound_shift_mul ha)) hz
  have hzD2 : z * pserD2 a z = ∑' k : ℕ, ((k : ℝ) * ((k + 1 : ℝ) * a (k + 1))) * z ^ k := by
    have h := x_mul_pserD1 (polyBound_shift_mul ha) hz
    convert h using 1
    unfold pserD2 pserD1
    congr 1; congr 1; ext k; push_cast; ring
  rw [hzD2, pserD1, ← hs2.tsum_add hs1]
  congr 1; ext k; ring

-- Helper: z^2 * pserD2 a z + 2*z * pserD1 a z + 2/9 * S(z) = ∑' k, ((k+1/3)(k+2/3) a(k)) z^k
private lemma pser_L2_tail {a : ℕ → ℝ} (ha : PolyBound a) {z : ℝ} (hz : |z| < 1) :
    z ^ 2 * pserD2 a z + 2 * (z * pserD1 a z) + 2 / 9 * (∑' k : ℕ, a k * z ^ k) =
      ∑' k : ℕ, (((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) * a k) * z ^ k := by
  rw [x2_mul_pserD2 ha hz, x_mul_pserD1 ha hz, ← tsum_mul_left, ← tsum_mul_left]
  have s0 := (pser_summable ha hz).mul_left (2 / 9 : ℝ)
  have s1 := (pser_summable (polyBound_mul_nat ha) hz).mul_left (2 : ℝ)
  have s2 := pser_summable (polyBound_mul_nat_sub1 ha) hz
  rw [← s2.tsum_add s1, ← (s2.add s1).tsum_add s0]
  congr 1; ext k; ring

private lemma F0_ode {z : ℝ} (hz : |z| < 1) :
    z * (1 - z) * pserD2 dSeq z + (1 - 2 * z) * pserD1 dSeq z - 2 / 9 * F0 z = 0 := by
  have hd := polyBound_dSeq
  have hAB : z * (1 - z) * pserD2 dSeq z + (1 - 2 * z) * pserD1 dSeq z - 2 / 9 * F0 z =
      (z * pserD2 dSeq z + pserD1 dSeq z) -
      (z ^ 2 * pserD2 dSeq z + 2 * (z * pserD1 dSeq z) + 2 / 9 * F0 z) := by ring
  rw [hAB, F0, pser_L2_head hd hz, pser_L2_tail hd hz]
  suffices h : (∑' k : ℕ, (((k : ℝ) + 1) ^ 2 * dSeq (k + 1)) * z ^ k) =
      ∑' k : ℕ, (((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) * dSeq k) * z ^ k by linarith
  congr 1; ext k
  simp only [dSeq]
  have hk1 : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  field_simp

private lemma F1t_ode {z : ℝ} (hz : |z| < 1) :
    z * (1 - z) * pserD2 (fun k => dSeq k * gSeq k) z +
      (1 - 2 * z) * pserD1 (fun k => dSeq k * gSeq k) z - 2 / 9 * F1t z +
      2 * (1 - z) * pserD1 dSeq z - F0 z = 0 := by
  have hd := polyBound_dSeq
  have hdg := polyBound_dgSeq
  have hAB : z * (1 - z) * pserD2 (fun k => dSeq k * gSeq k) z +
      (1 - 2 * z) * pserD1 (fun k => dSeq k * gSeq k) z - 2 / 9 * F1t z +
      2 * (1 - z) * pserD1 dSeq z - F0 z =
      ((z * pserD2 (fun k => dSeq k * gSeq k) z + pserD1 (fun k => dSeq k * gSeq k) z) +
        2 * pserD1 dSeq z) -
      ((z ^ 2 * pserD2 (fun k => dSeq k * gSeq k) z +
        2 * (z * pserD1 (fun k => dSeq k * gSeq k) z) + 2 / 9 * F1t z) +
        (2 * (z * pserD1 dSeq z) + F0 z)) := by ring
  rw [hAB, F1t, F0, pser_L2_head hdg hz, pser_L2_tail hdg hz, x_mul_pserD1 hd hz]
  have hL : (∑' k : ℕ, (((k : ℝ) + 1) ^ 2 * (dSeq (k + 1) * gSeq (k + 1))) * z ^ k) +
      2 * pserD1 dSeq z =
      ∑' k : ℕ, (((k : ℝ) + 1) ^ 2 * (dSeq (k + 1) * gSeq (k + 1)) +
        2 * ((k : ℝ) + 1) * dSeq (k + 1)) * z ^ k := by
    unfold pserD1
    rw [← tsum_mul_left]
    have s1 : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 2 * (dSeq (k + 1) * gSeq (k + 1))) * z ^ k) := by
      have s := (pser_summable (polyBound_mul_nat (polyBound_shift_mul hdg)) hz).add
        (pser_summable (polyBound_shift_mul hdg) hz)
      refine s.congr fun k => ?_; ring
    have s2 := (pser_summable (polyBound_shift_mul hd) hz).mul_left (2 : ℝ)
    rw [← s1.tsum_add s2]
    congr 1; ext k; ring
  have hR : (∑' k : ℕ, (((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) * (dSeq k * gSeq k)) * z ^ k) +
      (2 * (∑' k : ℕ, ((k : ℝ) * dSeq k) * z ^ k) + ∑' k : ℕ, dSeq k * z ^ k) =
      ∑' k : ℕ, (((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) * (dSeq k * gSeq k) +
        (2 * (k : ℝ) + 1) * dSeq k) * z ^ k := by
    rw [← tsum_mul_left]
    have s0 := pser_summable hd hz
    have s1 := (pser_summable (polyBound_mul_nat hd) hz).mul_left (2 : ℝ)
    have s2 : Summable (fun k : ℕ => (((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) * (dSeq k * gSeq k)) * z ^ k) := by
      have s := ((pser_summable (polyBound_mul_nat_sub1 hdg) hz).add
        ((pser_summable (polyBound_mul_nat hdg) hz).mul_left (2 : ℝ))).add
        ((pser_summable hdg hz).mul_left (2 / 9 : ℝ))
      refine s.congr fun k => ?_; ring
    rw [← s1.tsum_add s0, ← s2.tsum_add (s1.add s0)]
    congr 1; ext k; ring
  rw [hL, hR]
  suffices h : (∑' k : ℕ, (((k : ℝ) + 1) ^ 2 * (dSeq (k + 1) * gSeq (k + 1)) +
        2 * ((k : ℝ) + 1) * dSeq (k + 1)) * z ^ k) =
      ∑' k : ℕ, (((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) * (dSeq k * gSeq k) +
        (2 * (k : ℝ) + 1) * dSeq k) * z ^ k by linarith
  congr 1; ext k
  have hgk := gSeq_succ k
  have hg : gSeq (k + 1) = gSeq k + (1 / ((k : ℝ) + 1 / 3) + 1 / ((k : ℝ) + 2 / 3) - 2 / ((k : ℝ) + 1)) := by
    linarith
  rw [hg]
  simp only [dSeq]
  have hp1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hp2 : (k : ℝ) + 1 / 3 ≠ 0 := by positivity
  have hp3 : (k : ℝ) + 2 / 3 ≠ 0 := by positivity
  field_simp
  ring

-- Helper for 3rd-order ODE:
-- x^2 * S''' + 3*x * S'' + S' = ∑' k, (k+1)^3 * a(k+1) * x^k
private lemma pser_M3_head {a : ℕ → ℝ} (ha : PolyBound a) {x : ℝ} (hx : |x| < 1) :
    x ^ 2 * pserD3 a x + 3 * x * pserD2 a x + pserD1 a x =
      ∑' k : ℕ, (((k : ℝ) + 1) ^ 3 * a (k + 1)) * x ^ k := by
  have ha1 := polyBound_shift_mul ha
  have hs0 := pser_summable ha1 hx
  have hs1 := (pser_summable (polyBound_mul_nat ha1) hx).mul_left (3 : ℝ)
  have hs2 := pser_summable (polyBound_mul_nat_sub1 ha1) hx
  have h2 : x ^ 2 * pserD3 a x = ∑' k : ℕ, ((k : ℝ) * ((k : ℝ) - 1) * (((k : ℝ) + 1) * a (k + 1))) * x ^ k := by
    have h := x2_mul_pserD2 ha1 hx
    convert h using 1
    unfold pserD3 pserD2
    congr 1; congr 1; ext k; push_cast; ring
  have h1 : 3 * x * pserD2 a x = ∑' k : ℕ, (3 : ℝ) * (((k : ℝ) * (((k : ℝ) + 1) * a (k + 1))) * x ^ k) := by
    have h := x_mul_pserD1 ha1 hx
    rw [show 3 * x * pserD2 a x = 3 * (x * pserD2 a x) by ring, tsum_mul_left]
    congr 1
    convert h using 1
    unfold pserD2 pserD1
    congr 1; congr 1; ext k; push_cast; ring
  rw [h2, h1, pserD1, ← hs2.tsum_add hs1, ← (hs2.add hs1).tsum_add hs0]
  congr 1; ext k; ring

-- Helper: x^3 * S''' + 9/2 * x^2 * S'' + 29/9 * x * S' + 1/9 * S = ∑' k, (k+1/2)(k+1/3)(k+2/3) a(k) x^k
private lemma pser_M3_tail {a : ℕ → ℝ} (ha : PolyBound a) {x : ℝ} (hx : |x| < 1) :
    x ^ 3 * pserD3 a x + 9 / 2 * (x ^ 2 * pserD2 a x) + 29 / 9 * (x * pserD1 a x) +
      1 / 9 * (∑' k : ℕ, a k * x ^ k) =
      ∑' k : ℕ, (((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) * a k) * x ^ k := by
  rw [x3_mul_pserD3 ha hx, x2_mul_pserD2 ha hx, x_mul_pserD1 ha hx,
      ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  have s0 := (pser_summable ha hx).mul_left (1 / 9 : ℝ)
  have s1 := (pser_summable (polyBound_mul_nat ha) hx).mul_left (29 / 9 : ℝ)
  have s2 := (pser_summable (polyBound_mul_nat_sub1 ha) hx).mul_left (9 / 2 : ℝ)
  have s3 := pser_summable (polyBound_mul_nat_sub12 ha) hx
  rw [← s3.tsum_add s2, ← (s3.add s2).tsum_add s1, ← ((s3.add s2).add s1).tsum_add s0]
  congr 1; ext k; ring

private lemma Y0_ode {x : ℝ} (hx : |x| < 1) :
    x ^ 2 * (1 - x) * pserD3 cSeq x + x * (3 - 9 / 2 * x) * pserD2 cSeq x +
      (1 - 29 / 9 * x) * pserD1 cSeq x - 1 / 9 * Y0 x = 0 := by
  have hc := polyBound_cSeq
  have hAB : x ^ 2 * (1 - x) * pserD3 cSeq x + x * (3 - 9 / 2 * x) * pserD2 cSeq x +
      (1 - 29 / 9 * x) * pserD1 cSeq x - 1 / 9 * Y0 x =
      (x ^ 2 * pserD3 cSeq x + 3 * x * pserD2 cSeq x + pserD1 cSeq x) -
      (x ^ 3 * pserD3 cSeq x + 9 / 2 * (x ^ 2 * pserD2 cSeq x) +
        29 / 9 * (x * pserD1 cSeq x) + 1 / 9 * Y0 x) := by ring
  rw [hAB, Y0, pser_M3_head hc hx, pser_M3_tail hc hx]
  suffices h : (∑' k : ℕ, (((k : ℝ) + 1) ^ 3 * cSeq (k + 1)) * x ^ k) =
      ∑' k : ℕ, (((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) * cSeq k) * x ^ k by
    linarith
  congr 1; ext k
  rw [cSeq_succ]
  have hk1 : ((k : ℝ) + 1) ^ 3 ≠ 0 := by positivity
  field_simp

private lemma Y1t_ode {x : ℝ} (hx : |x| < 1) :
    x ^ 2 * (1 - x) * pserD3 (fun k => cSeq k * hSeq k) x +
      x * (3 - 9 / 2 * x) * pserD2 (fun k => cSeq k * hSeq k) x +
      (1 - 29 / 9 * x) * pserD1 (fun k => cSeq k * hSeq k) x - 1 / 9 * Y1t x +
      3 * x * (1 - x) * pserD2 cSeq x + (3 - 6 * x) * pserD1 cSeq x - 13 / 18 * Y0 x = 0 := by
  have hc := polyBound_cSeq
  have hch := polyBound_chSeq
  have hAB : x ^ 2 * (1 - x) * pserD3 (fun k => cSeq k * hSeq k) x +
      x * (3 - 9 / 2 * x) * pserD2 (fun k => cSeq k * hSeq k) x +
      (1 - 29 / 9 * x) * pserD1 (fun k => cSeq k * hSeq k) x - 1 / 9 * Y1t x +
      3 * x * (1 - x) * pserD2 cSeq x + (3 - 6 * x) * pserD1 cSeq x - 13 / 18 * Y0 x =
      ((x ^ 2 * pserD3 (fun k => cSeq k * hSeq k) x +
        3 * x * pserD2 (fun k => cSeq k * hSeq k) x +
        pserD1 (fun k => cSeq k * hSeq k) x) +
        3 * (x * pserD2 cSeq x + pserD1 cSeq x)) -
      ((x ^ 3 * pserD3 (fun k => cSeq k * hSeq k) x +
        9 / 2 * (x ^ 2 * pserD2 (fun k => cSeq k * hSeq k) x) +
        29 / 9 * (x * pserD1 (fun k => cSeq k * hSeq k) x) + 1 / 9 * Y1t x) +
        (3 * (x ^ 2 * pserD2 cSeq x) + 6 * (x * pserD1 cSeq x) + 13 / 18 * Y0 x)) := by ring
  rw [hAB, Y1t, Y0, pser_M3_head hch hx, pser_M3_tail hch hx,
      pser_L2_head hc hx, x2_mul_pserD2 hc hx, x_mul_pserD1 hc hx]
  have hL : (∑' k : ℕ, (((k : ℝ) + 1) ^ 3 * (cSeq (k + 1) * hSeq (k + 1))) * x ^ k) +
      3 * (∑' k : ℕ, (((k : ℝ) + 1) ^ 2 * cSeq (k + 1)) * x ^ k) =
      ∑' k : ℕ, (((k : ℝ) + 1) ^ 3 * (cSeq (k + 1) * hSeq (k + 1)) +
        3 * ((k : ℝ) + 1) ^ 2 * cSeq (k + 1)) * x ^ k := by
    rw [← tsum_mul_left]
    have s1 : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 3 * (cSeq (k + 1) * hSeq (k + 1))) * x ^ k) := by
      have ha1 := polyBound_shift_mul hch
      have s := ((pser_summable (polyBound_mul_nat_sub1 ha1) hx).add
        ((pser_summable (polyBound_mul_nat ha1) hx).mul_left (3 : ℝ))).add
        (pser_summable ha1 hx)
      refine s.congr fun k => ?_; ring
    have s2 : Summable (fun k : ℕ => (3 : ℝ) * ((((k : ℝ) + 1) ^ 2 * cSeq (k + 1)) * x ^ k)) := by
      have ha1 := polyBound_shift_mul hc
      have s := ((pser_summable (polyBound_mul_nat ha1) hx).add (pser_summable ha1 hx)).mul_left (3 : ℝ)
      refine s.congr fun k => ?_; ring
    rw [← s1.tsum_add s2]
    congr 1; ext k; ring
  have hR : (∑' k : ℕ, (((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) *
        (cSeq k * hSeq k)) * x ^ k) +
      (3 * (∑' k : ℕ, ((k : ℝ) * ((k : ℝ) - 1) * cSeq k) * x ^ k) +
        6 * (∑' k : ℕ, ((k : ℝ) * cSeq k) * x ^ k) +
        13 / 18 * (∑' k : ℕ, cSeq k * x ^ k)) =
      ∑' k : ℕ, (((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) * (cSeq k * hSeq k) +
        (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 13 / 18) * cSeq k) * x ^ k := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    have s0 := (pser_summable hc hx).mul_left (13 / 18 : ℝ)
    have s1 := (pser_summable (polyBound_mul_nat hc) hx).mul_left (6 : ℝ)
    have s2 := (pser_summable (polyBound_mul_nat_sub1 hc) hx).mul_left (3 : ℝ)
    have s3 : Summable (fun k : ℕ => (((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) *
        (cSeq k * hSeq k)) * x ^ k) := by
      have s := (((pser_summable (polyBound_mul_nat_sub12 hch) hx).add
        ((pser_summable (polyBound_mul_nat_sub1 hch) hx).mul_left (9 / 2 : ℝ))).add
        ((pser_summable (polyBound_mul_nat hch) hx).mul_left (29 / 9 : ℝ))).add
        ((pser_summable hch hx).mul_left (1 / 9 : ℝ))
      refine s.congr fun k => ?_; ring
    rw [← s2.tsum_add s1, ← (s2.add s1).tsum_add s0, ← s3.tsum_add ((s2.add s1).add s0)]
    congr 1; ext k; ring
  rw [hL, hR]
  suffices h : (∑' k : ℕ, (((k : ℝ) + 1) ^ 3 * (cSeq (k + 1) * hSeq (k + 1)) +
        3 * ((k : ℝ) + 1) ^ 2 * cSeq (k + 1)) * x ^ k) =
      ∑' k : ℕ, (((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) * (cSeq k * hSeq k) +
        (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 13 / 18) * cSeq k) * x ^ k by linarith
  congr 1; ext k
  have hhk := hSeq_succ k
  have hh : hSeq (k + 1) = hSeq k +
      (1 / ((k : ℝ) + 1 / 2) + 1 / ((k : ℝ) + 1 / 3) + 1 / ((k : ℝ) + 2 / 3) - 3 / ((k : ℝ) + 1)) := by
    linarith
  rw [hh, cSeq_succ]
  have hp1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hp2 : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hp3 : (k : ℝ) + 1 / 3 ≠ 0 := by positivity
  have hp4 : (k : ℝ) + 2 / 3 ≠ 0 := by positivity
  field_simp
  ring

/-! ### Derivatives and ODEs for f0, f1 on (0, 1) and Y0, Y1 on (-1, 0) -/

private lemma f0_pos_on {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 5) : 0 < f0 b := by
  have hb_abs : |-b| < 1 := by rw [abs_neg, abs_of_pos hb0]; linarith
  have hs := pser_summable polyBound_dSeq hb_abs
  unfold f0 F0
  rw [hs.tsum_eq_zero_add]
  have hd0 : dSeq 0 = 1 := rfl
  rw [hd0, pow_zero, mul_one]
  have htail : |∑' k : ℕ, dSeq (k + 1) * (-b) ^ (k + 1)| ≤ b / (1 - b) := by
    have hs' := (summable_nat_add_iff 1).mpr hs
    have hg : Summable (fun k : ℕ => b * b ^ k) :=
      (summable_geometric_of_lt_one hb0.le (by linarith)).mul_left b
    have hnorm : Summable (fun k : ℕ => ‖dSeq (k + 1) * (-b) ^ (k + 1)‖) := hs'.norm
    calc |∑' k : ℕ, dSeq (k + 1) * (-b) ^ (k + 1)|
        = ‖∑' k : ℕ, dSeq (k + 1) * (-b) ^ (k + 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖dSeq (k + 1) * (-b) ^ (k + 1)‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' k : ℕ, b * b ^ k := by
          refine hnorm.tsum_le_tsum (fun k => ?_) hg
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos hb0,
              abs_of_pos (dSeq_pos (k + 1)), pow_succ']
          simpa [one_mul] using
            mul_le_mul_of_nonneg_right (dSeq_le_one (k + 1)) (by positivity : (0 : ℝ) ≤ b * b ^ k)
      _ = b * (1 - b)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hb0.le (by linarith)]
      _ = b / (1 - b) := by rw [div_eq_mul_inv]
  have hlt : b / (1 - b) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have habs := abs_le.mp htail
  linarith

/-! ### Part 2: Wronskian uniqueness (2nd and 3rd order) and cubic ODE invariance -/

private lemma eq_const_of_hasDerivAt_zero_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) :
    ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, f x = f y := by
  have hlt : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, x < y → f x = f y := by
    intro x hx y hy hxy
    have hcont : ContinuousOn f (Set.Icc x y) := fun t ht =>
      (hf t ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt f 0 t := fun t ht =>
      hf t ⟨lt_trans hx.1 ht.1, lt_trans ht.2 hy.2⟩
    rcases exists_hasDerivAt_eq_slope f (fun _ => 0) hxy hcont hderiv with ⟨c, _, hc⟩
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
    have hsub : f y - f x = 0 := by
      rcases div_eq_zero_iff.mp hc.symm with h0 | h0
      · exact h0
      · exact absurd h0 hne
    linarith
  intro x hx y hy
  rcases lt_trichotomy x y with h | rfl | h
  · exact hlt x hx y hy h
  · rfl
  · exact (hlt y hy x hx h).symm

private lemma wronskian_hasDerivAt_zero {a b : ℝ} {u u' u'' v v' v'' : ℝ → ℝ}
    (hu1 : ∀ x ∈ Set.Ioo a b, HasDerivAt u (u' x) x)
    (hu2 : ∀ x ∈ Set.Ioo a b, HasDerivAt u' (u'' x) x)
    (hv1 : ∀ x ∈ Set.Ioo a b, HasDerivAt v (v' x) x)
    (hv2 : ∀ x ∈ Set.Ioo a b, HasDerivAt v' (v'' x) x)
    (hu_ode : ∀ x ∈ Set.Ioo a b, x * (1 + x) * u'' x + (1 + 2 * x) * u' x + 2 / 9 * u x = 0)
    (hv_ode : ∀ x ∈ Set.Ioo a b, x * (1 + x) * v'' x + (1 + 2 * x) * v' x + 2 / 9 * v x = 0) :
    ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => t * (1 + t) * (u t * v' t - u' t * v t)) 0 x := by
  intro x hx
  have h1 : HasDerivAt (fun t : ℝ => t * (1 + t)) (1 + 2 * x) x :=
    ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))).congr_deriv
      (by simp; ring)
  have h2 : HasDerivAt (fun t : ℝ => u t * v' t - u' t * v t)
      (u x * v'' x - u'' x * v x) x :=
    (((hu1 x hx).mul (hv2 x hx)).sub ((hu2 x hx).mul (hv1 x hx))).congr_deriv (by ring)
  refine (h1.mul h2).congr_deriv ?_
  have ho1 := hu_ode x hx
  have ho2 := hv_ode x hx
  linear_combination u x * ho2 - v x * ho1

private lemma ode2_span_Ioo {a b cW : ℝ} (hab : a < b) (ha0 : 0 ≤ a) (hcW : cW ≠ 0)
    {u u' u'' v v' w w' w'' : ℝ → ℝ}
    (hu1 : ∀ x ∈ Set.Ioo a b, HasDerivAt u (u' x) x)
    (hu2 : ∀ x ∈ Set.Ioo a b, HasDerivAt u' (u'' x) x)
    (hv1 : ∀ x ∈ Set.Ioo a b, HasDerivAt v (v' x) x)
    (hw1 : ∀ x ∈ Set.Ioo a b, HasDerivAt w (w' x) x)
    (hw2 : ∀ x ∈ Set.Ioo a b, HasDerivAt w' (w'' x) x)
    (hu_ode : ∀ x ∈ Set.Ioo a b, x * (1 + x) * u'' x + (1 + 2 * x) * u' x + 2 / 9 * u x = 0)
    (hw_ode : ∀ x ∈ Set.Ioo a b, x * (1 + x) * w'' x + (1 + 2 * x) * w' x + 2 / 9 * w x = 0)
    (hu_ne : ∀ x ∈ Set.Ioo a b, u x ≠ 0)
    (hW : ∀ x ∈ Set.Ioo a b, x * (1 + x) * (u x * v' x - u' x * v x) = cW) :
    ∃ C0 C1 : ℝ, ∀ x ∈ Set.Ioo a b, w x = C0 * u x + C1 * v x := by
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hK0 := wronskian_hasDerivAt_zero hu1 hu2 hw1 hw2 hu_ode hw_ode
  set K : ℝ := ((a + b) / 2) * (1 + (a + b) / 2) *
    (u ((a + b) / 2) * w' ((a + b) / 2) - u' ((a + b) / 2) * w ((a + b) / 2))
  have hK : ∀ x ∈ Set.Ioo a b, x * (1 + x) * (u x * w' x - u' x * w x) = K :=
    fun x hx => eq_const_of_hasDerivAt_zero_Ioo hK0 x hx ((a + b) / 2) hmid
  set C1 : ℝ := K / cW
  have hr_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => (w t - C1 * v t) / u t) 0 x := by
    intro x hx
    have hnum : HasDerivAt (fun t => w t - C1 * v t) (w' x - C1 * v' x) x :=
      (hw1 x hx).sub ((hv1 x hx).const_mul C1)
    refine (hnum.div (hu1 x hx) (hu_ne x hx)).congr_deriv ?_
    have hxpos : 0 < x := lt_of_le_of_lt ha0 hx.1
    have hxp : x * (1 + x) ≠ 0 := by positivity
    have h1 := hK x hx
    have h2 := hW x hx
    have hcancel : u x * w' x - u' x * w x = C1 * (u x * v' x - u' x * v x) := by
      have : x * (1 + x) * (u x * w' x - u' x * w x) =
          x * (1 + x) * (C1 * (u x * v' x - u' x * v x)) := by
        calc x * (1 + x) * (u x * w' x - u' x * w x)
            = K := h1
          _ = C1 * cW := by dsimp only [C1]; field_simp
          _ = C1 * (x * (1 + x) * (u x * v' x - u' x * v x)) := by rw [h2]
          _ = x * (1 + x) * (C1 * (u x * v' x - u' x * v x)) := by ring
      exact mul_left_cancel₀ hxp this
    rw [div_eq_zero_iff]
    left
    linear_combination hcancel
  set C0 : ℝ := (w ((a + b) / 2) - C1 * v ((a + b) / 2)) / u ((a + b) / 2)
  refine ⟨C0, C1, fun x hx => ?_⟩
  have hrc : (w x - C1 * v x) / u x = C0 :=
    eq_const_of_hasDerivAt_zero_Ioo hr_deriv x hx ((a + b) / 2) hmid
  have hmul : w x - C1 * v x = C0 * u x := (div_eq_iff (hu_ne x hx)).mp hrc
  linarith

private lemma ode3_span_Ioo {a b : ℝ} (hab : a < b) (ha0 : 0 ≤ a)
    {u u' u'' v v' f f1 f2 f3 : ℝ → ℝ}
    (hu1 : ∀ x ∈ Set.Ioo a b, HasDerivAt u (u' x) x)
    (hu2 : ∀ x ∈ Set.Ioo a b, HasDerivAt u' (u'' x) x)
    (hv1 : ∀ x ∈ Set.Ioo a b, HasDerivAt v (v' x) x)
    (hu_ode : ∀ x ∈ Set.Ioo a b, x * (1 + x) * u'' x + (1 + 2 * x) * u' x + 2 / 9 * u x = 0)
    (hu_ne : ∀ x ∈ Set.Ioo a b, u x ≠ 0)
    (hW : ∀ x ∈ Set.Ioo a b, x * (1 + x) * (u x * v' x - u' x * v x) = -1)
    (hf1 : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f1 (-4 * x * (1 + x))) (-4 * x * (1 + x)))
    (hf2 : ∀ x ∈ Set.Ioo a b, HasDerivAt f1 (f2 (-4 * x * (1 + x))) (-4 * x * (1 + x)))
    (hf3 : ∀ x ∈ Set.Ioo a b, HasDerivAt f2 (f3 (-4 * x * (1 + x))) (-4 * x * (1 + x)))
    (hf_ode : ∀ x ∈ Set.Ioo a b,
      let z := -4 * x * (1 + x)
      z ^ 2 * (1 - z) * f3 z + z * (3 - 9 / 2 * z) * f2 z +
        (1 - 29 / 9 * z) * f1 z - 1 / 9 * f z = 0) :
    ∃ C0 C1 C2 : ℝ, ∀ x ∈ Set.Ioo a b,
      f (-4 * x * (1 + x)) = C0 * u x ^ 2 + C1 * (u x * v x) + C2 * v x ^ 2 := by
  let g : ℝ → ℝ := fun x => -4 * x * (1 + x)
  let Y : ℝ → ℝ := fun x => f (g x)
  let Y' : ℝ → ℝ := fun x => f1 (g x) * (-4 * (1 + 2 * x))
  let Y'' : ℝ → ℝ := fun x => f2 (g x) * (-4 * (1 + 2 * x)) ^ 2 + f1 (g x) * (-8)
  let Y''' : ℝ → ℝ := fun x =>
    f3 (g x) * (-4 * (1 + 2 * x)) ^ 3 + 3 * f2 (g x) * (-4 * (1 + 2 * x)) * (-8)
  have hg1 : ∀ x : ℝ, HasDerivAt g (-4 * (1 + 2 * x)) x := fun x =>
    (((hasDerivAt_id x).const_mul (-4 : ℝ)).mul
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))).congr_deriv (by simp; ring)
  have hdg1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -4 * (1 + 2 * t)) (-8) x := fun x =>
    (((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul 2)).const_mul (-4 : ℝ)).congr_deriv
      (by simp; ring)
  have hY1 : ∀ x ∈ Set.Ioo a b, HasDerivAt Y (Y' x) x := fun x hx =>
    (hf1 x hx).comp x (hg1 x)
  have hY2 : ∀ x ∈ Set.Ioo a b, HasDerivAt Y' (Y'' x) x := fun x hx =>
    (((hf2 x hx).comp x (hg1 x)).mul (hdg1 x)).congr_deriv
      (by simp only [Function.comp_apply, Y'', g]; ring)
  have hY3 : ∀ x ∈ Set.Ioo a b, HasDerivAt Y'' (Y''' x) x := fun x hx => by
    have hsq : HasDerivAt (fun t : ℝ => (-4 * (1 + 2 * t)) ^ 2)
        (2 * (-4 * (1 + 2 * x)) * (-8)) x :=
      ((hdg1 x).pow 2).congr_deriv (by ring)
    have ha := ((hf3 x hx).comp x (hg1 x)).mul hsq
    have hb := ((hf2 x hx).comp x (hg1 x)).mul_const (-8 : ℝ)
    exact (ha.add hb).congr_deriv (by simp only [Function.comp_apply, Y''', g]; ring)
  let q : ℝ → ℝ := fun x => v x / u x
  have hq : ∀ x ∈ Set.Ioo a b, HasDerivAt q (-1 / (x * (1 + x) * u x ^ 2)) x := by
    intro x hx
    refine ((hv1 x hx).div (hu1 x hx) (hu_ne x hx)).congr_deriv ?_
    have hxpos : 0 < x := lt_of_le_of_lt ha0 hx.1
    have hxp : x * (1 + x) ≠ 0 := by positivity
    have hune : u x ≠ 0 := hu_ne x hx
    have hw := hW x hx
    field_simp
    linarith
  let Z0 : ℝ → ℝ := fun x => Y x / u x ^ 2
  let Z1 : ℝ → ℝ := fun x => -x * (1 + x) * (Y' x * u x - 2 * Y x * u' x) / u x
  let Z2 : ℝ → ℝ := fun x =>
    x ^ 2 * (1 + x) ^ 2 * u x ^ 2 * Y'' x +
    x * (1 + x) * ((1 + 2 * x) * u x ^ 2 - 2 * x * (1 + x) * u x * u' x) * Y' x +
    x * (1 + x) * (4 / 9 * u x ^ 2 + 2 * x * (1 + x) * u' x ^ 2) * Y x
  have hZ0 : ∀ x ∈ Set.Ioo a b, HasDerivAt Z0 (Z1 x * (-1 / (x * (1 + x) * u x ^ 2))) x := by
    intro x hx
    have hu2d : HasDerivAt (fun t => u t ^ 2) (2 * u x * u' x) x :=
      ((hu1 x hx).pow 2).congr_deriv (by ring)
    refine ((hY1 x hx).div hu2d (pow_ne_zero 2 (hu_ne x hx))).congr_deriv ?_
    have hxpos : 0 < x := lt_of_le_of_lt ha0 hx.1
    have hxp : x * (1 + x) ≠ 0 := by positivity
    have hune : u x ≠ 0 := hu_ne x hx
    dsimp only [Z1]
    field_simp
  have hZ1 : ∀ x ∈ Set.Ioo a b, HasDerivAt Z1 (Z2 x * (-1 / (x * (1 + x) * u x ^ 2))) x := by
    intro x hx
    have hp1 : HasDerivAt (fun t : ℝ => -t * (1 + t)) (-(1 + 2 * x)) x :=
      (((hasDerivAt_id x).neg).mul
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))).congr_deriv (by simp; ring)
    have hp2 : HasDerivAt (fun t => Y' t * u t - 2 * Y t * u' t)
        (Y'' x * u x - Y' x * u' x - 2 * Y x * u'' x) x :=
      (((hY2 x hx).mul (hu1 x hx)).sub (((hY1 x hx).const_mul 2).mul (hu2 x hx))).congr_deriv
        (by ring)
    refine ((hp1.mul hp2).div (hu1 x hx) (hu_ne x hx)).congr_deriv ?_
    have hxpos : 0 < x := lt_of_le_of_lt ha0 hx.1
    have hxp : x * (1 + x) ≠ 0 := by positivity
    have hune : u x ≠ 0 := hu_ne x hx
    have ho := hu_ode x hx
    have hupp : u'' x = (-(1 + 2 * x) * u' x - 2 / 9 * u x) / (x * (1 + x)) := by
      rw [eq_div_iff hxp]; linarith
    simp only [Pi.mul_apply, Z2]
    rw [hupp]
    field_simp
    ring
  have hZ2 : ∀ x ∈ Set.Ioo a b, HasDerivAt Z2 0 x := by
    intro x hx
    have hP1 : HasDerivAt (fun t : ℝ => t ^ 2 * (1 + t) ^ 2)
        (2 * x * (1 + x) * (1 + 2 * x)) x :=
      (((hasDerivAt_id x).pow 2).mul
        (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).pow 2)).congr_deriv (by simp; ring)
    have hP2 : HasDerivAt (fun t : ℝ => t * (1 + t)) (1 + 2 * x) x :=
      ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))).congr_deriv
        (by simp; ring)
    have hP3 : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 x :=
      ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul 2)).congr_deriv
        (by simp)
    have hu_sq : HasDerivAt (fun t => u t ^ 2) (2 * u x * u' x) x :=
      ((hu1 x hx).pow 2).congr_deriv (by ring)
    have hup_sq : HasDerivAt (fun t => u' t ^ 2) (2 * u' x * u'' x) x :=
      ((hu2 x hx).pow 2).congr_deriv (by ring)
    have hu_up : HasDerivAt (fun t => u t * u' t) (u' x ^ 2 + u x * u'' x) x :=
      ((hu1 x hx).mul (hu2 x hx)).congr_deriv (by ring)
    have hA : HasDerivAt (fun t => t ^ 2 * (1 + t) ^ 2 * u t ^ 2)
        (2 * x * (1 + x) * (1 + 2 * x) * u x ^ 2 + 2 * x ^ 2 * (1 + x) ^ 2 * u x * u' x) x :=
      (hP1.mul hu_sq).congr_deriv (by ring)
    have hB_in : HasDerivAt (fun t => (1 + 2 * t) * u t ^ 2 - 2 * t * (1 + t) * u t * u' t)
        (2 * u x ^ 2 + (1 + 2 * x) * (2 * u x * u' x) -
          (2 * (1 + 2 * x) * (u x * u' x) + 2 * x * (1 + x) * (u' x ^ 2 + u x * u'' x))) x := by
      have hb1 := hP3.mul hu_sq
      have hb2 : HasDerivAt (fun t => 2 * t * (1 + t) * u t * u' t)
          (2 * (1 + 2 * x) * (u x * u' x) + 2 * x * (1 + x) * (u' x ^ 2 + u x * u'' x)) x := by
        have h1 : HasDerivAt (fun t => 2 * (t * (1 + t)) * (u t * u' t))
            (2 * (1 + 2 * x) * (u x * u' x) + 2 * x * (1 + x) * (u' x ^ 2 + u x * u'' x)) x :=
          ((hP2.const_mul 2).mul hu_up).congr_deriv (by ring)
        have hfun : (fun t => 2 * (t * (1 + t)) * (u t * u' t)) =
            (fun t => 2 * t * (1 + t) * u t * u' t) := by ext t; ring
        rwa [hfun] at h1
      exact hb1.sub hb2
    have hB := hP2.mul hB_in
    have hC_in : HasDerivAt (fun t => 4 / 9 * u t ^ 2 + 2 * t * (1 + t) * u' t ^ 2)
        (4 / 9 * (2 * u x * u' x) + 2 * (1 + 2 * x) * u' x ^ 2 +
          2 * x * (1 + x) * (2 * u' x * u'' x)) x := by
      have hc1 := hu_sq.const_mul (4 / 9 : ℝ)
      have hc2 : HasDerivAt (fun t => 2 * t * (1 + t) * u' t ^ 2)
          (2 * (1 + 2 * x) * u' x ^ 2 + 2 * x * (1 + x) * (2 * u' x * u'' x)) x := by
        have h1 : HasDerivAt (fun t => 2 * (t * (1 + t)) * u' t ^ 2)
            (2 * (1 + 2 * x) * u' x ^ 2 + 2 * x * (1 + x) * (2 * u' x * u'' x)) x :=
          ((hP2.const_mul 2).mul hup_sq).congr_deriv (by ring)
        have hfun : (fun t => 2 * (t * (1 + t)) * u' t ^ 2) =
            (fun t => 2 * t * (1 + t) * u' t ^ 2) := by ext t; ring
        rwa [hfun] at h1
      exact (hc1.add hc2).congr_deriv (by ring)
    have hC := hP2.mul hC_in
    refine (((hA.mul (hY3 x hx)).add (hB.mul (hY2 x hx))).add (hC.mul (hY1 x hx))).congr_deriv ?_
    have hxpos : 0 < x := lt_of_le_of_lt ha0 hx.1
    have hxp : x * (1 + x) ≠ 0 := by positivity
    have h12x : 1 + 2 * x ≠ 0 := by positivity
    have ho := hu_ode x hx
    have hupp : u'' x = (-(1 + 2 * x) * u' x - 2 / 9 * u x) / (x * (1 + x)) := by
      rw [eq_div_iff hxp]; linarith
    have hfo := hf_ode x hx
    dsimp only [] at hfo
    have hzg : g x = -4 * x * (1 + x) := rfl
    have h1g : 1 - g x = (1 + 2 * x) ^ 2 := by rw [hzg]; ring
    have hz_ne : g x ^ 2 * (1 - g x) ≠ 0 := by
      rw [h1g, hzg]
      have h1 : -4 * x * (1 + x) ≠ 0 := by nlinarith
      positivity
    have hf3_eq : f3 (g x) = (-g x * (3 - 9 / 2 * g x) * f2 (g x) -
        (1 - 29 / 9 * g x) * f1 (g x) + 1 / 9 * f (g x)) / (g x ^ 2 * (1 + 2 * x) ^ 2) := by
      rw [← h1g, eq_div_iff hz_ne]
      rw [hzg] at *
      linarith
    simp only [Pi.mul_apply, Y, Y', Y'', Y''']
    rw [hupp, hf3_eq]
    rw [show g x = -4 * x * (1 + x) from rfl]
    have hne4 : -4 * x * (1 + x) ≠ 0 := by nlinarith
    field_simp
    ring
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  set K2 : ℝ := Z2 ((a + b) / 2)
  have hZ2_eq : ∀ x ∈ Set.Ioo a b, Z2 x = K2 :=
    fun x hx => eq_const_of_hasDerivAt_zero_Ioo hZ2 x hx ((a + b) / 2) hmid
  have hZ1_const : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => Z1 t - K2 * q t) 0 x := by
    intro x hx
    refine ((hZ1 x hx).sub ((hq x hx).const_mul K2)).congr_deriv ?_
    rw [hZ2_eq x hx]; ring
  set K1 : ℝ := Z1 ((a + b) / 2) - K2 * q ((a + b) / 2)
  have hZ1_eq : ∀ x ∈ Set.Ioo a b, Z1 x = K1 + K2 * q x := by
    intro x hx
    have h := eq_const_of_hasDerivAt_zero_Ioo hZ1_const x hx ((a + b) / 2) hmid
    linarith
  have hZ0_const : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun t => Z0 t - K1 * q t - K2 / 2 * q t ^ 2) 0 x := by
    intro x hx
    have hq2 : HasDerivAt (fun t => q t ^ 2) (2 * q x * (-1 / (x * (1 + x) * u x ^ 2))) x :=
      ((hq x hx).pow 2).congr_deriv (by ring)
    refine (((hZ0 x hx).sub ((hq x hx).const_mul K1)).sub (hq2.const_mul (K2 / 2))).congr_deriv ?_
    rw [hZ1_eq x hx]; ring
  set K0 : ℝ := Z0 ((a + b) / 2) - K1 * q ((a + b) / 2) - K2 / 2 * q ((a + b) / 2) ^ 2
  refine ⟨K0, K1, K2 / 2, fun x hx => ?_⟩
  have h0 := eq_const_of_hasDerivAt_zero_Ioo hZ0_const x hx ((a + b) / 2) hmid
  have hune : u x ≠ 0 := hu_ne x hx
  have hZ0v : Y x / u x ^ 2 = K0 + K1 * (v x / u x) + K2 / 2 * (v x / u x) ^ 2 := by
    dsimp only [Z0, q, K0] at h0 ⊢; linarith
  have hmul := (div_eq_iff (pow_ne_zero 2 hune)).mp hZ0v
  dsimp only [Y, g] at hmul
  rw [hmul]
  field_simp

/-! ### Borwein-Borwein cubic ODE invariance on (0, 1/8) -/

private noncomputable def cubicR (b : ℝ) : ℝ := b ^ ((1 : ℝ) / 3)
private noncomputable def cubicY (b : ℝ) : ℝ := (1 + cubicR b) / (1 - 2 * cubicR b)
private noncomputable def cubicA (b : ℝ) : ℝ := cubicY b ^ 3 - 1

private lemma cubicR_bounds {b : ℝ} (hb0 : 0 < b) (hb8 : b < 1 / 8) :
    0 < cubicR b ∧ cubicR b < 1 / 2 := by
  unfold cubicR
  refine ⟨Real.rpow_pos_of_pos hb0 _, ?_⟩
  have h8 : ((1 / 8 : ℝ)) ^ ((1 : ℝ) / 3) = 1 / 2 := by
    have hcube : ((1 / 2 : ℝ) ^ (3 : ℕ)) = 1 / 8 := by norm_num
    rw [← hcube, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← h8]
  exact Real.rpow_lt_rpow hb0.le hb8 (by norm_num)

private lemma cubicR_cube {b : ℝ} (hb0 : 0 < b) : cubicR b ^ 3 = b := by
  unfold cubicR
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
  norm_num

private lemma cubicY_gt_one {b : ℝ} (hb0 : 0 < b) (hb8 : b < 1 / 8) : 1 < cubicY b := by
  rcases cubicR_bounds hb0 hb8 with ⟨hr0, hr1⟩
  unfold cubicY
  rw [one_lt_div (by linarith)]
  linarith

private lemma cubicA_pos {b : ℝ} (hb0 : 0 < b) (hb8 : b < 1 / 8) : 0 < cubicA b := by
  have hy := cubicY_gt_one hb0 hb8
  unfold cubicA
  nlinarith [sq_nonneg (cubicY b - 1)]

private lemma cubic_ode_invariance {w w' w'' : ℝ → ℝ}
    (hw1 : ∀ a > 0, HasDerivAt w (w' a) a)
    (hw2 : ∀ a > 0, HasDerivAt w' (w'' a) a)
    (hw_ode : ∀ a > 0, a * (1 + a) * w'' a + (1 + 2 * a) * w' a + 2 / 9 * w a = 0) :
    ∃ G' G'' : ℝ → ℝ,
      (∀ b ∈ Set.Ioo (0 : ℝ) (1 / 8), HasDerivAt (fun t => (1 + 2 * cubicY t) * w (cubicA t)) (G' b) b) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) (1 / 8), HasDerivAt G' (G'' b) b) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) (1 / 8),
        b * (1 + b) * G'' b + (1 + 2 * b) * G' b + 2 / 9 * ((1 + 2 * cubicY b) * w (cubicA b)) = 0) := by
  let p : ℝ → ℝ := fun b => 1 + 2 * cubicY b
  let p' : ℝ → ℝ := fun b => 2 / (cubicR b ^ 2 * (1 - 2 * cubicR b) ^ 2)
  let p'' : ℝ → ℝ := fun b => (16 * cubicR b - 4) / (3 * cubicR b ^ 5 * (1 - 2 * cubicR b) ^ 3)
  let a' : ℝ → ℝ := fun b => 3 * (1 + cubicR b) ^ 2 / (cubicR b ^ 2 * (1 - 2 * cubicR b) ^ 4)
  let a'' : ℝ → ℝ := fun b =>
    2 * (1 + cubicR b) * (4 * cubicR b ^ 2 + 6 * cubicR b - 1) /
      (cubicR b ^ 5 * (1 - 2 * cubicR b) ^ 5)
  let G' : ℝ → ℝ := fun b => p' b * w (cubicA b) + p b * (w' (cubicA b) * a' b)
  let G'' : ℝ → ℝ := fun b =>
    p'' b * w (cubicA b) + 2 * p' b * (w' (cubicA b) * a' b) +
    p b * (w'' (cubicA b) * a' b ^ 2 + w' (cubicA b) * a'' b)
  have hr1 : ∀ b ∈ Set.Ioo (0 : ℝ) (1 / 8), HasDerivAt cubicR (1 / (3 * cubicR b ^ 2)) b := by
    intro b hb
    have h := Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 3) (Or.inl hb.1.ne')
    refine h.congr_deriv ?_
    dsimp only [cubicR]
    rw [show (1 : ℝ) / 3 - 1 = -((2 : ℝ) / 3) by norm_num]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.1.le, Real.rpow_neg hb.1.le]
    have hp : b ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hb.1 _).ne'
    have h2 : ((1 : ℝ) / 3) * (2 : ℕ) = 2 / 3 := by norm_num
    rw [h2]; field_simp
  have hy1 : ∀ b ∈ Set.Ioo (0 : ℝ) (1 / 8),
      HasDerivAt cubicY (1 / (cubicR b ^ 2 * (1 - 2 * cubicR b) ^ 2)) b := by
    intro b hb
    rcases cubicR_bounds hb.1 hb.2 with ⟨hr0, hr8⟩
    have hden : 1 - 2 * cubicR b ≠ 0 := by linarith
    refine (((hasDerivAt_const b (1 : ℝ)).add (hr1 b hb)).div
      ((hasDerivAt_const b (1 : ℝ)).sub ((hr1 b hb).const_mul 2)) hden).congr_deriv ?_
    have hrne : cubicR b ≠ 0 := hr0.ne'
    simp only [Pi.add_apply, Pi.sub_apply, zero_add, zero_sub]
    field_simp; ring
  have hp1 : ∀ b ∈ Set.Ioo (0 : ℝ) (1 / 8), HasDerivAt p (p' b) b := fun b hb =>
    ((hasDerivAt_const b (1 : ℝ)).add ((hy1 b hb).const_mul 2)).congr_deriv
      (by dsimp only [p']; ring)
  have hp2 : ∀ b ∈ Set.Ioo (0 : ℝ) (1 / 8), HasDerivAt p' (p'' b) b := by
    intro b hb
    rcases cubicR_bounds hb.1 hb.2 with ⟨hr0, hr8⟩
    have hrne : cubicR b ≠ 0 := hr0.ne'
    have hden : 1 - 2 * cubicR b ≠ 0 := by linarith
    have h1 := (hr1 b hb).pow 2
    have h2 := ((hasDerivAt_const b (1 : ℝ)).sub ((hr1 b hb).const_mul 2)).pow 2
    refine ((hasDerivAt_const b (2 : ℝ)).div (h1.mul h2)
      (mul_ne_zero (pow_ne_zero 2 hrne) (pow_ne_zero 2 hden))).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, zero_sub, zero_mul, p'']
    set d := 1 - 2 * cubicR b
    have hdne : d ≠ 0 := hden
    field_simp; dsimp only [d]; ring
  have ha1 : ∀ b ∈ Set.Ioo (0 : ℝ) (1 / 8), HasDerivAt cubicA (a' b) b := by
    intro b hb
    rcases cubicR_bounds hb.1 hb.2 with ⟨hr0, hr8⟩
    have hrne : cubicR b ≠ 0 := hr0.ne'
    have hden : 1 - 2 * cubicR b ≠ 0 := by linarith
    refine (((hy1 b hb).pow 3).sub (hasDerivAt_const b (1 : ℝ))).congr_deriv ?_
    dsimp only [a', cubicY]
    set d := 1 - 2 * cubicR b
    have hdne : d ≠ 0 := hden
    norm_num; field_simp
  have ha2 : ∀ b ∈ Set.Ioo (0 : ℝ) (1 / 8), HasDerivAt a' (a'' b) b := by
    intro b hb
    rcases cubicR_bounds hb.1 hb.2 with ⟨hr0, hr8⟩
    have hrne : cubicR b ≠ 0 := hr0.ne'
    have hden : 1 - 2 * cubicR b ≠ 0 := by linarith
    have hnum := (((hasDerivAt_const b (1 : ℝ)).add (hr1 b hb)).pow 2).const_mul 3
    have hden1 := (hr1 b hb).pow 2
    have hden2 := ((hasDerivAt_const b (1 : ℝ)).sub ((hr1 b hb).const_mul 2)).pow 4
    refine (hnum.div (hden1.mul hden2)
      (mul_ne_zero (pow_ne_zero 2 hrne) (pow_ne_zero 4 hden))).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, zero_add, zero_sub, a'']
    set d := 1 - 2 * cubicR b
    have hdne : d ≠ 0 := hden
    field_simp; dsimp only [d]; ring
  refine ⟨G', G'', ?_, ?_, ?_⟩
  · intro b hb
    have haw := (hw1 (cubicA b) (cubicA_pos hb.1 hb.2)).comp b (ha1 b hb)
    exact (hp1 b hb).mul haw
  · intro b hb
    have haw1 := (hw1 (cubicA b) (cubicA_pos hb.1 hb.2)).comp b (ha1 b hb)
    have haw2 := (hw2 (cubicA b) (cubicA_pos hb.1 hb.2)).comp b (ha1 b hb)
    have h1 := (hp2 b hb).mul haw1
    have h2 := (hp1 b hb).mul (haw2.mul (ha2 b hb))
    exact (h1.add h2).congr_deriv (by simp only [Function.comp_apply, Pi.mul_apply, G'']; ring)
  · intro b hb
    rcases cubicR_bounds hb.1 hb.2 with ⟨hr0, hr8⟩
    set r := cubicR b
    set d := 1 - 2 * r
    have hrne : r ≠ 0 := hr0.ne'
    have hdpos : 0 < d := by dsimp only [d]; linarith
    have hdne : d ≠ 0 := hdpos.ne'
    have hrc : r ^ 3 = b := cubicR_cube hb.1
    have hq : 0 < 1 - r + r ^ 2 := by nlinarith
    have h1r : 0 < 1 + r := by linarith
    have ha_eq : cubicA b = 9 * r * (1 - r + r ^ 2) / d ^ 3 := by
      dsimp only [cubicA, cubicY]
      rw [div_pow, div_sub_one (pow_ne_zero 3 hdne)]
      congr 1; dsimp only [d]; ring
    have ha1_eq : 1 + cubicA b = (1 + r) ^ 3 / d ^ 3 := by
      dsimp only [cubicA, cubicY]
      rw [add_sub_cancel, div_pow]
    have hp_eq : p b = 3 / d := by
      dsimp only [p, cubicY]
      have : 1 + 2 * ((1 + r) / d) = (d + 2 * (1 + r)) / d := by field_simp
      rw [this]; congr 1; dsimp only [d]; ring
    have ha_pos := cubicA_pos hb.1 hb.2
    have ho := hw_ode (cubicA b) ha_pos
    have hdena : cubicA b * (1 + cubicA b) ≠ 0 := by positivity
    have hwpp : w'' (cubicA b) =
        (-(1 + 2 * cubicA b) * w' (cubicA b) - 2 / 9 * w (cubicA b)) /
          (cubicA b * (1 + cubicA b)) := by
      rw [eq_div_iff hdena]; linarith
    set w0 := w (cubicA b)
    set w1 := w' (cubicA b)
    have hgoal_eq : b * (1 + b) * G'' b + (1 + 2 * b) * G' b +
        2 / 9 * ((1 + 2 * cubicY b) * w (cubicA b)) =
        r ^ 3 * (1 + r ^ 3) * (p'' b * w0 + 2 * p' b * (w1 * a' b) +
          p b * (w'' (cubicA b) * a' b ^ 2 + w1 * a'' b)) +
        (1 + 2 * r ^ 3) * (p' b * w0 + p b * (w1 * a' b)) +
        2 / 9 * (p b * w0) := by
      rw [hrc]
    have hwpp' : w'' (cubicA b) =
        (-(1 + 2 * cubicA b) * w1 - 2 / 9 * w0) / (cubicA b * (1 + cubicA b)) := hwpp
    rw [hgoal_eq, hwpp', ha1_eq, ha_eq, hp_eq]
    dsimp only [p', p'', a', a'']
    change r ^ 3 * (1 + r ^ 3) *
        ((16 * r - 4) / (3 * r ^ 5 * d ^ 3) * w0 +
          2 * (2 / (r ^ 2 * d ^ 2)) * (w1 * (3 * (1 + r) ^ 2 / (r ^ 2 * d ^ 4))) +
          3 / d * ((-(1 + 2 * (9 * r * (1 - r + r ^ 2) / d ^ 3)) * w1 -
            2 / 9 * w0) / (9 * r * (1 - r + r ^ 2) / d ^ 3 * ((1 + r) ^ 3 / d ^ 3)) *
            (3 * (1 + r) ^ 2 / (r ^ 2 * d ^ 4)) ^ 2 +
            w1 * (2 * (1 + r) * (4 * r ^ 2 + 6 * r - 1) / (r ^ 5 * d ^ 5)))) +
        (1 + 2 * r ^ 3) *
          (2 / (r ^ 2 * d ^ 2) * w0 +
            3 / d * (w1 * (3 * (1 + r) ^ 2 / (r ^ 2 * d ^ 4)))) +
        2 / 9 * (3 / d * w0) = 0
    have hqne : 1 - r + r ^ 2 ≠ 0 := hq.ne'
    have h1rne : 1 + r ≠ 0 := h1r.ne'
    field_simp
    dsimp only [d]
    ring

/-! ### Part 3: Beta integrals, Euler integrals J1 and J3, ODEs, and asymptotics -/

private lemma beta_integrable {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ => t ^ (p - 1) * (1 - t) ^ (q - 1)) (Set.Ioo 0 1) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hleft : IntervalIntegrable (fun t : ℝ => t ^ (p - 1) * (1 - t) ^ (q - 1)) volume 0 (1 / 2) := by
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : ContinuousOn (fun t : ℝ => (1 - t) ^ (q - 1)) (Set.uIcc 0 (1 / 2)) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      exact ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (by dsimp; linarith [ht.2]))).continuousWithinAt
    exact h1.mul_continuousOn h2
  have hright : IntervalIntegrable (fun t : ℝ => t ^ (p - 1) * (1 - t) ^ (q - 1)) volume (1 / 2) 1 := by
    have h1 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (q - 1)) volume (1 / 2) 1 := by
      have h0 : IntervalIntegrable (fun u : ℝ => u ^ (q - 1)) volume 0 (1 / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hsub := h0.comp_sub_left 1
      have hsym := hsub.symm
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at hsym
      exact hsym
    have h2 : ContinuousOn (fun t : ℝ => t ^ (p - 1)) (Set.uIcc (1 / 2) 1) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      exact (continuousAt_id.rpow_const (Or.inl (by dsimp; linarith [ht.1]))).continuousWithinAt
    exact h1.continuousOn_mul h2
  exact hleft.trans hright

private lemma real_beta_integral {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (p - 1) * (1 - t) ^ (q - 1) =
      Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
  have hC := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (p : ℂ)) (t := (q : ℂ))
    (by simpa using hp) (by simpa using hq)
  have hbeta : Complex.betaIntegral (p : ℂ) (q : ℂ) =
      ((∫ t in Set.Ioo (0 : ℝ) 1, t ^ (p - 1) * (1 - t) ^ (q - 1) : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    calc ∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ ((p : ℂ) - 1) * (1 - (t : ℂ)) ^ ((q : ℂ) - 1)
        = ∫ t in Set.Ioo (0 : ℝ) 1, ((t ^ (p - 1) * (1 - t) ^ (q - 1) : ℝ) : ℂ) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          simp only [Complex.ofReal_mul]
          rw [Complex.ofReal_cpow ht.1.le, Complex.ofReal_cpow (by linarith [ht.2] : 0 ≤ 1 - t)]
          push_cast; rfl
      _ = ((∫ t in Set.Ioo (0 : ℝ) 1, t ^ (p - 1) * (1 - t) ^ (q - 1) : ℝ) : ℂ) := integral_ofReal
  rw [hbeta, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal] at hC
  have hR : Real.Gamma p * Real.Gamma q =
      Real.Gamma (p + q) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (p - 1) * (1 - t) ^ (q - 1) := by
    exact_mod_cast hC
  have hGpos : Real.Gamma (p + q) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hp hq)).ne'
  rw [eq_div_iff hGpos]
  linarith

private lemma gamma_third_mul_two_thirds :
    Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at h
  rw [h]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp

private lemma beta_val_23_13 :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) =
      2 * Real.pi / Real.sqrt 3 := by
  have h := real_beta_integral (p := 2 / 3) (q := 1 / 3) (by norm_num) (by norm_num)
  norm_num at h
  rw [show (-(1 : ℝ) / 3) = -(1 / 3 : ℝ) by ring,
      show (-(2 : ℝ) / 3) = -(2 / 3 : ℝ) by ring, h, mul_comm, gamma_third_mul_two_thirds]

private lemma beta_val_13_13 :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-(2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) =
      Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi) := by
  have h := real_beta_integral (p := 1 / 3) (q := 1 / 3) (by norm_num) (by norm_num)
  norm_num at h
  rw [show (-(2 : ℝ) / 3) = -(2 / 3 : ℝ) by ring, h]
  have hG := gamma_third_mul_two_thirds
  have hG1 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hG2_eq : Real.Gamma (2 / 3) = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (1 / 3)) := by
    rw [eq_div_iff (mul_ne_zero h3 hG1)]
    have : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * Real.sqrt 3 = 2 * Real.pi := by
      rw [hG]; field_simp
    linarith
  rw [hG2_eq]
  field_simp

private lemma integrable_beta_23_13 :
    IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3)) (Set.Ioo 0 1) volume := by
  have h := beta_integrable (p := 2 / 3) (q := 1 / 3) (by norm_num) (by norm_num)
  norm_num at h
  simpa [show (-(1 : ℝ) / 3) = -(1 / 3 : ℝ) by ring,
         show (-(2 : ℝ) / 3) = -(2 / 3 : ℝ) by ring] using h

private lemma integrable_beta_13_13 :
    IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3)) (Set.Ioo 0 1) volume := by
  have h := beta_integrable (p := 1 / 3) (q := 1 / 3) (by norm_num) (by norm_num)
  norm_num at h
  simpa [show (-(2 : ℝ) / 3) = -(2 / 3 : ℝ) by ring] using h

private lemma integrable_beta_23_23 :
    IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(1 : ℝ) / 3)) (Set.Ioo 0 1) volume := by
  have h := beta_integrable (p := 2 / 3) (q := 2 / 3) (by norm_num) (by norm_num)
  norm_num at h
  simpa [show (-(1 : ℝ) / 3) = -(1 / 3 : ℝ) by ring] using h

/-! ### Euler integrals J1 and J3 -/

private noncomputable def J1 (a : ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * (1 + a * t) ^ (-(1 : ℝ) / 3)

private noncomputable def J1' (a : ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, (-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
    (1 + a * t) ^ (-(4 : ℝ) / 3)

private noncomputable def J1'' (a : ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, ((4 : ℝ) / 9) * t ^ ((5 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
    (1 + a * t) ^ (-(7 : ℝ) / 3)

private noncomputable def J3 (a : ℝ) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(2 : ℝ) / 3)

private noncomputable def J3' (a : ℝ) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1, (-(2 : ℝ) / 3) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) *
    (a + u) ^ (-(5 : ℝ) / 3)

private noncomputable def J3'' (a : ℝ) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1, ((10 : ℝ) / 9) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) *
    (a + u) ^ (-(8 : ℝ) / 3)

private lemma aestronglyMeasurable_J1_term (c p q r a : ℝ) (ha : 0 < a) :
    AEStronglyMeasurable
      (fun t : ℝ => c * t ^ p * (1 - t) ^ q * (1 + a * t) ^ r)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
  intro t ht
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hat : 0 < 1 + a * t := by positivity
  exact (((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl (by dsimp; exact ht0.ne')))).mul
    ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by dsimp; exact h1t.ne')))).mul
    ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
      (Or.inl (by dsimp; exact hat.ne')))).continuousWithinAt

private lemma aestronglyMeasurable_J3_term (c p q r a : ℝ) (ha : 0 < a) :
    AEStronglyMeasurable
      (fun u : ℝ => c * u ^ p * (1 - u) ^ q * (a + u) ^ r)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
  intro u hu
  have hu0 : 0 < u := hu.1
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hau : 0 < a + u := by positivity
  exact (((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl (by dsimp; exact hu0.ne')))).mul
    ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by dsimp; exact h1u.ne')))).mul
    ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by dsimp; exact hau.ne')))).continuousWithinAt

private lemma J1_integrable_of_pos {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * (1 + a * t) ^ (-(1 : ℝ) / 3))
      (Set.Ioo 0 1) volume := by
  refine integrable_beta_23_13.mono' ?_ ?_
  · have h := aestronglyMeasurable_J1_term 1 (-(1 : ℝ) / 3) (-(2 : ℝ) / 3) (-(1 : ℝ) / 3) a ha
    simpa [one_mul] using h
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1at : 1 ≤ 1 + a * t := by nlinarith
    have hpow : (1 + a * t) ^ (-(1 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1at (by norm_num)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hpow

private lemma J1_hasDerivAt {a : ℝ} (ha : 0 < a) : HasDerivAt J1 (J1' a) a := by
  have hnhds : Set.Ioo (a / 2) (2 * a) ∈ 𝓝 a := Ioo_mem_nhds (by linarith) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (F := fun x t => t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * (1 + x * t) ^ (-(1 : ℝ) / 3))
    (F' := fun x t => (-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
      (1 + x * t) ^ (-(4 : ℝ) / 3))
    (bound := fun t => t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3))
    hnhds ?_ (J1_integrable_of_pos ha) ?_ ?_ integrable_beta_23_13 ?_
  · exact h.2
  · filter_upwards [hnhds] with x hx
    have h0 := aestronglyMeasurable_J1_term 1 (-(1 : ℝ) / 3) (-(2 : ℝ) / 3) (-(1 : ℝ) / 3) x (by linarith [hx.1])
    simpa [one_mul] using h0
  · exact aestronglyMeasurable_J1_term (-(1 : ℝ) / 3) ((2 : ℝ) / 3) (-(2 : ℝ) / 3) (-(4 : ℝ) / 3) a ha
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht x hx
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hx0 : 0 < x := by linarith [hx.1]
    have h1xt : 1 ≤ 1 + x * t := by nlinarith
    have hpow1 : (1 + x * t) ^ (-(4 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1xt (by norm_num)
    have hpow2 : t ^ ((2 : ℝ) / 3) ≤ t ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht.2.le (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_neg (by norm_num : (-(1 : ℝ) / 3) < 0),
        abs_of_pos (Real.rpow_pos_of_pos ht0 ((2 : ℝ) / 3)),
        abs_of_pos (Real.rpow_pos_of_pos h1t (-(2 : ℝ) / 3)),
        abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 1 + x * t) (-(4 : ℝ) / 3))]
    calc -(-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * (1 + x * t) ^ (-(4 : ℝ) / 3)
        ≤ 1 * t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * 1 := by
          have ha1 : -(-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) ≤ 1 * t ^ (-(1 : ℝ) / 3) :=
            mul_le_mul (by norm_num) hpow2 (by positivity) (by norm_num)
          have ha2 := mul_le_mul_of_nonneg_right ha1 (Real.rpow_pos_of_pos h1t (-(2 : ℝ) / 3)).le
          exact mul_le_mul ha2 hpow1 (by positivity) (by positivity)
      _ = t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht x hx
    have ht0 : 0 < t := ht.1
    have hx0 : 0 < x := by linarith [hx.1]
    have h1xt : 0 < 1 + x * t := by positivity
    have hinner : HasDerivAt (fun y : ℝ => 1 + y * t) t x :=
      ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).mul_const t)).congr_deriv (by simp)
    have hrpow : HasDerivAt (fun y : ℝ => (1 + y * t) ^ (-(1 : ℝ) / 3))
        ((-(1 : ℝ) / 3) * (1 + x * t) ^ ((-(1 : ℝ) / 3) - 1) * t) x :=
      (hinner.rpow_const (Or.inl h1xt.ne')).congr_deriv (by ring)
    refine (hrpow.const_mul (t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3))).congr_deriv ?_
    have htp : t ^ (-(1 : ℝ) / 3) * t = t ^ ((2 : ℝ) / 3) := by
      rw [show t ^ (-(1 : ℝ) / 3) * t = t ^ (-(1 : ℝ) / 3) * t ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add ht0]; norm_num
    rw [show (-(1 : ℝ) / 3) - 1 = -(4 : ℝ) / 3 by norm_num]
    calc t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
            (-(1 : ℝ) / 3 * (1 + x * t) ^ (-(4 : ℝ) / 3) * t)
        = (-(1 : ℝ) / 3) * (t ^ (-(1 : ℝ) / 3) * t) * (1 - t) ^ (-(2 : ℝ) / 3) *
            (1 + x * t) ^ (-(4 : ℝ) / 3) := by ring
      _ = (-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
            (1 + x * t) ^ (-(4 : ℝ) / 3) := by rw [htp]

private lemma J1'_hasDerivAt {a : ℝ} (ha : 0 < a) : HasDerivAt J1' (J1'' a) a := by
  have hnhds : Set.Ioo (a / 2) (2 * a) ∈ 𝓝 a := Ioo_mem_nhds (by linarith) (by linarith)
  have hint1 : IntegrableOn (fun t : ℝ => (-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
      (1 + a * t) ^ (-(4 : ℝ) / 3)) (Set.Ioo 0 1) volume := by
    refine integrable_beta_23_13.mono'
      (aestronglyMeasurable_J1_term (-(1 : ℝ) / 3) ((2 : ℝ) / 3) (-(2 : ℝ) / 3) (-(4 : ℝ) / 3) a ha) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1at : 1 ≤ 1 + a * t := by nlinarith
    have hpow1 : (1 + a * t) ^ (-(4 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1at (by norm_num)
    have hpow2 : t ^ ((2 : ℝ) / 3) ≤ t ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht.2.le (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_neg (by norm_num : (-(1 : ℝ) / 3) < 0),
        abs_of_pos (Real.rpow_pos_of_pos ht0 ((2 : ℝ) / 3)),
        abs_of_pos (Real.rpow_pos_of_pos h1t (-(2 : ℝ) / 3)),
        abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 1 + a * t) (-(4 : ℝ) / 3))]
    calc -(-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * (1 + a * t) ^ (-(4 : ℝ) / 3)
        ≤ 1 * t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * 1 := by
          have ha1 : -(-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) ≤ 1 * t ^ (-(1 : ℝ) / 3) :=
            mul_le_mul (by norm_num) hpow2 (by positivity) (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_right ha1 (by positivity)) hpow1 (by positivity) (by positivity)
      _ = t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) := by ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (F := fun x t => (-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
      (1 + x * t) ^ (-(4 : ℝ) / 3))
    (F' := fun x t => ((4 : ℝ) / 9) * t ^ ((5 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
      (1 + x * t) ^ (-(7 : ℝ) / 3))
    (bound := fun t => t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3))
    hnhds ?_ hint1 ?_ ?_ integrable_beta_23_13 ?_
  · exact h.2
  · filter_upwards [hnhds] with x hx
    exact aestronglyMeasurable_J1_term (-(1 : ℝ) / 3) ((2 : ℝ) / 3) (-(2 : ℝ) / 3) (-(4 : ℝ) / 3) x (by linarith [hx.1])
  · exact aestronglyMeasurable_J1_term ((4 : ℝ) / 9) ((5 : ℝ) / 3) (-(2 : ℝ) / 3) (-(7 : ℝ) / 3) a ha
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht x hx
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hx0 : 0 < x := by linarith [hx.1]
    have h1xt : 1 ≤ 1 + x * t := by nlinarith
    have hpow1 : (1 + x * t) ^ (-(7 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1xt (by norm_num)
    have hpow2 : t ^ ((5 : ℝ) / 3) ≤ t ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht.2.le (by norm_num)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ((4 : ℝ) / 9) * t ^ ((5 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * (1 + x * t) ^ (-(7 : ℝ) / 3)
        ≤ 1 * t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * 1 := by
          have ha1 : ((4 : ℝ) / 9) * t ^ ((5 : ℝ) / 3) ≤ 1 * t ^ (-(1 : ℝ) / 3) :=
            mul_le_mul (by norm_num) hpow2 (by positivity) (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_right ha1 (by positivity)) hpow1 (by positivity) (by positivity)
      _ = t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht x hx
    have ht0 : 0 < t := ht.1
    have hx0 : 0 < x := by linarith [hx.1]
    have h1xt : 0 < 1 + x * t := by positivity
    have hinner : HasDerivAt (fun y : ℝ => 1 + y * t) t x :=
      ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).mul_const t)).congr_deriv (by simp)
    have hrpow : HasDerivAt (fun y : ℝ => (1 + y * t) ^ (-(4 : ℝ) / 3))
        ((-(4 : ℝ) / 3) * (1 + x * t) ^ ((-(4 : ℝ) / 3) - 1) * t) x :=
      (hinner.rpow_const (Or.inl h1xt.ne')).congr_deriv (by ring)
    refine (hrpow.const_mul ((-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3))).congr_deriv ?_
    have htp : t ^ ((2 : ℝ) / 3) * t = t ^ ((5 : ℝ) / 3) := by
      rw [show t ^ ((2 : ℝ) / 3) * t = t ^ ((2 : ℝ) / 3) * t ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add ht0]; norm_num
    rw [show (-(4 : ℝ) / 3) - 1 = -(7 : ℝ) / 3 by norm_num]
    calc (-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
            (-(4 : ℝ) / 3 * (1 + x * t) ^ (-(7 : ℝ) / 3) * t)
        = ((4 : ℝ) / 9) * (t ^ ((2 : ℝ) / 3) * t) * (1 - t) ^ (-(2 : ℝ) / 3) *
            (1 + x * t) ^ (-(7 : ℝ) / 3) := by ring
      _ = ((4 : ℝ) / 9) * t ^ ((5 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
            (1 + x * t) ^ (-(7 : ℝ) / 3) := by rw [htp]

private lemma J1_ode {a : ℝ} (ha : 0 < a) :
    a * (1 + a) * J1'' a + (1 + 2 * a) * J1' a + 2 / 9 * J1 a = 0 := by
  have hint0 := J1_integrable_of_pos ha
  have hint1 : IntegrableOn (fun t : ℝ => (-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
      (1 + a * t) ^ (-(4 : ℝ) / 3)) (Set.Ioo 0 1) volume := by
    refine integrable_beta_23_13.mono'
      (aestronglyMeasurable_J1_term (-(1 : ℝ) / 3) ((2 : ℝ) / 3) (-(2 : ℝ) / 3) (-(4 : ℝ) / 3) a ha) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hpow1 : (1 + a * t) ^ (-(4 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)
    have hpow2 : t ^ ((2 : ℝ) / 3) ≤ t ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht.2.le (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_neg (by norm_num : (-(1 : ℝ) / 3) < 0),
        abs_of_pos (Real.rpow_pos_of_pos ht0 ((2 : ℝ) / 3)),
        abs_of_pos (Real.rpow_pos_of_pos h1t (-(2 : ℝ) / 3)),
        abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 1 + a * t) (-(4 : ℝ) / 3))]
    calc -(-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * (1 + a * t) ^ (-(4 : ℝ) / 3)
        ≤ 1 * t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * 1 := by
          have ha1 : -(-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) ≤ 1 * t ^ (-(1 : ℝ) / 3) :=
            mul_le_mul (by norm_num) hpow2 (by positivity) (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_right ha1 (by positivity)) hpow1 (by positivity) (by positivity)
      _ = t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) := by ring
  have hint2 : IntegrableOn (fun t : ℝ => ((4 : ℝ) / 9) * t ^ ((5 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
      (1 + a * t) ^ (-(7 : ℝ) / 3)) (Set.Ioo 0 1) volume := by
    refine integrable_beta_23_13.mono'
      (aestronglyMeasurable_J1_term ((4 : ℝ) / 9) ((5 : ℝ) / 3) (-(2 : ℝ) / 3) (-(7 : ℝ) / 3) a ha) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hpow1 : (1 + a * t) ^ (-(7 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)
    have hpow2 : t ^ ((5 : ℝ) / 3) ≤ t ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht.2.le (by norm_num)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ((4 : ℝ) / 9) * t ^ ((5 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * (1 + a * t) ^ (-(7 : ℝ) / 3)
        ≤ 1 * t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * 1 := by
          have ha1 : ((4 : ℝ) / 9) * t ^ ((5 : ℝ) / 3) ≤ 1 * t ^ (-(1 : ℝ) / 3) :=
            mul_le_mul (by norm_num) hpow2 (by positivity) (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_right ha1 (by positivity)) hpow1 (by positivity) (by positivity)
      _ = t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) := by ring
  let comb : ℝ → ℝ := fun t =>
    a * (1 + a) * (((4 : ℝ) / 9) * t ^ ((5 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
      (1 + a * t) ^ (-(7 : ℝ) / 3)) +
    (1 + 2 * a) * ((-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
      (1 + a * t) ^ (-(4 : ℝ) / 3)) +
    2 / 9 * (t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * (1 + a * t) ^ (-(1 : ℝ) / 3))
  have hcomb_int : IntegrableOn comb (Set.Ioo 0 1) volume :=
    ((hint2.const_mul _).add (hint1.const_mul _)).add (hint0.const_mul _)
  have hlhs : a * (1 + a) * J1'' a + (1 + 2 * a) * J1' a + 2 / 9 * J1 a =
      ∫ t in (0 : ℝ)..1, comb t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    unfold J1 J1' J1''
    have h12 : IntegrableOn (fun t : ℝ =>
        a * (1 + a) * (((4 : ℝ) / 9) * t ^ ((5 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
          (1 + a * t) ^ (-(7 : ℝ) / 3)) +
        (1 + 2 * a) * ((-(1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
          (1 + a * t) ^ (-(4 : ℝ) / 3))) (Set.Ioo 0 1) volume :=
      (hint2.const_mul _).add (hint1.const_mul _)
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_add (hint2.const_mul _) (hint1.const_mul _),
        ← MeasureTheory.integral_add h12 (hint0.const_mul _)]
  rw [hlhs]
  let F : ℝ → ℝ := fun t => (1 / 3 : ℝ) * t ^ ((2 : ℝ) / 3) * (1 - t) ^ ((1 : ℝ) / 3) *
    (1 + a * t) ^ (-(4 : ℝ) / 3)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (a := 0) (b := 1)
    (f := F) (f' := comb) (fa := 0) (fb := 0) (by norm_num) ?_ ?_ ?_ ?_
  · linarith
  · intro t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1at : 0 < 1 + a * t := by positivity
    have hd1 : HasDerivAt (fun s : ℝ => s ^ ((2 : ℝ) / 3)) ((2 / 3 : ℝ) * t ^ (-(1 : ℝ) / 3)) t := by
      have h := Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl ht0.ne')
      rwa [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num] at h
    have hd2 : HasDerivAt (fun s : ℝ => (1 - s) ^ ((1 : ℝ) / 3))
        ((-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by simp)
      have h2 := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 3) (Or.inl h1t.ne')).comp t h1
      refine h2.congr_deriv ?_
      rw [show (1 : ℝ) / 3 - 1 = -(2 : ℝ) / 3 by norm_num]; ring
    have hd3 : HasDerivAt (fun s : ℝ => (1 + a * s) ^ (-(4 : ℝ) / 3))
        ((-(4 : ℝ) / 3) * a * (1 + a * t) ^ (-(7 : ℝ) / 3)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + a * s) a t :=
        ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul a)).congr_deriv (by simp)
      have h2 := (Real.hasDerivAt_rpow_const (p := -(4 : ℝ) / 3) (Or.inl h1at.ne')).comp t h1
      refine h2.congr_deriv ?_
      rw [show (-(4 : ℝ) / 3) - 1 = -(7 : ℝ) / 3 by norm_num]; ring
    have hprod := ((hd1.const_mul (1 / 3 : ℝ)).mul hd2).mul hd3
    refine hprod.congr_deriv ?_
    have ht1 : t ^ ((2 : ℝ) / 3) = t * t ^ (-(1 : ℝ) / 3) := by
      rw [show t * t ^ (-(1 : ℝ) / 3) = t ^ (1 : ℝ) * t ^ (-(1 : ℝ) / 3) by rw [Real.rpow_one],
          ← Real.rpow_add ht0]; norm_num
    have ht2 : t ^ ((5 : ℝ) / 3) = t ^ 2 * t ^ (-(1 : ℝ) / 3) := by
      rw [show t ^ 2 * t ^ (-(1 : ℝ) / 3) = t ^ (2 : ℝ) * t ^ (-(1 : ℝ) / 3) by rw [← Real.rpow_natCast]; norm_num,
          ← Real.rpow_add ht0]; norm_num
    have h1t1 : (1 - t) ^ ((1 : ℝ) / 3) = (1 - t) * (1 - t) ^ (-(2 : ℝ) / 3) := by
      rw [show (1 - t) * (1 - t) ^ (-(2 : ℝ) / 3) = (1 - t) ^ (1 : ℝ) * (1 - t) ^ (-(2 : ℝ) / 3) by rw [Real.rpow_one],
          ← Real.rpow_add h1t]; norm_num
    have h1at1 : (1 + a * t) ^ (-(4 : ℝ) / 3) = (1 + a * t) * (1 + a * t) ^ (-(7 : ℝ) / 3) := by
      rw [show (1 + a * t) * (1 + a * t) ^ (-(7 : ℝ) / 3) = (1 + a * t) ^ (1 : ℝ) * (1 + a * t) ^ (-(7 : ℝ) / 3) by rw [Real.rpow_one],
          ← Real.rpow_add h1at]; norm_num
    have h1at2 : (1 + a * t) ^ (-(1 : ℝ) / 3) = (1 + a * t) ^ 2 * (1 + a * t) ^ (-(7 : ℝ) / 3) := by
      rw [show (1 + a * t) ^ 2 * (1 + a * t) ^ (-(7 : ℝ) / 3) = (1 + a * t) ^ (2 : ℝ) * (1 + a * t) ^ (-(7 : ℝ) / 3) by rw [← Real.rpow_natCast]; norm_num,
          ← Real.rpow_add h1at]; norm_num
    simp only [Pi.mul_apply, comb]
    rw [ht1, ht2, h1t1, h1at1, h1at2]
    ring
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hcomb_int
  · have hcont : ContinuousAt F 0 :=
      (((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (by norm_num)))).mul
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num)))).mul
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
          (Or.inl (by norm_num))))
    have hF0 : F 0 = 0 := by simp [F]
    simpa [hF0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have hcont : ContinuousAt F 1 := by
      have h1a : 1 + a * (1 : ℝ) ≠ 0 := by linarith
      exact (((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl (by norm_num)))).mul
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by norm_num)))).mul
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
          (Or.inl (by dsimp; exact h1a))))
    have hF1 : F 1 = 0 := by simp [F]
    simpa [hF1] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Derivatives and ODE for J3 -/

private lemma J3_integrable_of_pos {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(2 : ℝ) / 3))
      (Set.Ioo 0 1) volume := by
  refine (integrable_beta_23_23.const_mul (a ^ (-(2 : ℝ) / 3))).mono' ?_ ?_
  · have h := aestronglyMeasurable_J3_term 1 (-(1 : ℝ) / 3) (-(1 : ℝ) / 3) (-(2 : ℝ) / 3) a ha
    simpa [one_mul] using h
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hpow : (a + u) ^ (-(2 : ℝ) / 3) ≤ a ^ (-(2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos ha (by linarith) (by norm_num)
    rw [Real.norm_of_nonneg (by positivity)]
    calc u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(2 : ℝ) / 3)
        ≤ u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * a ^ (-(2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = a ^ (-(2 : ℝ) / 3) * (u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3)) := by ring

private lemma J3_hasDerivAt {a : ℝ} (ha : 0 < a) : HasDerivAt J3 (J3' a) a := by
  have hnhds : Set.Ioo (a / 2) (2 * a) ∈ 𝓝 a := Ioo_mem_nhds (by linarith) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (F := fun x u => u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * (x + u) ^ (-(2 : ℝ) / 3))
    (F' := fun x u => (-(2 : ℝ) / 3) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) *
      (x + u) ^ (-(5 : ℝ) / 3))
    (bound := fun u => (a / 2) ^ (-(5 : ℝ) / 3) * (u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3)))
    hnhds ?_ (J3_integrable_of_pos ha) ?_ ?_ (integrable_beta_23_23.const_mul _) ?_
  · exact h.2
  · filter_upwards [hnhds] with x hx
    have h0 := aestronglyMeasurable_J3_term 1 (-(1 : ℝ) / 3) (-(1 : ℝ) / 3) (-(2 : ℝ) / 3) x (by linarith [hx.1])
    simpa [one_mul] using h0
  · exact aestronglyMeasurable_J3_term (-(2 : ℝ) / 3) (-(1 : ℝ) / 3) (-(1 : ℝ) / 3) (-(5 : ℝ) / 3) a ha
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu x hx
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hpow : (x + u) ^ (-(5 : ℝ) / 3) ≤ (a / 2) ^ (-(5 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hx.1]) (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_neg (by norm_num : (-(2 : ℝ) / 3) < 0),
        abs_of_pos (Real.rpow_pos_of_pos hu0 (-(1 : ℝ) / 3)),
        abs_of_pos (Real.rpow_pos_of_pos h1u (-(1 : ℝ) / 3)),
        abs_of_pos (Real.rpow_pos_of_pos (by linarith [hx.1] : 0 < x + u) (-(5 : ℝ) / 3))]
    calc -(-(2 : ℝ) / 3) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * (x + u) ^ (-(5 : ℝ) / 3)
        ≤ 1 * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * (a / 2) ^ (-(5 : ℝ) / 3) := by
          have ha1 : -(-(2 : ℝ) / 3) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) ≤
              1 * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
          have hxu0 : 0 < x + u := by linarith [hx.1]
          exact mul_le_mul ha1 hpow (by positivity) (by positivity)
      _ = (a / 2) ^ (-(5 : ℝ) / 3) * (u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3)) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu x hx
    have hxu : 0 < x + u := by linarith [hx.1, hu.1]
    have hinner : HasDerivAt (fun y : ℝ => y + u) 1 x :=
      ((hasDerivAt_id x).add (hasDerivAt_const x u)).congr_deriv (by simp)
    have hrpow : HasDerivAt (fun y : ℝ => (y + u) ^ (-(2 : ℝ) / 3))
        ((-(2 : ℝ) / 3) * (x + u) ^ ((-(2 : ℝ) / 3) - 1) * 1) x :=
      (hinner.rpow_const (Or.inl hxu.ne')).congr_deriv (by ring)
    refine (hrpow.const_mul (u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3))).congr_deriv ?_
    rw [show (-(2 : ℝ) / 3) - 1 = -(5 : ℝ) / 3 by norm_num]; ring

private lemma J3'_hasDerivAt {a : ℝ} (ha : 0 < a) : HasDerivAt J3' (J3'' a) a := by
  have hnhds : Set.Ioo (a / 2) (2 * a) ∈ 𝓝 a := Ioo_mem_nhds (by linarith) (by linarith)
  have hint1 : IntegrableOn (fun u : ℝ => (-(2 : ℝ) / 3) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) *
      (a + u) ^ (-(5 : ℝ) / 3)) (Set.Ioo 0 1) volume := by
    refine (integrable_beta_23_23.const_mul (a ^ (-(5 : ℝ) / 3))).mono'
      (aestronglyMeasurable_J3_term (-(2 : ℝ) / 3) (-(1 : ℝ) / 3) (-(1 : ℝ) / 3) (-(5 : ℝ) / 3) a ha) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hpow : (a + u) ^ (-(5 : ℝ) / 3) ≤ a ^ (-(5 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos ha (by linarith) (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_neg (by norm_num : (-(2 : ℝ) / 3) < 0),
        abs_of_pos (Real.rpow_pos_of_pos hu0 (-(1 : ℝ) / 3)),
        abs_of_pos (Real.rpow_pos_of_pos h1u (-(1 : ℝ) / 3)),
        abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < a + u) (-(5 : ℝ) / 3))]
    calc -(-(2 : ℝ) / 3) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(5 : ℝ) / 3)
        ≤ 1 * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * a ^ (-(5 : ℝ) / 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            hpow (by positivity) (by positivity)
      _ = a ^ (-(5 : ℝ) / 3) * (u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3)) := by ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (F := fun x u => (-(2 : ℝ) / 3) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) *
      (x + u) ^ (-(5 : ℝ) / 3))
    (F' := fun x u => ((10 : ℝ) / 9) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) *
      (x + u) ^ (-(8 : ℝ) / 3))
    (bound := fun u => 2 * (a / 2) ^ (-(8 : ℝ) / 3) * (u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3)))
    hnhds ?_ hint1 ?_ ?_ (integrable_beta_23_23.const_mul _) ?_
  · exact h.2
  · filter_upwards [hnhds] with x hx
    exact aestronglyMeasurable_J3_term (-(2 : ℝ) / 3) (-(1 : ℝ) / 3) (-(1 : ℝ) / 3) (-(5 : ℝ) / 3) x (by linarith [hx.1])
  · exact aestronglyMeasurable_J3_term ((10 : ℝ) / 9) (-(1 : ℝ) / 3) (-(1 : ℝ) / 3) (-(8 : ℝ) / 3) a ha
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu x hx
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hxu0 : 0 < x + u := by linarith [hx.1]
    have hpow : (x + u) ^ (-(8 : ℝ) / 3) ≤ (a / 2) ^ (-(8 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hx.1]) (by norm_num)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ((10 : ℝ) / 9) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * (x + u) ^ (-(8 : ℝ) / 3)
        ≤ 2 * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * (a / 2) ^ (-(8 : ℝ) / 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            hpow (by positivity) (by positivity)
      _ = 2 * (a / 2) ^ (-(8 : ℝ) / 3) * (u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3)) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu x hx
    have hxu : 0 < x + u := by linarith [hx.1, hu.1]
    have hinner : HasDerivAt (fun y : ℝ => y + u) 1 x :=
      ((hasDerivAt_id x).add (hasDerivAt_const x u)).congr_deriv (by simp)
    have hrpow : HasDerivAt (fun y : ℝ => (y + u) ^ (-(5 : ℝ) / 3))
        ((-(5 : ℝ) / 3) * (x + u) ^ ((-(5 : ℝ) / 3) - 1) * 1) x :=
      (hinner.rpow_const (Or.inl hxu.ne')).congr_deriv (by ring)
    refine (hrpow.const_mul ((-(2 : ℝ) / 3) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3))).congr_deriv ?_
    rw [show (-(5 : ℝ) / 3) - 1 = -(8 : ℝ) / 3 by norm_num]; ring

private lemma J3_ode {a : ℝ} (ha : 0 < a) :
    a * (1 + a) * J3'' a + (1 + 2 * a) * J3' a + 2 / 9 * J3 a = 0 := by
  have hint0 := J3_integrable_of_pos ha
  have hint1 : IntegrableOn (fun u : ℝ => (-(2 : ℝ) / 3) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) *
      (a + u) ^ (-(5 : ℝ) / 3)) (Set.Ioo 0 1) volume := by
    refine (integrable_beta_23_23.const_mul (a ^ (-(5 : ℝ) / 3))).mono'
      (aestronglyMeasurable_J3_term (-(2 : ℝ) / 3) (-(1 : ℝ) / 3) (-(1 : ℝ) / 3) (-(5 : ℝ) / 3) a ha) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hpow : (a + u) ^ (-(5 : ℝ) / 3) ≤ a ^ (-(5 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos ha (by linarith) (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_neg (by norm_num : (-(2 : ℝ) / 3) < 0),
        abs_of_pos (Real.rpow_pos_of_pos hu0 (-(1 : ℝ) / 3)),
        abs_of_pos (Real.rpow_pos_of_pos h1u (-(1 : ℝ) / 3)),
        abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < a + u) (-(5 : ℝ) / 3))]
    calc -(-(2 : ℝ) / 3) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(5 : ℝ) / 3)
        ≤ 1 * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * a ^ (-(5 : ℝ) / 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            hpow (by positivity) (by positivity)
      _ = a ^ (-(5 : ℝ) / 3) * (u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3)) := by ring
  have hint2 : IntegrableOn (fun u : ℝ => ((10 : ℝ) / 9) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) *
      (a + u) ^ (-(8 : ℝ) / 3)) (Set.Ioo 0 1) volume := by
    refine (integrable_beta_23_23.const_mul (2 * a ^ (-(8 : ℝ) / 3))).mono'
      (aestronglyMeasurable_J3_term ((10 : ℝ) / 9) (-(1 : ℝ) / 3) (-(1 : ℝ) / 3) (-(8 : ℝ) / 3) a ha) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hpow : (a + u) ^ (-(8 : ℝ) / 3) ≤ a ^ (-(8 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos ha (by linarith) (by norm_num)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ((10 : ℝ) / 9) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(8 : ℝ) / 3)
        ≤ 2 * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * a ^ (-(8 : ℝ) / 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            hpow (by positivity) (by positivity)
      _ = 2 * a ^ (-(8 : ℝ) / 3) * (u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3)) := by ring
  let comb : ℝ → ℝ := fun u =>
    a * (1 + a) * (((10 : ℝ) / 9) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) *
      (a + u) ^ (-(8 : ℝ) / 3)) +
    (1 + 2 * a) * ((-(2 : ℝ) / 3) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) *
      (a + u) ^ (-(5 : ℝ) / 3)) +
    2 / 9 * (u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(2 : ℝ) / 3))
  have hcomb_int : IntegrableOn comb (Set.Ioo 0 1) volume :=
    ((hint2.const_mul _).add (hint1.const_mul _)).add (hint0.const_mul _)
  have hlhs : a * (1 + a) * J3'' a + (1 + 2 * a) * J3' a + 2 / 9 * J3 a =
      ∫ u in (0 : ℝ)..1, comb u := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    unfold J3 J3' J3''
    have h12 : IntegrableOn (fun u : ℝ =>
        a * (1 + a) * (((10 : ℝ) / 9) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) *
          (a + u) ^ (-(8 : ℝ) / 3)) +
        (1 + 2 * a) * ((-(2 : ℝ) / 3) * u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) *
          (a + u) ^ (-(5 : ℝ) / 3))) (Set.Ioo 0 1) volume :=
      (hint2.const_mul _).add (hint1.const_mul _)
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_add (hint2.const_mul _) (hint1.const_mul _),
        ← MeasureTheory.integral_add h12 (hint0.const_mul _)]
  rw [hlhs]
  let G : ℝ → ℝ := fun u => (2 / 3 : ℝ) * u ^ ((2 : ℝ) / 3) * (1 - u) ^ ((2 : ℝ) / 3) *
    (a + u) ^ (-(5 : ℝ) / 3)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (a := 0) (b := 1)
    (f := G) (f' := comb) (fa := 0) (fb := 0) (by norm_num) ?_ ?_ ?_ ?_
  · linarith
  · intro u hu
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hau : 0 < a + u := by positivity
    have hd1 : HasDerivAt (fun s : ℝ => s ^ ((2 : ℝ) / 3)) ((2 / 3 : ℝ) * u ^ (-(1 : ℝ) / 3)) u := by
      have h := Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl hu0.ne')
      rwa [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num] at h
    have hd2 : HasDerivAt (fun s : ℝ => (1 - s) ^ ((2 : ℝ) / 3))
        ((-(2 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3)) u := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by simp)
      have h2 := (Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl h1u.ne')).comp u h1
      refine h2.congr_deriv ?_
      rw [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num]; ring
    have hd3 : HasDerivAt (fun s : ℝ => (a + s) ^ (-(5 : ℝ) / 3))
        ((-(5 : ℝ) / 3) * (a + u) ^ (-(8 : ℝ) / 3)) u := by
      have h1 : HasDerivAt (fun s : ℝ => a + s) 1 u :=
        ((hasDerivAt_const u a).add (hasDerivAt_id u)).congr_deriv (by simp)
      have h2 := (Real.hasDerivAt_rpow_const (p := -(5 : ℝ) / 3) (Or.inl hau.ne')).comp u h1
      refine h2.congr_deriv ?_
      rw [show (-(5 : ℝ) / 3) - 1 = -(8 : ℝ) / 3 by norm_num]; ring
    have hprod := ((hd1.const_mul (2 / 3 : ℝ)).mul hd2).mul hd3
    refine hprod.congr_deriv ?_
    have hu1 : u ^ ((2 : ℝ) / 3) = u * u ^ (-(1 : ℝ) / 3) := by
      rw [show u * u ^ (-(1 : ℝ) / 3) = u ^ (1 : ℝ) * u ^ (-(1 : ℝ) / 3) by rw [Real.rpow_one],
          ← Real.rpow_add hu0]; norm_num
    have h1u1 : (1 - u) ^ ((2 : ℝ) / 3) = (1 - u) * (1 - u) ^ (-(1 : ℝ) / 3) := by
      rw [show (1 - u) * (1 - u) ^ (-(1 : ℝ) / 3) = (1 - u) ^ (1 : ℝ) * (1 - u) ^ (-(1 : ℝ) / 3) by rw [Real.rpow_one],
          ← Real.rpow_add h1u]; norm_num
    have hau1 : (a + u) ^ (-(5 : ℝ) / 3) = (a + u) * (a + u) ^ (-(8 : ℝ) / 3) := by
      rw [show (a + u) * (a + u) ^ (-(8 : ℝ) / 3) = (a + u) ^ (1 : ℝ) * (a + u) ^ (-(8 : ℝ) / 3) by rw [Real.rpow_one],
          ← Real.rpow_add hau]; norm_num
    have hau2 : (a + u) ^ (-(2 : ℝ) / 3) = (a + u) ^ 2 * (a + u) ^ (-(8 : ℝ) / 3) := by
      rw [show (a + u) ^ 2 * (a + u) ^ (-(8 : ℝ) / 3) = (a + u) ^ (2 : ℝ) * (a + u) ^ (-(8 : ℝ) / 3) by rw [← Real.rpow_natCast]; norm_num,
          ← Real.rpow_add hau]; norm_num
    simp only [Pi.mul_apply, comb]
    rw [hu1, h1u1, hau1, hau2]
    ring
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hcomb_int
  · have hcont : ContinuousAt G 0 :=
      (((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (by norm_num)))).mul
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num)))).mul
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by dsimp; linarith))))
    have hG0 : G 0 = 0 := by simp [G]
    simpa [hG0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have hcont : ContinuousAt G 1 :=
      (((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl (by norm_num)))).mul
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by norm_num)))).mul
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by dsimp; linarith))))
    have hG1 : G 1 = 0 := by simp [G]
    simpa [hG1] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Asymptotics of J1 and J3 as a → 0⁺ and a → +∞ -/

private lemma J1_tendsto_zero : Tendsto J1 (𝓝[>] 0) (𝓝 (2 * Real.pi / Real.sqrt 3)) := by
  rw [← beta_val_23_13]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun t : ℝ => t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3))
    ?_ ?_ integrable_beta_23_13 ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have h0 := aestronglyMeasurable_J1_term 1 (-(1 : ℝ) / 3) (-(2 : ℝ) / 3) (-(1 : ℝ) / 3) a ha
    simpa [one_mul] using h0
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have ha0 : 0 < a := Set.mem_Ioi.mp ha
    have h1at : 1 ≤ 1 + a * t := by nlinarith
    have hpow : (1 + a * t) ^ (-(1 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1at (by norm_num)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hpow
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 : Tendsto (fun a : ℝ => (1 + a * t) ^ (-(1 : ℝ) / 3)) (𝓝[>] 0) (𝓝 ((1 + 0 * t) ^ (-(1 : ℝ) / 3))) :=
      (((tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)).rpow_const
        (Or.inl (by norm_num)))).mono_left nhdsWithin_le_nhds
    simp only [zero_mul, add_zero, Real.one_rpow] at h1
    simpa [mul_one] using h1.const_mul (t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3))

private lemma J1_tendsto_atTop :
    Tendsto (fun a : ℝ => a ^ ((1 : ℝ) / 3) * J1 a) atTop
      (𝓝 (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi))) := by
  rw [← beta_val_13_13]
  have hrew : ∀ᶠ a : ℝ in atTop,
      a ^ ((1 : ℝ) / 3) * J1 a =
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
          (a⁻¹ + t) ^ (-(1 : ℝ) / 3) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    unfold J1
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have h1at : 1 + a * t = a * (a⁻¹ + t) := by field_simp
    rw [h1at, Real.mul_rpow ha.le (by positivity)]
    have hcan : a ^ ((1 : ℝ) / 3) * a ^ (-(1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add ha]; norm_num
    calc a ^ ((1 : ℝ) / 3) * (t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) *
            (a ^ (-(1 : ℝ) / 3) * (a⁻¹ + t) ^ (-(1 : ℝ) / 3)))
        = (a ^ ((1 : ℝ) / 3) * a ^ (-(1 : ℝ) / 3)) *
            (t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * (a⁻¹ + t) ^ (-(1 : ℝ) / 3)) := by ring
      _ = t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * (a⁻¹ + t) ^ (-(1 : ℝ) / 3) := by
          rw [hcan, one_mul]
  refine (Tendsto.congr' (EventuallyEq.symm hrew)) ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun t : ℝ => t ^ (-(2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3))
    ?_ ?_ integrable_beta_13_13 ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have h0 := aestronglyMeasurable_J3_term 1 (-(1 : ℝ) / 3) (-(2 : ℝ) / 3) (-(1 : ℝ) / 3) a⁻¹ (inv_pos.mpr ha)
    simpa [one_mul] using h0
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hpow : (a⁻¹ + t) ^ (-(1 : ℝ) / 3) ≤ t ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos ht0 (by linarith [inv_pos.mpr ha]) (by norm_num)
    rw [Real.norm_of_nonneg (by positivity)]
    have htp : t ^ (-(1 : ℝ) / 3) * t ^ (-(1 : ℝ) / 3) = t ^ (-(2 : ℝ) / 3) := by
      rw [← Real.rpow_add ht0]; norm_num
    calc t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * (a⁻¹ + t) ^ (-(1 : ℝ) / 3)
        ≤ t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * t ^ (-(1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (t ^ (-(1 : ℝ) / 3) * t ^ (-(1 : ℝ) / 3)) * (1 - t) ^ (-(2 : ℝ) / 3) := by ring
      _ = t ^ (-(2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) := by rw [htp]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have h1 : Tendsto (fun a : ℝ => (a⁻¹ + t) ^ (-(1 : ℝ) / 3)) atTop (𝓝 ((0 + t) ^ (-(1 : ℝ) / 3))) :=
      (tendsto_inv_atTop_zero.add tendsto_const_nhds).rpow_const (Or.inl (by linarith))
    rw [zero_add] at h1
    have htp : t ^ (-(1 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) * t ^ (-(1 : ℝ) / 3) =
        t ^ (-(2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) := by
      have h : t ^ (-(1 : ℝ) / 3) * t ^ (-(1 : ℝ) / 3) = t ^ (-(2 : ℝ) / 3) := by
        rw [← Real.rpow_add ht0]; norm_num
      rw [← h]; ring
    rw [← htp]
    exact h1.const_mul _

private lemma J3_tendsto_atTop :
    Tendsto (fun a : ℝ => a ^ ((1 : ℝ) / 3) * J3 a) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) :=
    ⟨_, rfl⟩
  have hhi : Tendsto (fun a : ℝ => a ^ (-(1 : ℝ) / 3) * B) atTop (𝓝 0) := by
    have h0 : Tendsto (fun a : ℝ => a ^ (-((1 : ℝ) / 3))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)
    have h0' : Tendsto (fun a : ℝ => a ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
      simpa [neg_div] using h0
    simpa [zero_mul] using h0'.mul_const B
  refine squeeze_zero' ?_ ?_ hhi
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hJ : 0 ≤ J3 a := MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun u hu => by
      have hu0 : 0 < u := hu.1
      have h1u : 0 < 1 - u := sub_pos.mpr hu.2
      positivity
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hJ : J3 a ≤ a ^ (-(2 : ℝ) / 3) * B := by
      rw [hB]
      unfold J3
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_mono_on (J3_integrable_of_pos ha)
        (integrable_beta_23_23.const_mul _) measurableSet_Ioo fun u hu => ?_
      have hu0 : 0 < u := hu.1
      have h1u : 0 < 1 - u := sub_pos.mpr hu.2
      have hpow : (a + u) ^ (-(2 : ℝ) / 3) ≤ a ^ (-(2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_nonpos ha (by linarith) (by norm_num)
      calc u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(2 : ℝ) / 3)
          ≤ u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) * a ^ (-(2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = a ^ (-(2 : ℝ) / 3) * (u ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3)) := by ring
    have hmul := mul_le_mul_of_nonneg_left hJ (Real.rpow_pos_of_pos ha ((1 : ℝ) / 3)).le
    have hpow : a ^ ((1 : ℝ) / 3) * a ^ (-(2 : ℝ) / 3) = a ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_add ha]; norm_num
    calc a ^ ((1 : ℝ) / 3) * J3 a ≤ a ^ ((1 : ℝ) / 3) * (a ^ (-(2 : ℝ) / 3) * B) := hmul
      _ = (a ^ ((1 : ℝ) / 3) * a ^ (-(2 : ℝ) / 3)) * B := by ring
      _ = a ^ (-(1 : ℝ) / 3) * B := by rw [hpow]

/-! ### Limit of J3(a) + log a as a → 0⁺ via two explicit FTC calculations -/

private lemma J3A_exact {a : ℝ} (ha : 0 < a) :
    ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(2 : ℝ) / 3) =
      (-Real.log (1 - (1 + a) ^ (-(1 : ℝ) / 3)) +
        (1 / 2 : ℝ) * Real.log (1 + (1 + a) ^ (-(1 : ℝ) / 3) + ((1 + a) ^ (-(1 : ℝ) / 3)) ^ 2) -
        Real.sqrt 3 * Real.arctan ((2 * (1 + a) ^ (-(1 : ℝ) / 3) + 1) / Real.sqrt 3)) -
      (-Real.sqrt 3 * Real.arctan (1 / Real.sqrt 3)) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let x : ℝ → ℝ := fun u => (u / (a + u)) ^ ((1 : ℝ) / 3)
  let F : ℝ → ℝ := fun u =>
    -Real.log (1 - x u) + (1 / 2 : ℝ) * Real.log (1 + x u + x u ^ 2) -
      Real.sqrt 3 * Real.arctan ((2 * x u + 1) / Real.sqrt 3)
  have hx_bounds : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < x u ∧ x u < 1 := by
    intro u hu
    have hq0 : 0 < u / (a + u) := div_pos hu.1 (by linarith [hu.1])
    have hq1 : u / (a + u) < 1 := (div_lt_one (by linarith [hu.1])).mpr (by linarith)
    refine ⟨Real.rpow_pos_of_pos hq0 _, ?_⟩
    have hlt := Real.rpow_lt_rpow hq0.le hq1 (by norm_num : (0 : ℝ) < 1 / 3)
    rw [Real.one_rpow] at hlt
    exact hlt
  have hx_cube : ∀ u ∈ Set.Ioo (0 : ℝ) 1, x u ^ 3 = u / (a + u) := by
    intro u hu
    have hq0 : 0 ≤ u / (a + u) := (div_pos hu.1 (by linarith [hu.1])).le
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]; norm_num
  have hint : IntervalIntegrable (fun u : ℝ => u ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(2 : ℝ) / 3)) volume 0 1 := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 : ℝ) / 3)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : ContinuousOn (fun u : ℝ => (a + u) ^ (-(2 : ℝ) / 3)) (Set.uIcc 0 1) := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      exact ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (by dsimp; linarith [hu.1]))).continuousWithinAt
    exact h1.mul_continuousOn h2
  have hF_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (u ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(2 : ℝ) / 3)) u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hau : 0 < a + u := by linarith
    have hq0 : 0 < u / (a + u) := div_pos hu0 hau
    rcases hx_bounds u hu with ⟨hx0, hx1⟩
    have hxc := hx_cube u hu
    have hq_deriv : HasDerivAt (fun s : ℝ => s / (a + s)) (a / (a + u) ^ 2) u := by
      refine ((hasDerivAt_id u).div ((hasDerivAt_const u a).add (hasDerivAt_id u)) hau.ne').congr_deriv ?_
      simp
    have hx_deriv : HasDerivAt x (a / (3 * x u ^ 2 * (a + u) ^ 2)) u := by
      have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 3) (Or.inl hq0.ne')).comp u hq_deriv
      refine h.congr_deriv ?_
      have hxp : (u / (a + u)) ^ ((1 : ℝ) / 3 - 1) = 1 / x u ^ 2 := by
        dsimp only [x]
        rw [show (1 : ℝ) / 3 - 1 = -((2 : ℝ) / 3) by norm_num, Real.rpow_neg hq0.le, one_div]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
      rw [hxp]
      have hxne : x u ≠ 0 := hx0.ne'
      have haune : a + u ≠ 0 := hau.ne'
      field_simp
    have h1mx : 1 - x u ≠ 0 := by linarith
    have hquad : 0 < 1 + x u + x u ^ 2 := by nlinarith
    have hterm1 : HasDerivAt (fun s => -Real.log (1 - x s))
        ((1 / (1 - x u)) * (a / (3 * x u ^ 2 * (a + u) ^ 2))) u := by
      have h := (((hasDerivAt_const u (1 : ℝ)).sub hx_deriv).log h1mx).neg
      refine h.congr_deriv ?_; simp; ring
    have hterm2 : HasDerivAt (fun s => (1 / 2 : ℝ) * Real.log (1 + x s + x s ^ 2))
        (((2 * x u + 1) / (2 * (1 + x u + x u ^ 2))) * (a / (3 * x u ^ 2 * (a + u) ^ 2))) u := by
      have hin : HasDerivAt (fun s => 1 + x s + x s ^ 2)
          ((1 + 2 * x u) * (a / (3 * x u ^ 2 * (a + u) ^ 2))) u := by
        have h1 := ((hasDerivAt_const u (1 : ℝ)).add hx_deriv).add (hx_deriv.pow 2)
        refine h1.congr_deriv ?_; simp; ring
      have h := (hin.log hquad.ne').const_mul (1 / 2 : ℝ)
      refine h.congr_deriv ?_
      have hqne : 1 + x u + x u ^ 2 ≠ 0 := hquad.ne'
      field_simp; ring
    have hterm3 : HasDerivAt (fun s => Real.sqrt 3 * Real.arctan ((2 * x s + 1) / Real.sqrt 3))
        ((3 / (2 * (1 + x u + x u ^ 2))) * (a / (3 * x u ^ 2 * (a + u) ^ 2))) u := by
      have h3ne : Real.sqrt 3 ≠ 0 := by positivity
      have hin : HasDerivAt (fun s => (2 * x s + 1) / Real.sqrt 3)
          ((2 / Real.sqrt 3) * (a / (3 * x u ^ 2 * (a + u) ^ 2))) u := by
        have h1 := (((hx_deriv.const_mul 2).add (hasDerivAt_const u (1 : ℝ))).div_const (Real.sqrt 3))
        refine h1.congr_deriv ?_; ring
      have h := ((Real.hasDerivAt_arctan ((2 * x u + 1) / Real.sqrt 3)).comp u hin).const_mul (Real.sqrt 3)
      refine h.congr_deriv ?_
      have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hden : 1 + ((2 * x u + 1) / Real.sqrt 3) ^ 2 = 4 * (1 + x u + x u ^ 2) / 3 := by
        rw [div_pow, h3sq]; field_simp; ring
      rw [hden]
      have hqne : 1 + x u + x u ^ 2 ≠ 0 := hquad.ne'
      field_simp; ring
    refine ((hterm1.add hterm2).sub hterm3).congr_deriv ?_
    have h1mc : 1 - x u ^ 3 = a / (a + u) := by
      rw [hxc]; field_simp; ring
    have hfactor : (1 - x u) * (1 + x u + x u ^ 2) = 1 - x u ^ 3 := by ring
    have hsum : 1 / (1 - x u) + (2 * x u + 1) / (2 * (1 + x u + x u ^ 2)) -
        3 / (2 * (1 + x u + x u ^ 2)) = 3 * x u / (1 - x u ^ 3) := by
      have hqne : 1 + x u + x u ^ 2 ≠ 0 := hquad.ne'
      have h1cne : 1 - x u ^ 3 ≠ 0 := by rw [← hfactor]; exact mul_ne_zero h1mx hqne
      rw [← hfactor]
      field_simp; ring
    have hcomb : (1 / (1 - x u)) * (a / (3 * x u ^ 2 * (a + u) ^ 2)) +
        ((2 * x u + 1) / (2 * (1 + x u + x u ^ 2))) * (a / (3 * x u ^ 2 * (a + u) ^ 2)) -
        (3 / (2 * (1 + x u + x u ^ 2))) * (a / (3 * x u ^ 2 * (a + u) ^ 2)) =
        1 / (x u * (a + u)) := by
      calc _ = (1 / (1 - x u) + (2 * x u + 1) / (2 * (1 + x u + x u ^ 2)) -
              3 / (2 * (1 + x u + x u ^ 2))) * (a / (3 * x u ^ 2 * (a + u) ^ 2)) := by ring
        _ = (3 * x u / (1 - x u ^ 3)) * (a / (3 * x u ^ 2 * (a + u) ^ 2)) := by rw [hsum]
        _ = (3 * x u / (a / (a + u))) * (a / (3 * x u ^ 2 * (a + u) ^ 2)) := by rw [h1mc]
        _ = 1 / (x u * (a + u)) := by
            have hxne : x u ≠ 0 := hx0.ne'
            have haune : a + u ≠ 0 := hau.ne'
            have hane : a ≠ 0 := ha.ne'
            field_simp
    rw [hcomb]
    dsimp only [x]
    rw [Real.div_rpow hu0.le hau.le]
    have h1 : u ^ (-(1 : ℝ) / 3) = (u ^ ((1 : ℝ) / 3))⁻¹ := by
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hu0.le]
    have h2 : (a + u) ^ (-(2 : ℝ) / 3) = (a + u) ^ ((1 : ℝ) / 3) / (a + u) := by
      rw [eq_div_iff hau.ne']
      rw [show (a + u) ^ (-(2 : ℝ) / 3) * (a + u) = (a + u) ^ (-(2 : ℝ) / 3) * (a + u) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hau]; norm_num
    rw [h1, h2]
    have hp1 : u ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
    have hp2 : (a + u) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hau _).ne'
    have haune : a + u ≠ 0 := hau.ne'
    field_simp
  have hx0_lim : Tendsto x (𝓝[>] 0) (𝓝 0) := by
    have hq : Tendsto (fun u : ℝ => u / (a + u)) (𝓝[>] 0) (𝓝 (0 / (a + 0))) :=
      (tendsto_id.div (tendsto_const_nhds.add tendsto_id) (by linarith)).mono_left nhdsWithin_le_nhds
    rw [zero_div] at hq
    have hr := hq.rpow_const (p := (1 : ℝ) / 3) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] at hr
    exact hr
  have hx1_lim : Tendsto x (𝓝[<] 1) (𝓝 ((1 + a) ^ (-(1 : ℝ) / 3))) := by
    have hq : Tendsto (fun u : ℝ => u / (a + u)) (𝓝[<] 1) (𝓝 (1 / (a + 1))) :=
      (tendsto_id.div (tendsto_const_nhds.add tendsto_id) (by linarith)).mono_left nhdsWithin_le_nhds
    have hr := hq.rpow_const (p := (1 : ℝ) / 3) (Or.inl (by positivity))
    have heq : (1 / (a + 1)) ^ ((1 : ℝ) / 3) = (1 + a) ^ (-(1 : ℝ) / 3) := by
      rw [one_div, Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith), add_comm]
      congr 1; ring
    rwa [heq] at hr
  have hF0_lim : Tendsto F (𝓝[>] 0) (𝓝 (-Real.sqrt 3 * Real.arctan (1 / Real.sqrt 3))) := by
    have h1 : Tendsto (fun u => -Real.log (1 - x u)) (𝓝[>] 0) (𝓝 (-Real.log (1 - 0))) :=
      ((tendsto_const_nhds.sub hx0_lim).log (by norm_num)).neg
    have h2 : Tendsto (fun u => (1 / 2 : ℝ) * Real.log (1 + x u + x u ^ 2)) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * Real.log (1 + 0 + 0 ^ 2))) :=
      (((tendsto_const_nhds.add hx0_lim).add (hx0_lim.pow 2)).log (by norm_num)).const_mul _
    have h3 : Tendsto (fun u => Real.sqrt 3 * Real.arctan ((2 * x u + 1) / Real.sqrt 3)) (𝓝[>] 0)
        (𝓝 (Real.sqrt 3 * Real.arctan ((2 * 0 + 1) / Real.sqrt 3))) :=
      (Real.continuous_arctan.continuousAt.tendsto.comp
        (((hx0_lim.const_mul 2).add tendsto_const_nhds).div_const _)).const_mul _
    simpa [F] using (h1.add h2).sub h3
  have hF1_lim : Tendsto F (𝓝[<] 1)
      (𝓝 (-Real.log (1 - (1 + a) ^ (-(1 : ℝ) / 3)) +
        (1 / 2 : ℝ) * Real.log (1 + (1 + a) ^ (-(1 : ℝ) / 3) + ((1 + a) ^ (-(1 : ℝ) / 3)) ^ 2) -
        Real.sqrt 3 * Real.arctan ((2 * (1 + a) ^ (-(1 : ℝ) / 3) + 1) / Real.sqrt 3))) := by
    set c := (1 + a) ^ (-(1 : ℝ) / 3)
    have hc0 : 0 < c := Real.rpow_pos_of_pos (by linarith) _
    have hc1 : c < 1 := by
      have : (1 + a) ^ (-(1 : ℝ) / 3) < 1 ^ (-(1 : ℝ) / 3) :=
        Real.rpow_lt_rpow_of_neg (by norm_num) (by linarith) (by norm_num)
      simpa using this
    have h1 : Tendsto (fun u => -Real.log (1 - x u)) (𝓝[<] 1) (𝓝 (-Real.log (1 - c))) :=
      ((tendsto_const_nhds.sub hx1_lim).log (by linarith)).neg
    have h2 : Tendsto (fun u => (1 / 2 : ℝ) * Real.log (1 + x u + x u ^ 2)) (𝓝[<] 1)
        (𝓝 ((1 / 2 : ℝ) * Real.log (1 + c + c ^ 2))) :=
      (((tendsto_const_nhds.add hx1_lim).add (hx1_lim.pow 2)).log (by nlinarith)).const_mul _
    have h3 : Tendsto (fun u => Real.sqrt 3 * Real.arctan ((2 * x u + 1) / Real.sqrt 3)) (𝓝[<] 1)
        (𝓝 (Real.sqrt 3 * Real.arctan ((2 * c + 1) / Real.sqrt 3))) :=
      (Real.continuous_arctan.continuousAt.tendsto.comp
        (((hx1_lim.const_mul 2).add tendsto_const_nhds).div_const _)).const_mul _
    exact (h1.add h2).sub h3
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num) hF_deriv hint hF0_lim hF1_lim

private lemma J3B_exact :
    ∫ u in Set.Ioo (0 : ℝ) 1, ((1 - u) ^ (-(1 : ℝ) / 3) - 1) / u =
      (3 / 2 : ℝ) * Real.log 3 - Real.pi / (2 * Real.sqrt 3) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let w : ℝ → ℝ := fun u => (1 - u) ^ ((1 : ℝ) / 3)
  let G : ℝ → ℝ := fun u =>
    -(3 / 2 : ℝ) * Real.log (1 + w u + w u ^ 2) +
      Real.sqrt 3 * Real.arctan ((2 * w u + 1) / Real.sqrt 3)
  have hw_bounds : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < w u ∧ w u < 1 := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    refine ⟨Real.rpow_pos_of_pos h1u _, ?_⟩
    have hlt := Real.rpow_lt_rpow h1u.le (by linarith [hu.1] : 1 - u < 1) (by norm_num : (0 : ℝ) < 1 / 3)
    rw [Real.one_rpow] at hlt; exact hlt
  have hw_cube : ∀ u ∈ Set.Ioo (0 : ℝ) 1, w u ^ 3 = 1 - u := by
    intro u hu
    dsimp only [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hu.2).le]; norm_num
  have hint_dom : IntegrableOn (fun u : ℝ => ((1 - u) ^ (-(1 : ℝ) / 3) - 1) / u) (Set.Ioo 0 1) volume := by
    have hint1 : IntegrableOn (fun u : ℝ => (1 - u) ^ (-(1 : ℝ) / 3)) (Set.Ioo 0 1) volume := by
      have h := beta_integrable (p := 1) (q := 2 / 3) (by norm_num) (by norm_num)
      norm_num at h
      simpa [show (-(1 : ℝ) / 3) = -(1 / 3 : ℝ) by ring] using h
    refine hint1.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      intro u hu
      exact ((((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (by dsimp; linarith [hu.2]))).sub continuousAt_const).div continuousAt_id
        (by dsimp; linarith [hu.1])).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have h1u : 0 < 1 - u := sub_pos.mpr hu.2
      rcases hw_bounds u hu with ⟨hw0, hw1⟩
      have hwc := hw_cube u hu
      set y := w u
      have hinv : (1 - u) ^ (-(1 : ℝ) / 3) = y⁻¹ := by
        dsimp only [y, w]; rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg h1u.le]
      have hnum : (1 - u) ^ (-(1 : ℝ) / 3) - 1 = (1 - y) / y := by
        rw [hinv]; field_simp
      have hu_eq : u = (1 - y) * (1 + y + y ^ 2) := by linarith [hwc]
      have hval : ((1 - u) ^ (-(1 : ℝ) / 3) - 1) / u = 1 / (y * (1 + y + y ^ 2)) := by
        rw [hnum, hu_eq]
        have h1mw : 1 - y ≠ 0 := by linarith
        have hq : 1 + y + y ^ 2 ≠ 0 := by nlinarith
        field_simp
      rw [hval, Real.norm_of_nonneg (by positivity), hinv, one_div]
      refine inv_anti₀ hw0 ?_
      have : 1 ≤ 1 + y + y ^ 2 := by nlinarith
      nlinarith
  have hG_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt G (((1 - u) ^ (-(1 : ℝ) / 3) - 1) / u) u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    rcases hw_bounds u hu with ⟨hw0, hw1⟩
    have hwc := hw_cube u hu
    have hw_deriv : HasDerivAt w (-1 / (3 * w u ^ 2)) u := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by simp)
      have h2 := h1.rpow_const (p := (1 : ℝ) / 3) (Or.inl h1u.ne')
      refine h2.congr_deriv ?_
      have hwp : (1 - u) ^ ((1 : ℝ) / 3 - 1) = 1 / w u ^ 2 := by
        dsimp only [w]
        rw [show (1 : ℝ) / 3 - 1 = -((2 : ℝ) / 3) by norm_num, Real.rpow_neg h1u.le, one_div]
        congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul h1u.le]; norm_num
      rw [hwp]; field_simp
    have hquad : 0 < 1 + w u + w u ^ 2 := by nlinarith
    have hterm1 : HasDerivAt (fun s => -(3 / 2 : ℝ) * Real.log (1 + w s + w s ^ 2))
        ((-(3 / 2 : ℝ) * (1 + 2 * w u) / (1 + w u + w u ^ 2)) * (-1 / (3 * w u ^ 2))) u := by
      have hin : HasDerivAt (fun s => 1 + w s + w s ^ 2)
          ((1 + 2 * w u) * (-1 / (3 * w u ^ 2))) u := by
        have h1 := ((hasDerivAt_const u (1 : ℝ)).add hw_deriv).add (hw_deriv.pow 2)
        refine h1.congr_deriv ?_; simp; ring
      have h := (hin.log hquad.ne').const_mul (-(3 / 2 : ℝ))
      refine h.congr_deriv ?_
      have hqne : 1 + w u + w u ^ 2 ≠ 0 := hquad.ne'
      field_simp
    have hterm2 : HasDerivAt (fun s => Real.sqrt 3 * Real.arctan ((2 * w s + 1) / Real.sqrt 3))
        ((3 / (2 * (1 + w u + w u ^ 2))) * (-1 / (3 * w u ^ 2))) u := by
      have h3ne : Real.sqrt 3 ≠ 0 := by positivity
      have hin : HasDerivAt (fun s => (2 * w s + 1) / Real.sqrt 3)
          ((2 / Real.sqrt 3) * (-1 / (3 * w u ^ 2))) u := by
        have h1 := (((hw_deriv.const_mul 2).add (hasDerivAt_const u (1 : ℝ))).div_const (Real.sqrt 3))
        refine h1.congr_deriv ?_; ring
      have h := ((Real.hasDerivAt_arctan ((2 * w u + 1) / Real.sqrt 3)).comp u hin).const_mul (Real.sqrt 3)
      refine h.congr_deriv ?_
      have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hden : 1 + ((2 * w u + 1) / Real.sqrt 3) ^ 2 = 4 * (1 + w u + w u ^ 2) / 3 := by
        rw [div_pow, h3sq]; field_simp; ring
      rw [hden]
      have hqne : 1 + w u + w u ^ 2 ≠ 0 := hquad.ne'
      field_simp; ring
    refine (hterm1.add hterm2).congr_deriv ?_
    set y := w u
    have hinv : (1 - u) ^ (-(1 : ℝ) / 3) = y⁻¹ := by
      dsimp only [y, w]; rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg h1u.le]
    have hu_eq : u = (1 - y) * (1 + y + y ^ 2) := by linarith [hwc]
    rw [hinv, hu_eq]
    have h1mw : 1 - y ≠ 0 := by linarith
    have hwne : y ≠ 0 := hw0.ne'
    have hqne : 1 + y + y ^ 2 ≠ 0 := hquad.ne'
    field_simp; ring
  have hw0_lim : Tendsto w (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ => 1 - u) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
    rw [sub_zero] at h1
    have hr := h1.rpow_const (p := (1 : ℝ) / 3) (Or.inl (by norm_num))
    rw [Real.one_rpow] at hr; exact hr
  have hw1_lim : Tendsto w (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝 (1 - 1)) :=
      (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
    rw [sub_self] at h1
    have hr := h1.rpow_const (p := (1 : ℝ) / 3) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] at hr; exact hr
  have hG0_lim : Tendsto G (𝓝[>] 0)
      (𝓝 (-(3 / 2 : ℝ) * Real.log 3 + Real.sqrt 3 * (Real.pi / 3))) := by
    have h1 : Tendsto (fun u => -(3 / 2 : ℝ) * Real.log (1 + w u + w u ^ 2)) (𝓝[>] 0)
        (𝓝 (-(3 / 2 : ℝ) * Real.log (1 + 1 + 1 ^ 2))) :=
      (((tendsto_const_nhds.add hw0_lim).add (hw0_lim.pow 2)).log (by norm_num)).const_mul _
    have h2 : Tendsto (fun u => Real.sqrt 3 * Real.arctan ((2 * w u + 1) / Real.sqrt 3)) (𝓝[>] 0)
        (𝓝 (Real.sqrt 3 * Real.arctan ((2 * 1 + 1) / Real.sqrt 3))) :=
      (Real.continuous_arctan.continuousAt.tendsto.comp
        (((hw0_lim.const_mul 2).add tendsto_const_nhds).div_const _)).const_mul _
    have h3eq : (2 * (1 : ℝ) + 1) / Real.sqrt 3 = Real.sqrt 3 := by
      have h3ne : Real.sqrt 3 ≠ 0 := by positivity
      rw [div_eq_iff h3ne, show (2 * (1 : ℝ) + 1) = 3 by norm_num]
      exact (Real.mul_self_sqrt (by norm_num)).symm
    rw [show (1 : ℝ) + 1 + 1 ^ 2 = 3 by norm_num] at h1
    rw [h3eq, Real.arctan_sqrt_three] at h2
    exact h1.add h2
  have hG1_lim : Tendsto G (𝓝[<] 1) (𝓝 (Real.sqrt 3 * (Real.pi / 6))) := by
    have h1 : Tendsto (fun u => -(3 / 2 : ℝ) * Real.log (1 + w u + w u ^ 2)) (𝓝[<] 1)
        (𝓝 (-(3 / 2 : ℝ) * Real.log (1 + 0 + 0 ^ 2))) :=
      (((tendsto_const_nhds.add hw1_lim).add (hw1_lim.pow 2)).log (by norm_num)).const_mul _
    have h2 : Tendsto (fun u => Real.sqrt 3 * Real.arctan ((2 * w u + 1) / Real.sqrt 3)) (𝓝[<] 1)
        (𝓝 (Real.sqrt 3 * Real.arctan ((2 * 0 + 1) / Real.sqrt 3))) :=
      (Real.continuous_arctan.continuousAt.tendsto.comp
        (((hw1_lim.const_mul 2).add tendsto_const_nhds).div_const _)).const_mul _
    rw [show (1 : ℝ) + 0 + 0 ^ 2 = 1 by norm_num, Real.log_one, mul_zero] at h1
    rw [show (2 * (0 : ℝ) + 1) / Real.sqrt 3 = (Real.sqrt 3)⁻¹ by rw [mul_zero, zero_add, one_div],
        Real.arctan_inv_sqrt_three] at h2
    have h := h1.add h2
    rw [zero_add] at h
    exact h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num) hG_deriv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hint_dom) hG0_lim hG1_lim
  rw [hFTC]
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  have hpi_eq : Real.sqrt 3 * (Real.pi / 6) - Real.sqrt 3 * (Real.pi / 3) =
      -(Real.pi / (2 * Real.sqrt 3)) := by
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  linarith

private lemma J3_add_log_tendsto_zero :
    Tendsto (fun a : ℝ => J3 a + Real.log a) (𝓝[>] 0) (𝓝 (Real.log 27 - Real.pi / Real.sqrt 3)) := by
  let J3A : ℝ → ℝ := fun a => ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(2 : ℝ) / 3)
  let J3B : ℝ → ℝ := fun a =>
    ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(2 : ℝ) / 3) *
      ((1 - u) ^ (-(1 : ℝ) / 3) - 1)
  have hsplit : ∀ᶠ a : ℝ in 𝓝[>] 0, J3 a + Real.log a = (J3A a + Real.log a) + J3B a := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha0 : 0 < a := Set.mem_Ioi.mp ha
    have hintA : IntegrableOn (fun u : ℝ => u ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(2 : ℝ) / 3))
        (Set.Ioo 0 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 : ℝ) / 3)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h2 : ContinuousOn (fun u : ℝ => (a + u) ^ (-(2 : ℝ) / 3)) (Set.uIcc 0 1) := by
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        exact ((continuousAt_const.add continuousAt_id).rpow_const
          (Or.inl (by dsimp; linarith [hu.1]))).continuousWithinAt
      exact h1.mul_continuousOn h2
    have hintJ3 := J3_integrable_of_pos ha0
    have hEq : J3 a = J3A a + J3B a := by
      have hintB : IntegrableOn (fun u : ℝ => u ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(2 : ℝ) / 3) *
          ((1 - u) ^ (-(1 : ℝ) / 3) - 1)) (Set.Ioo 0 1) volume := by
        have h := hintJ3.sub hintA
        refine h.congr_fun (fun u _ => by simp; ring) measurableSet_Ioo
      unfold J3A J3B J3
      rw [← MeasureTheory.integral_add hintA hintB]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ => by ring
    linarith
  have hA_lim : Tendsto (fun a : ℝ => J3A a + Real.log a) (𝓝[>] 0)
      (𝓝 ((3 / 2 : ℝ) * Real.log 3 - Real.pi / (2 * Real.sqrt 3))) := by
    have hlog_part : Tendsto (fun a : ℝ => -Real.log (1 - (1 + a) ^ (-(1 : ℝ) / 3)) + Real.log a)
        (𝓝[>] 0) (𝓝 (Real.log 3)) := by
      have hrew : ∀ᶠ a : ℝ in 𝓝[>] 0,
          -Real.log (1 - (1 + a) ^ (-(1 : ℝ) / 3)) + Real.log a =
            Real.log ((1 + a) * (1 + (1 + a) ^ (-(1 : ℝ) / 3) + ((1 + a) ^ (-(1 : ℝ) / 3)) ^ 2)) := by
        filter_upwards [self_mem_nhdsWithin] with a ha
        have ha0 : 0 < a := Set.mem_Ioi.mp ha
        set c := (1 + a) ^ (-(1 : ℝ) / 3)
        have hc0 : 0 < c := Real.rpow_pos_of_pos (by linarith) _
        have hc3 : c ^ 3 = 1 / (1 + a) := by
          dsimp only [c]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
              show (-(1 : ℝ) / 3) * (3 : ℕ) = -(1 : ℝ) by norm_num, Real.rpow_neg_one, one_div]
        have hc1 : c < 1 := by
          have := Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 1) (by linarith : 1 < 1 + a)
            (by norm_num : (-(1 : ℝ) / 3) < 0)
          rwa [Real.one_rpow] at this
        have h1mc : 0 < 1 - c := sub_pos.mpr hc1
        have hq : 0 < 1 + c + c ^ 2 := by nlinarith
        have hprod : a / (1 - c) = (1 + a) * (1 + c + c ^ 2) := by
          rw [div_eq_iff h1mc.ne']
          have h1mc3 : 1 - c ^ 3 = a / (1 + a) := by rw [hc3]; field_simp; ring
          have hfac : (1 - c) * (1 + c + c ^ 2) = 1 - c ^ 3 := by ring
          calc a = (1 + a) * (a / (1 + a)) := by field_simp
            _ = (1 + a) * (1 - c ^ 3) := by rw [h1mc3]
            _ = (1 + a) * ((1 - c) * (1 + c + c ^ 2)) := by rw [hfac]
            _ = (1 + a) * (1 + c + c ^ 2) * (1 - c) := by ring
        rw [show -Real.log (1 - c) + Real.log a = Real.log (a / (1 - c)) by
          rw [Real.log_div ha0.ne' h1mc.ne']; ring, hprod]
      refine (Tendsto.congr' (EventuallyEq.symm hrew)) ?_
      have hc_lim : Tendsto (fun a : ℝ => (1 + a) ^ (-(1 : ℝ) / 3)) (𝓝[>] 0) (𝓝 1) := by
        have h1 : Tendsto (fun a : ℝ => 1 + a) (𝓝[>] 0) (𝓝 (1 + 0)) :=
          (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
        rw [add_zero] at h1
        have hr := h1.rpow_const (p := -(1 : ℝ) / 3) (Or.inl (by norm_num))
        rwa [Real.one_rpow] at hr
      have h1a : Tendsto (fun a : ℝ => 1 + a) (𝓝[>] 0) (𝓝 1) := by
        have h : Tendsto (fun a : ℝ => 1 + a) (𝓝[>] 0) (𝓝 (1 + 0)) :=
          (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
        rwa [add_zero] at h
      have hin := h1a.mul ((tendsto_const_nhds (x := (1 : ℝ)) |>.add hc_lim).add (hc_lim.pow 2))
      rw [show (1 : ℝ) * (1 + 1 + 1 ^ 2) = 3 by norm_num] at hin
      exact hin.log (by norm_num)
    have hc_lim : Tendsto (fun a : ℝ => (1 + a) ^ (-(1 : ℝ) / 3)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun a : ℝ => 1 + a) (𝓝[>] 0) (𝓝 (1 + 0)) :=
        (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
      rw [add_zero] at h1
      have hr := h1.rpow_const (p := -(1 : ℝ) / 3) (Or.inl (by norm_num))
      rwa [Real.one_rpow] at hr
    have h2_lim : Tendsto (fun a : ℝ =>
        (1 / 2 : ℝ) * Real.log (1 + (1 + a) ^ (-(1 : ℝ) / 3) + ((1 + a) ^ (-(1 : ℝ) / 3)) ^ 2))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * Real.log 3)) := by
      have hin : Tendsto (fun a : ℝ => 1 + (1 + a) ^ (-(1 : ℝ) / 3) + ((1 + a) ^ (-(1 : ℝ) / 3)) ^ 2)
          (𝓝[>] 0) (𝓝 (1 + 1 + 1 ^ 2)) :=
        (tendsto_const_nhds.add hc_lim).add (hc_lim.pow 2)
      rw [show (1 : ℝ) + 1 + 1 ^ 2 = 3 by norm_num] at hin
      exact (hin.log (by norm_num)).const_mul (1 / 2 : ℝ)
    have h3_lim : Tendsto (fun a : ℝ =>
        Real.sqrt 3 * Real.arctan ((2 * (1 + a) ^ (-(1 : ℝ) / 3) + 1) / Real.sqrt 3))
        (𝓝[>] 0) (𝓝 (Real.sqrt 3 * (Real.pi / 3))) := by
      have h := (Real.continuous_arctan.continuousAt.tendsto.comp
        (((hc_lim.const_mul 2).add (tendsto_const_nhds (x := (1 : ℝ)))).div_const (Real.sqrt 3))).const_mul (Real.sqrt 3)
      have h3eq : (2 * (1 : ℝ) + 1) / Real.sqrt 3 = Real.sqrt 3 := by
        have h3ne : Real.sqrt 3 ≠ 0 := by positivity
        rw [div_eq_iff h3ne, show (2 * (1 : ℝ) + 1) = 3 by norm_num]
        exact (Real.mul_self_sqrt (by norm_num)).symm
      rwa [h3eq, Real.arctan_sqrt_three] at h
    have hcomb := ((hlog_part.add h2_lim).sub h3_lim).add
      (tendsto_const_nhds (x := Real.sqrt 3 * Real.arctan (1 / Real.sqrt 3)))
    have hrew2 : ∀ᶠ a : ℝ in 𝓝[>] 0,
        J3A a + Real.log a =
          ((-Real.log (1 - (1 + a) ^ (-(1 : ℝ) / 3)) + Real.log a) +
            (1 / 2 : ℝ) * Real.log (1 + (1 + a) ^ (-(1 : ℝ) / 3) + ((1 + a) ^ (-(1 : ℝ) / 3)) ^ 2) -
            Real.sqrt 3 * Real.arctan ((2 * (1 + a) ^ (-(1 : ℝ) / 3) + 1) / Real.sqrt 3)) +
          Real.sqrt 3 * Real.arctan (1 / Real.sqrt 3) := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      have h := J3A_exact (Set.mem_Ioi.mp ha)
      dsimp only [J3A]; linarith
    refine (hcomb.congr' (EventuallyEq.symm hrew2)).trans ?_
    have hval : Real.log 3 + 1 / 2 * Real.log 3 - Real.sqrt 3 * (Real.pi / 3) +
        Real.sqrt 3 * Real.arctan (1 / Real.sqrt 3) =
        (3 / 2 : ℝ) * Real.log 3 - Real.pi / (2 * Real.sqrt 3) := by
      rw [show (1 : ℝ) / Real.sqrt 3 = (Real.sqrt 3)⁻¹ by rw [one_div], Real.arctan_inv_sqrt_three]
      have h3ne : Real.sqrt 3 ≠ 0 := by positivity
      have hpi_eq : Real.sqrt 3 * (Real.pi / 6) - Real.sqrt 3 * (Real.pi / 3) =
          -(Real.pi / (2 * Real.sqrt 3)) := by
        field_simp
        rw [Real.sq_sqrt (by norm_num)]
        ring
      linarith
    rw [hval]
  have hB_lim : Tendsto J3B (𝓝[>] 0) (𝓝 ((3 / 2 : ℝ) * Real.log 3 - Real.pi / (2 * Real.sqrt 3))) := by
    rw [← J3B_exact]
    have hint_bd : IntegrableOn (fun u : ℝ => (1 - u) ^ (-(1 : ℝ) / 3)) (Set.Ioo 0 1) volume := by
      have h := beta_integrable (p := 1) (q := 2 / 3) (by norm_num) (by norm_num)
      norm_num at h
      simpa [show (-(1 : ℝ) / 3) = -(1 / 3 : ℝ) by ring] using h
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun u : ℝ => (1 - u) ^ (-(1 : ℝ) / 3)) ?_ ?_ hint_bd ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      intro u hu
      have ha0 : 0 < a := Set.mem_Ioi.mp ha
      exact (((continuousAt_id.rpow_const (Or.inl (by dsimp; linarith [hu.1]))).mul
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by dsimp; linarith [hu.1])))).mul
        (((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by dsimp; linarith [hu.2]))).sub
          continuousAt_const)).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with a ha
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have ha0 : 0 < a := Set.mem_Ioi.mp ha
      have hu0 : 0 < u := hu.1
      have h1u : 0 < 1 - u := sub_pos.mpr hu.2
      have h1u_ge : 1 ≤ (1 - u) ^ (-(1 : ℝ) / 3) := by
        have := Real.rpow_le_rpow_of_nonpos h1u (by linarith : 1 - u ≤ 1) (by norm_num : (-(1 : ℝ) / 3) ≤ 0)
        rwa [Real.one_rpow] at this
      have hpow1 : (a + u) ^ (-(2 : ℝ) / 3) ≤ u ^ (-(2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_nonpos hu0 (by linarith) (by norm_num)
      have hup : u ^ (-(1 : ℝ) / 3) * u ^ (-(2 : ℝ) / 3) = u⁻¹ := by
        rw [← Real.rpow_add hu0, show -(1 : ℝ) / 3 + -(2 : ℝ) / 3 = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
      have hfrac : ((1 - u) ^ (-(1 : ℝ) / 3) - 1) / u ≤ (1 - u) ^ (-(1 : ℝ) / 3) := by
        set w := (1 - u) ^ ((1 : ℝ) / 3)
        have hw0 : 0 < w := Real.rpow_pos_of_pos h1u _
        have hwc : w ^ 3 = 1 - u := by
          dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1u.le]; norm_num
        have hinv : (1 - u) ^ (-(1 : ℝ) / 3) = w⁻¹ := by
          dsimp only [w]; rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg h1u.le]
        rw [hinv, div_le_iff₀ hu0]
        have hu_eq : u = (1 - w) * (1 + w + w ^ 2) := by linarith [hwc]
        have h1mw : 0 < 1 - w := by
          have := Real.rpow_lt_rpow h1u.le (by linarith : 1 - u < 1) (by norm_num : (0 : ℝ) < 1 / 3)
          rw [Real.one_rpow] at this; linarith
        have hge : 1 ≤ 1 + w + w ^ 2 := by nlinarith
        calc w⁻¹ - 1 = w⁻¹ * (1 - w) := by field_simp
          _ ≤ w⁻¹ * ((1 - w) * (1 + w + w ^ 2)) := by
              have : 1 - w ≤ (1 - w) * (1 + w + w ^ 2) := le_mul_of_one_le_right h1mw.le hge
              exact mul_le_mul_of_nonneg_left this (by positivity)
          _ = w⁻¹ * u := by rw [← hu_eq]
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h1u_ge))]
      calc u ^ (-(1 : ℝ) / 3) * (a + u) ^ (-(2 : ℝ) / 3) * ((1 - u) ^ (-(1 : ℝ) / 3) - 1)
          ≤ u ^ (-(1 : ℝ) / 3) * u ^ (-(2 : ℝ) / 3) * ((1 - u) ^ (-(1 : ℝ) / 3) - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 (by positivity))
              (sub_nonneg.mpr h1u_ge)
        _ = ((1 - u) ^ (-(1 : ℝ) / 3) - 1) / u := by
            rw [hup]; ring
        _ ≤ (1 - u) ^ (-(1 : ℝ) / 3) := hfrac
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := hu.1
      have h1 : Tendsto (fun a : ℝ => (a + u) ^ (-(2 : ℝ) / 3)) (𝓝[>] 0) (𝓝 ((0 + u) ^ (-(2 : ℝ) / 3))) :=
        ((tendsto_id.add tendsto_const_nhds).rpow_const (Or.inl (by linarith))).mono_left nhdsWithin_le_nhds
      rw [zero_add] at h1
      have hup : u ^ (-(1 : ℝ) / 3) * u ^ (-(2 : ℝ) / 3) = u⁻¹ := by
        rw [← Real.rpow_add hu0, show -(1 : ℝ) / 3 + -(2 : ℝ) / 3 = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
      have hlim := (h1.const_mul (u ^ (-(1 : ℝ) / 3))).mul_const ((1 - u) ^ (-(1 : ℝ) / 3) - 1)
      rwa [hup, ← div_eq_inv_mul] at hlim
  have htot := (hA_lim.add hB_lim).congr' (EventuallyEq.symm hsplit)
  have hval : ((3 / 2 : ℝ) * Real.log 3 - Real.pi / (2 * Real.sqrt 3)) +
      ((3 / 2 : ℝ) * Real.log 3 - Real.pi / (2 * Real.sqrt 3)) =
      Real.log 27 - Real.pi / Real.sqrt 3 := by
    have h27 : Real.log 27 = 3 * Real.log 3 := by
      rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [h27]; ring
  rwa [hval] at htot

/-! ### Part 4: Glue lemmas, Borwein cubic evaluation, Clausen evaluation, and final theorem -/

private lemma tendsto_mul_log_zero_nhdsGT :
    Tendsto (fun b : ℝ => b * Real.log b) (𝓝[>] 0) (𝓝 0) := by
  have h := Real.continuous_mul_log.continuousAt (x := 0)
  have h0 : (0 : ℝ) * Real.log 0 = 0 := by simp
  simpa [h0] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

private lemma tendsto_rpow_third_mul_log_zero :
    Tendsto (fun b : ℝ => b ^ ((1 : ℝ) / 3) * Real.log b) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => b ^ ((1 : ℝ) / 3)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h := h0.rpow_const (p := (1 : ℝ) / 3) (Or.inr (by norm_num))
      rwa [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] at h
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact Real.rpow_pos_of_pos (Set.mem_Ioi.mp hb) _
  have h2 := (tendsto_mul_log_zero_nhdsGT.comp h1).const_mul (3 : ℝ)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb0 : 0 < b := Set.mem_Ioi.mp hb
  dsimp only [Function.comp_apply]
  rw [Real.log_rpow hb0]
  ring

private lemma tendsto_neg_log_atTop_nhdsGT :
    Tendsto (fun b : ℝ => -Real.log b) (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private lemma tendsto_inv_neg_log_zero :
    Tendsto (fun b : ℝ => (-Real.log b)⁻¹) (𝓝[>] 0) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_neg_log_atTop_nhdsGT

private lemma div_neg_log_of_add_log {w : ℝ → ℝ} {L : ℝ}
    (hw : Tendsto (fun b => w b + Real.log b) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun b => w b * (-Real.log b)⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have hlog : Tendsto (fun b => (-Real.log b)⁻¹) (𝓝[>] 0) (𝓝 0) := tendsto_inv_neg_log_zero
  have h1 : Tendsto (fun b => (w b + Real.log b) * (-Real.log b)⁻¹ + 1) (𝓝[>] 0)
      (𝓝 (L * 0 + 1)) := (hw.mul hlog).add tendsto_const_nhds
  rw [mul_zero, zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_neg_log_atTop_nhdsGT.eventually (eventually_gt_atTop (0 : ℝ))] with b hb
  have hne : Real.log b ≠ 0 := by linarith
  field_simp; ring

private lemma div_neg_log_of_sub_log {w : ℝ → ℝ} {L : ℝ}
    (hw : Tendsto (fun b => w b - Real.log b) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun b => w b * (-Real.log b)⁻¹) (𝓝[>] 0) (𝓝 (-1)) := by
  have hlog : Tendsto (fun b => (-Real.log b)⁻¹) (𝓝[>] 0) (𝓝 0) := tendsto_inv_neg_log_zero
  have h1 : Tendsto (fun b => (w b - Real.log b) * (-Real.log b)⁻¹ - 1) (𝓝[>] 0)
      (𝓝 (L * 0 - 1)) := (hw.mul hlog).sub tendsto_const_nhds
  rw [mul_zero, zero_sub] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_neg_log_atTop_nhdsGT.eventually (eventually_gt_atTop (0 : ℝ))] with b hb
  have hne : Real.log b ≠ 0 := by linarith
  field_simp; ring

private lemma extract_2_coeffs_bounded {u v w : ℝ → ℝ} {C0 C1 L : ℝ}
    (heq : ∀ᶠ b in 𝓝[>] (0 : ℝ), w b = C0 * u b + C1 * v b)
    (hu : Tendsto u (𝓝[>] 0) (𝓝 1))
    (hv : Tendsto (fun b => v b + Real.log b) (𝓝[>] 0) (𝓝 (Real.log 27)))
    (hw : Tendsto w (𝓝[>] 0) (𝓝 L)) :
    C0 = L ∧ C1 = 0 := by
  have hlog : Tendsto (fun b => (-Real.log b)⁻¹) (𝓝[>] 0) (𝓝 0) := tendsto_inv_neg_log_zero
  have hv_div := div_neg_log_of_add_log hv
  have hC1 : C1 = 0 := by
    have hL : Tendsto (fun b => w b * (-Real.log b)⁻¹) (𝓝[>] 0) (𝓝 (L * 0)) := hw.mul hlog
    have hR : Tendsto (fun b => (C0 * u b + C1 * v b) * (-Real.log b)⁻¹) (𝓝[>] 0)
        (𝓝 (C0 * 1 * 0 + C1 * 1)) := by
      have h1 := ((hu.const_mul C0).mul hlog).add (hv_div.const_mul C1)
      refine h1.congr' ?_
      filter_upwards with b; ring
    have hR' : Tendsto (fun b => w b * (-Real.log b)⁻¹) (𝓝[>] 0) (𝓝 (C0 * 1 * 0 + C1 * 1)) :=
      hR.congr' (by filter_upwards [heq] with b hb; rw [hb])
    have heqLim := tendsto_nhds_unique hL hR'
    linarith
  subst hC1
  have hR : Tendsto (fun b => C0 * u b + 0 * v b) (𝓝[>] 0) (𝓝 (C0 * 1)) := by
    simpa [zero_mul, add_zero] using hu.const_mul C0
  have hR' : Tendsto w (𝓝[>] 0) (𝓝 (C0 * 1)) :=
    hR.congr' (by filter_upwards [heq] with b hb; rw [hb])
  have heqLim := tendsto_nhds_unique hw hR'
  exact ⟨by linarith, rfl⟩

private lemma extract_2_coeffs_log {u v w : ℝ → ℝ} {C0 C1 L : ℝ}
    (heq : ∀ᶠ b in 𝓝[>] (0 : ℝ), w b = C0 * u b + C1 * v b)
    (hu : Tendsto u (𝓝[>] 0) (𝓝 1))
    (hv : Tendsto (fun b => v b + Real.log b) (𝓝[>] 0) (𝓝 (Real.log 27)))
    (hw : Tendsto (fun b => w b + Real.log b) (𝓝[>] 0) (𝓝 L)) :
    C0 = L - Real.log 27 ∧ C1 = 1 := by
  have hlog : Tendsto (fun b => (-Real.log b)⁻¹) (𝓝[>] 0) (𝓝 0) := tendsto_inv_neg_log_zero
  have hv_div := div_neg_log_of_add_log hv
  have hw_div := div_neg_log_of_add_log hw
  have hC1 : C1 = 1 := by
    have hR : Tendsto (fun b => (C0 * u b + C1 * v b) * (-Real.log b)⁻¹) (𝓝[>] 0)
        (𝓝 (C0 * 1 * 0 + C1 * 1)) := by
      have h1 := ((hu.const_mul C0).mul hlog).add (hv_div.const_mul C1)
      refine h1.congr' ?_
      filter_upwards with b; ring
    have hR' : Tendsto (fun b => w b * (-Real.log b)⁻¹) (𝓝[>] 0) (𝓝 (C0 * 1 * 0 + C1 * 1)) :=
      hR.congr' (by filter_upwards [heq] with b hb; rw [hb])
    have heqLim := tendsto_nhds_unique hw_div hR'
    linarith
  subst hC1
  have hR : Tendsto (fun b => C0 * u b + (1 * v b + Real.log b)) (𝓝[>] 0)
      (𝓝 (C0 * 1 + Real.log 27)) := (hu.const_mul C0).add (by simpa [one_mul] using hv)
  have hR' : Tendsto (fun b => w b + Real.log b) (𝓝[>] 0) (𝓝 (C0 * 1 + Real.log 27)) :=
    hR.congr' (by filter_upwards [heq] with b hb; linarith)
  have heqLim := tendsto_nhds_unique hw hR'
  exact ⟨by linarith, rfl⟩

private lemma extract_3_coeffs_bounded {u v w : ℝ → ℝ} {C0 C1 C2 L : ℝ}
    (heq : ∀ᶠ b in 𝓝[>] (0 : ℝ), w b = C0 * u b ^ 2 + C1 * (u b * v b) + C2 * v b ^ 2)
    (hu : Tendsto u (𝓝[>] 0) (𝓝 1))
    (hv : Tendsto (fun b => v b + Real.log b) (𝓝[>] 0) (𝓝 (Real.log 27)))
    (hw : Tendsto w (𝓝[>] 0) (𝓝 L)) :
    C0 = L ∧ C1 = 0 ∧ C2 = 0 := by
  have hlog : Tendsto (fun b => (-Real.log b)⁻¹) (𝓝[>] 0) (𝓝 0) := tendsto_inv_neg_log_zero
  have hv_div := div_neg_log_of_add_log hv
  have hC2 : C2 = 0 := by
    have hL : Tendsto (fun b => w b * (-Real.log b)⁻¹ ^ 2) (𝓝[>] 0) (𝓝 (L * 0 ^ 2)) :=
      hw.mul (hlog.pow 2)
    have hR : Tendsto (fun b => (C0 * u b ^ 2 + C1 * (u b * v b) + C2 * v b ^ 2) *
        (-Real.log b)⁻¹ ^ 2) (𝓝[>] 0) (𝓝 (C0 * 1 ^ 2 * 0 ^ 2 + C1 * (1 * 1 * 0) + C2 * 1 ^ 2)) := by
      have t0 := ((hu.pow 2).const_mul C0).mul (hlog.pow 2)
      have t1 := ((hu.mul hv_div).mul hlog).const_mul C1
      have t2 := (hv_div.pow 2).const_mul C2
      refine ((t0.add t1).add t2).congr' ?_
      filter_upwards with b; ring
    have hR' : Tendsto (fun b => w b * (-Real.log b)⁻¹ ^ 2) (𝓝[>] 0)
        (𝓝 (C0 * 1 ^ 2 * 0 ^ 2 + C1 * (1 * 1 * 0) + C2 * 1 ^ 2)) :=
      hR.congr' (by filter_upwards [heq] with b hb; rw [hb])
    have heqLim := tendsto_nhds_unique hL hR'
    linarith
  subst hC2
  have hC1 : C1 = 0 := by
    have hL : Tendsto (fun b => w b * (-Real.log b)⁻¹) (𝓝[>] 0) (𝓝 (L * 0)) := hw.mul hlog
    have hR : Tendsto (fun b => (C0 * u b ^ 2 + C1 * (u b * v b) + 0 * v b ^ 2) *
        (-Real.log b)⁻¹) (𝓝[>] 0) (𝓝 (C0 * 1 ^ 2 * 0 + C1 * (1 * 1))) := by
      have t0 := ((hu.pow 2).const_mul C0).mul hlog
      have t1 := (hu.mul hv_div).const_mul C1
      refine (t0.add t1).congr' ?_
      filter_upwards with b; ring
    have hR' : Tendsto (fun b => w b * (-Real.log b)⁻¹) (𝓝[>] 0)
        (𝓝 (C0 * 1 ^ 2 * 0 + C1 * (1 * 1))) :=
      hR.congr' (by filter_upwards [heq] with b hb; rw [hb])
    have heqLim := tendsto_nhds_unique hL hR'
    linarith
  subst hC1
  have hR : Tendsto (fun b => C0 * u b ^ 2 + 0 * (u b * v b) + 0 * v b ^ 2)
      (𝓝[>] 0) (𝓝 (C0 * 1 ^ 2)) := by
    simpa [zero_mul, add_zero] using (hu.pow 2).const_mul C0
  have hR' : Tendsto w (𝓝[>] 0) (𝓝 (C0 * 1 ^ 2)) :=
    hR.congr' (by filter_upwards [heq] with b hb; rw [hb])
  have heqLim := tendsto_nhds_unique hw hR'
  exact ⟨by linarith, rfl, rfl⟩

private lemma extract_3_coeffs_neg_log {u v w : ℝ → ℝ} {C0 C1 C2 L : ℝ}
    (heq : ∀ᶠ b in 𝓝[>] (0 : ℝ), w b = C0 * u b ^ 2 + C1 * (u b * v b) + C2 * v b ^ 2)
    (hu : Tendsto u (𝓝[>] 0) (𝓝 1))
    (hu_mul_log : Tendsto (fun b => (u b - 1) * Real.log b) (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun b => v b + Real.log b) (𝓝[>] 0) (𝓝 (Real.log 27)))
    (hw : Tendsto (fun b => w b - Real.log b) (𝓝[>] 0) (𝓝 L)) :
    C0 = L + Real.log 27 ∧ C1 = -1 ∧ C2 = 0 := by
  have hlog : Tendsto (fun b => (-Real.log b)⁻¹) (𝓝[>] 0) (𝓝 0) := tendsto_inv_neg_log_zero
  have hv_div := div_neg_log_of_add_log hv
  have hw_div := div_neg_log_of_sub_log hw
  have hC2 : C2 = 0 := by
    have hL : Tendsto (fun b => w b * (-Real.log b)⁻¹ ^ 2) (𝓝[>] 0) (𝓝 (-1 * 0)) := by
      have h := hw_div.mul hlog
      refine h.congr' ?_
      filter_upwards with b; ring
    have hR : Tendsto (fun b => (C0 * u b ^ 2 + C1 * (u b * v b) + C2 * v b ^ 2) *
        (-Real.log b)⁻¹ ^ 2) (𝓝[>] 0) (𝓝 (C0 * 1 ^ 2 * 0 ^ 2 + C1 * (1 * 1 * 0) + C2 * 1 ^ 2)) := by
      have t0 := ((hu.pow 2).const_mul C0).mul (hlog.pow 2)
      have t1 := ((hu.mul hv_div).mul hlog).const_mul C1
      have t2 := (hv_div.pow 2).const_mul C2
      refine ((t0.add t1).add t2).congr' ?_
      filter_upwards with b; ring
    have hR' : Tendsto (fun b => w b * (-Real.log b)⁻¹ ^ 2) (𝓝[>] 0)
        (𝓝 (C0 * 1 ^ 2 * 0 ^ 2 + C1 * (1 * 1 * 0) + C2 * 1 ^ 2)) :=
      hR.congr' (by filter_upwards [heq] with b hb; rw [hb])
    have heqLim := tendsto_nhds_unique hL hR'
    linarith
  subst hC2
  have hC1 : C1 = -1 := by
    have hR : Tendsto (fun b => (C0 * u b ^ 2 + C1 * (u b * v b) + 0 * v b ^ 2) *
        (-Real.log b)⁻¹) (𝓝[>] 0) (𝓝 (C0 * 1 ^ 2 * 0 + C1 * (1 * 1))) := by
      have t0 := ((hu.pow 2).const_mul C0).mul hlog
      have t1 := (hu.mul hv_div).const_mul C1
      refine (t0.add t1).congr' ?_
      filter_upwards with b; ring
    have hR' : Tendsto (fun b => w b * (-Real.log b)⁻¹) (𝓝[>] 0)
        (𝓝 (C0 * 1 ^ 2 * 0 + C1 * (1 * 1))) :=
      hR.congr' (by filter_upwards [heq] with b hb; rw [hb])
    have heqLim := tendsto_nhds_unique hw_div hR'
    linarith
  subst hC1
  have hdiff : Tendsto (fun b => (u b - 1) * v b) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun b => (u b - 1) * (v b + Real.log b) - (u b - 1) * Real.log b)
        (𝓝[>] 0) (𝓝 ((1 - 1) * Real.log 27 - 0)) :=
      ((hu.sub tendsto_const_nhds).mul hv).sub hu_mul_log
    rw [sub_self, zero_mul, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards with b; ring
  have hR : Tendsto (fun b => C0 * u b ^ 2 - (v b + Real.log b) - (u b - 1) * v b)
      (𝓝[>] 0) (𝓝 (C0 * 1 ^ 2 - Real.log 27 - 0)) :=
    (((hu.pow 2).const_mul C0).sub hv).sub hdiff
  have hR' : Tendsto (fun b => w b - Real.log b) (𝓝[>] 0) (𝓝 (C0 * 1 ^ 2 - Real.log 27 - 0)) :=
    hR.congr' (by filter_upwards [heq] with b hb; linarith)
  have heqLim := tendsto_nhds_unique hw hR'
  exact ⟨by linarith, rfl, rfl⟩

/-! ### Connecting f0, f1, Y0, Y1 to their derivatives, ODEs, Wronskian, and asymptotics -/

private noncomputable def f0' (b : ℝ) : ℝ := -pserD1 dSeq (-b)
private noncomputable def f0'' (b : ℝ) : ℝ := pserD2 dSeq (-b)

private noncomputable def f1' (b : ℝ) : ℝ :=
  -f0' b * Real.log b - f0 b / b + pserD1 (fun k => dSeq k * gSeq k) (-b) + Real.log 27 * f0' b

private noncomputable def f1'' (b : ℝ) : ℝ :=
  -f0'' b * Real.log b - 2 * f0' b / b + f0 b / b ^ 2 -
    pserD2 (fun k => dSeq k * gSeq k) (-b) + Real.log 27 * f0'' b

private lemma f0_hasDerivAt_1 {b : ℝ} (hb : |b| < 1) : HasDerivAt f0 (f0' b) b := by
  have h := (pser_hasDerivAt_1 polyBound_dSeq (by simpa using hb)).comp b (hasDerivAt_id b).neg
  refine h.congr_deriv ?_; simp only [Pi.neg_apply, id_eq, f0']; ring

private lemma f0_hasDerivAt_2 {b : ℝ} (hb : |b| < 1) : HasDerivAt f0' (f0'' b) b := by
  have h := ((pser_hasDerivAt_2 polyBound_dSeq (by simpa using hb)).comp b (hasDerivAt_id b).neg).neg
  refine h.congr_deriv ?_; simp only [Pi.neg_apply, id_eq, f0'']; ring

private lemma f0_ode {b : ℝ} (hb : |b| < 1) :
    b * (1 + b) * f0'' b + (1 + 2 * b) * f0' b + 2 / 9 * f0 b = 0 := by
  have h := F0_ode (z := -b) (by simpa using hb)
  dsimp only [f0, f0', f0'']
  linarith

private lemma f1_hasDerivAt_1 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : HasDerivAt f1 (f1' b) b := by
  have hb_abs : |b| < 1 := by rw [abs_of_pos hb0]; exact hb1
  have hf0d := f0_hasDerivAt_1 hb_abs
  have hlogd : HasDerivAt Real.log b⁻¹ b := Real.hasDerivAt_log hb0.ne'
  have hF1td : HasDerivAt (fun t => F1t (-t)) (-pserD1 (fun k => dSeq k * gSeq k) (-b)) b := by
    have h := (pser_hasDerivAt_1 polyBound_dgSeq (by simpa using hb_abs)).comp b (hasDerivAt_id b).neg
    refine h.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
  have h1 := (hf0d.neg.mul hlogd).sub hF1td
  have h2 := h1.add (hf0d.const_mul (Real.log 27))
  refine h2.congr_deriv ?_
  simp only [Pi.neg_apply, f1']
  rw [div_eq_mul_inv]; ring

private lemma f1_hasDerivAt_2 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : HasDerivAt f1' (f1'' b) b := by
  have hb_abs : |b| < 1 := by rw [abs_of_pos hb0]; exact hb1
  have hf0d := f0_hasDerivAt_1 hb_abs
  have hf0dd := f0_hasDerivAt_2 hb_abs
  have hlogd : HasDerivAt Real.log b⁻¹ b := Real.hasDerivAt_log hb0.ne'
  have hdivd : HasDerivAt (fun t => f0 t / t) ((f0' b * b - f0 b * 1) / b ^ 2) b :=
    hf0d.div (hasDerivAt_id b) hb0.ne'
  have hF1tdd : HasDerivAt (fun t => pserD1 (fun k => dSeq k * gSeq k) (-t))
      (-pserD2 (fun k => dSeq k * gSeq k) (-b)) b := by
    have h := (pser_hasDerivAt_2 polyBound_dgSeq (by simpa using hb_abs)).comp b (hasDerivAt_id b).neg
    refine h.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
  have h := (((hf0dd.neg.mul hlogd).sub hdivd).add hF1tdd).add (hf0dd.const_mul (Real.log 27))
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply, f1'']
  have hbne : b ≠ 0 := hb0.ne'
  field_simp; ring

private lemma f1_ode {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    b * (1 + b) * f1'' b + (1 + 2 * b) * f1' b + 2 / 9 * f1 b = 0 := by
  have hb_abs : |-b| < 1 := by rw [abs_neg, abs_of_pos hb0]; exact hb1
  have h0 := F0_ode hb_abs
  have h1 := F1t_ode hb_abs
  dsimp only [f1, f1', f1'', f0, f0', f0'']
  have hbne : b ≠ 0 := hb0.ne'
  have hcomb :
      b * (1 + b) * (-pserD2 dSeq (-b) * Real.log b - 2 * -pserD1 dSeq (-b) / b +
          F0 (-b) / b ^ 2 - pserD2 (fun k => dSeq k * gSeq k) (-b) +
          Real.log 27 * pserD2 dSeq (-b)) +
        (1 + 2 * b) * (- -pserD1 dSeq (-b) * Real.log b - F0 (-b) / b +
          pserD1 (fun k => dSeq k * gSeq k) (-b) + Real.log 27 * -pserD1 dSeq (-b)) +
        2 / 9 * (-F0 (-b) * Real.log b - F1t (-b) + Real.log 27 * F0 (-b)) =
      (Real.log b - Real.log 27) *
        ((-b) * (1 - (-b)) * pserD2 dSeq (-b) + (1 - 2 * (-b)) * pserD1 dSeq (-b) - 2 / 9 * F0 (-b)) +
      ((-b) * (1 - (-b)) * pserD2 (fun k => dSeq k * gSeq k) (-b) +
        (1 - 2 * (-b)) * pserD1 (fun k => dSeq k * gSeq k) (-b) - 2 / 9 * F1t (-b) +
        2 * (1 - (-b)) * pserD1 dSeq (-b) - F0 (-b)) := by
    field_simp; ring
  rw [hcomb, h0, h1]; ring

private lemma f0_eval_zero : f0 0 = 1 := by
  unfold f0 F0; rw [neg_zero, pser_eval_zero]; rfl

private lemma F1t_eval_zero : F1t 0 = 0 := by
  unfold F1t; rw [pser_eval_zero]; simp [gSeq_zero]

private lemma f0_tendsto_zero : Tendsto f0 (𝓝[>] 0) (𝓝 1) := by
  have hc := (f0_hasDerivAt_1 (b := 0) (by norm_num)).continuousAt.tendsto
  rw [f0_eval_zero] at hc
  exact hc.mono_left nhdsWithin_le_nhds

private lemma f0_sub_one_mul_log_tendsto_zero :
    Tendsto (fun b => (f0 b - 1) * Real.log b) (𝓝[>] 0) (𝓝 0) := by
  have hslope : Tendsto (fun b : ℝ => (f0 b - f0 0) / (b - 0)) (𝓝[>] 0) (𝓝 (f0' 0)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp (f0_hasDerivAt_1 (b := 0) (by norm_num))).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hx))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    simp [smul_eq_mul, div_eq_inv_mul]
  have hmul := hslope.mul tendsto_mul_log_zero_nhdsGT
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hbne : b ≠ 0 := (Set.mem_Ioi.mp hb).ne'
  rw [f0_eval_zero, sub_zero]
  field_simp

private lemma f1_add_log_tendsto_zero :
    Tendsto (fun b => f1 b + Real.log b) (𝓝[>] 0) (𝓝 (Real.log 27)) := by
  have hF1t : Tendsto (fun b => F1t (-b)) (𝓝[>] 0) (𝓝 0) := by
    have hd : HasDerivAt (fun b : ℝ => F1t (-b)) (-pserD1 (fun k => dSeq k * gSeq k) 0) 0 := by
      have h := (pser_hasDerivAt_1 polyBound_dgSeq (x := -(0 : ℝ)) (by norm_num)).comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
      refine h.congr_deriv ?_; simp
    have hc := hd.continuousAt.tendsto
    rw [neg_zero, F1t_eval_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have h := (f0_sub_one_mul_log_tendsto_zero.neg.sub hF1t).add (f0_tendsto_zero.const_mul (Real.log 27))
  rw [neg_zero, sub_zero, zero_add, mul_one] at h
  refine h.congr' ?_
  filter_upwards with b
  unfold f1; ring

private lemma f0_f1_wronskian :
    ∀ b ∈ Set.Ioo (0 : ℝ) 1, b * (1 + b) * (f0 b * f1' b - f0' b * f1 b) = -1 := by
  have hW0 : ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => t * (1 + t) * (f0 t * f1' t - f0' t * f1 t)) 0 b :=
    wronskian_hasDerivAt_zero
      (fun b hb => f0_hasDerivAt_1 (by rw [abs_of_pos hb.1]; exact hb.2))
      (fun b hb => f0_hasDerivAt_2 (by rw [abs_of_pos hb.1]; exact hb.2))
      (fun b hb => f1_hasDerivAt_1 hb.1 hb.2)
      (fun b hb => f1_hasDerivAt_2 hb.1 hb.2)
      (fun b hb => f0_ode (by rw [abs_of_pos hb.1]; exact hb.2))
      (fun b hb => f1_ode hb.1 hb.2)
  have hconst := eq_const_of_hasDerivAt_zero_Ioo hW0
  have hf0'_lim : Tendsto f0' (𝓝[>] 0) (𝓝 (f0' 0)) :=
    (f0_hasDerivAt_2 (b := 0) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hF1t'_lim : Tendsto (fun b => pserD1 (fun k => dSeq k * gSeq k) (-b)) (𝓝[>] 0)
      (𝓝 (pserD1 (fun k => dSeq k * gSeq k) 0)) := by
    have hd : HasDerivAt (fun b : ℝ => pserD1 (fun k => dSeq k * gSeq k) (-b))
        (-pserD2 (fun k => dSeq k * gSeq k) 0) 0 := by
      have h := (pser_hasDerivAt_2 polyBound_dgSeq (x := -(0 : ℝ)) (by norm_num)).comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
      refine h.congr_deriv ?_; simp
    have hc := hd.continuousAt.tendsto
    rw [neg_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hbf1_lim : Tendsto (fun b => b * f1 b) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun b => b * (f1 b + Real.log b) - b * Real.log b) (𝓝[>] 0)
        (𝓝 (0 * Real.log 27 - 0)) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul f1_add_log_tendsto_zero).sub
        tendsto_mul_log_zero_nhdsGT
    rw [zero_mul, sub_zero] at h1
    refine h1.congr' ?_; filter_upwards with b; ring
  have hbf1'_lim : Tendsto (fun b => b * f1' b) (𝓝[>] 0) (𝓝 (-1)) := by
    have h1 : Tendsto (fun b => -f0' b * (b * Real.log b) - f0 b +
        b * pserD1 (fun k => dSeq k * gSeq k) (-b) + Real.log 27 * (b * f0' b)) (𝓝[>] 0)
        (𝓝 (-f0' 0 * 0 - 1 + 0 * pserD1 (fun k => dSeq k * gSeq k) 0 + Real.log 27 * (0 * f0' 0))) := by
      have hid : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      exact (((hf0'_lim.neg.mul tendsto_mul_log_zero_nhdsGT).sub f0_tendsto_zero).add
        (hid.mul hF1t'_lim)).add ((hid.mul hf0'_lim).const_mul (Real.log 27))
    rw [mul_zero, zero_sub, zero_mul, add_zero, zero_mul, mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hbne : b ≠ 0 := (Set.mem_Ioi.mp hb).ne'
    dsimp only [f1']; field_simp
  have hW_lim : Tendsto (fun b => b * (1 + b) * (f0 b * f1' b - f0' b * f1 b)) (𝓝[>] 0) (𝓝 (-1)) := by
    have h1 : Tendsto (fun b => (1 + b) * (f0 b * (b * f1' b) - f0' b * (b * f1 b))) (𝓝[>] 0)
        (𝓝 ((1 + 0) * (1 * (-1) - f0' 0 * 0))) := by
      have h1b : Tendsto (fun b : ℝ => 1 + b) (𝓝[>] 0) (𝓝 (1 + 0)) :=
        (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
      exact h1b.mul ((f0_tendsto_zero.mul hbf1'_lim).sub (hf0'_lim.mul hbf1_lim))
    rw [add_zero, mul_neg_one, mul_zero, sub_zero, one_mul] at h1
    refine h1.congr' ?_; filter_upwards with b; ring
  intro b hb
  have hconst_ev : Tendsto (fun t => t * (1 + t) * (f0 t * f1' t - f0' t * f1 t)) (𝓝[>] 0)
      (𝓝 (b * (1 + b) * (f0 b * f1' b - f0' b * f1 b))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact (hconst t ht b hb).symm
  exact tendsto_nhds_unique hconst_ev hW_lim

/-! ### Borwein-Borwein cubic identities and evaluations at b = 1/8 -/

private lemma cubicR_tendsto_zero : Tendsto cubicR (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h0 : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h := h0.rpow_const (p := (1 : ℝ) / 3) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] at h
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact Real.rpow_pos_of_pos (Set.mem_Ioi.mp hb) _

private lemma cubicY_tendsto_zero : Tendsto cubicY (𝓝[>] 0) (𝓝 1) := by
  have hr : Tendsto cubicR (𝓝[>] 0) (𝓝 0) := cubicR_tendsto_zero.mono_right nhdsWithin_le_nhds
  have h : Tendsto (fun b => (1 + cubicR b) / (1 - 2 * cubicR b)) (𝓝[>] 0) (𝓝 ((1 + 0) / (1 - 2 * 0))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add hr).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hr.const_mul 2)) (by norm_num)
  norm_num at h
  exact h

private lemma cubicA_tendsto_zero : Tendsto cubicA (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun b => cubicY b ^ 3 - 1) (𝓝[>] 0) (𝓝 (1 ^ 3 - 1)) :=
      (cubicY_tendsto_zero.pow 3).sub (tendsto_const_nhds (x := (1 : ℝ)))
    norm_num at h
    exact h
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with b hb
    exact cubicA_pos hb.1 hb.2

private lemma cubicR_tendsto_eighth : Tendsto cubicR (𝓝[<] (1 / 8)) (𝓝 (1 / 2)) := by
  have h0 : Tendsto (fun b : ℝ => b) (𝓝[<] (1 / 8)) (𝓝 (1 / 8)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := h0.rpow_const (p := (1 : ℝ) / 3) (Or.inl (by norm_num))
  have h8 : ((1 / 8 : ℝ)) ^ ((1 : ℝ) / 3) = 1 / 2 := by
    have hc : ((1 / 2 : ℝ) ^ (3 : ℕ)) = 1 / 8 := by norm_num
    rw [← hc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rwa [h8] at h

private lemma cubicA_tendsto_atTop : Tendsto cubicA (𝓝[<] (1 / 8)) atTop := by
  have hden : Tendsto (fun b => 1 - 2 * cubicR b) (𝓝[<] (1 / 8)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (cubicR_tendsto_eighth.const_mul 2)
      norm_num at h; exact h
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 8)] with b hb
      have hr := (cubicR_bounds hb.1 hb.2).2
      show 0 < 1 - 2 * cubicR b; linarith
  have hinv : Tendsto (fun b => (1 - 2 * cubicR b)⁻¹) (𝓝[<] (1 / 8)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  have hy : Tendsto cubicY (𝓝[<] (1 / 8)) atTop := by
    have hnum : Tendsto (fun b => 1 + cubicR b) (𝓝[<] (1 / 8)) (𝓝 (3 / 2)) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add cubicR_tendsto_eighth
      norm_num at h; exact h
    have h := Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 3 / 2) hnum hinv
    refine h.congr' ?_
    filter_upwards with b; dsimp only [cubicY]; rw [div_eq_mul_inv]
  have hy3 : Tendsto (fun b => cubicY b ^ 3) (𝓝[<] (1 / 8)) atTop := by
    have h := (hy.atTop_mul_atTop₀ hy).atTop_mul_atTop₀ hy
    refine h.congr' ?_; filter_upwards with b; ring
  have h := hy3.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  refine h.congr' ?_; filter_upwards with b; dsimp only [cubicA]; ring

private lemma cubic_factor_tendsto_eighth :
    Tendsto (fun b => (1 + 2 * cubicY b) / cubicA b ^ ((1 : ℝ) / 3)) (𝓝[<] (1 / 8)) (𝓝 2) := by
  have hy_inv : Tendsto (fun b => (cubicY b)⁻¹) (𝓝[<] (1 / 8)) (𝓝 0) := by
    have hden : Tendsto (fun b => 1 - 2 * cubicR b) (𝓝[<] (1 / 8)) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (cubicR_tendsto_eighth.const_mul 2)
      norm_num at h; exact h
    have hnum : Tendsto (fun b => 1 + cubicR b) (𝓝[<] (1 / 8)) (𝓝 (3 / 2)) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add cubicR_tendsto_eighth
      norm_num at h; exact h
    have h := hden.div hnum (by norm_num)
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards with b; simp only [Pi.div_apply, cubicY]; rw [inv_div]
  have hlim : Tendsto (fun b => ((cubicY b)⁻¹ + 2) / (1 - (cubicY b)⁻¹ ^ 3) ^ ((1 : ℝ) / 3))
      (𝓝[<] (1 / 8)) (𝓝 ((0 + 2) / (1 - 0 ^ 3) ^ ((1 : ℝ) / 3))) :=
    (hy_inv.add tendsto_const_nhds).div
      (((tendsto_const_nhds.sub (hy_inv.pow 3)).rpow_const (Or.inl (by norm_num)))) (by norm_num)
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 8)] with b hb
  have hy1 := cubicY_gt_one hb.1 hb.2
  have hy0 : 0 < cubicY b := by linarith
  have h1my : 0 < 1 - (cubicY b)⁻¹ ^ 3 := by
    have hinv_lt : (cubicY b)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy1
    have hinv_pos : 0 < (cubicY b)⁻¹ := inv_pos.mpr hy0
    have h3 : (cubicY b)⁻¹ ^ 3 < 1 := pow_lt_one₀ hinv_pos.le hinv_lt (by norm_num)
    linarith
  have ha_eq : cubicA b = cubicY b ^ 3 * (1 - (cubicY b)⁻¹ ^ 3) := by
    dsimp only [cubicA]; field_simp
  have ha_rpow : cubicA b ^ ((1 : ℝ) / 3) = cubicY b * (1 - (cubicY b)⁻¹ ^ 3) ^ ((1 : ℝ) / 3) := by
    rw [ha_eq, Real.mul_rpow (by positivity) h1my.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hy0.le]
    norm_num
  rw [ha_rpow]
  have hden_ne : (1 - (cubicY b)⁻¹ ^ 3) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos h1my _).ne'
  field_simp

private lemma f0_and_f1_at_eighth :
    f0 (1 / 8) = Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi ^ 2) ∧
    f1 (1 / 8) = Real.sqrt 3 * Real.pi * f0 (1 / 8) := by
  have hG1_ode := cubic_ode_invariance
    (w := J1) (w' := J1') (w'' := J1'')
    (fun a ha => J1_hasDerivAt ha) (fun a ha => J1'_hasDerivAt ha) (fun a ha => J1_ode ha)
  rcases hG1_ode with ⟨G1', G1'', hG1d1, hG1d2, hG1eq⟩
  have hspan1 := ode2_span_Ioo (a := 0) (b := 1 / 8) (cW := -1) (by norm_num) (by norm_num) (by norm_num)
    (fun b hb => f0_hasDerivAt_1 (by rw [abs_of_pos hb.1]; linarith [hb.2]))
    (fun b hb => f0_hasDerivAt_2 (by rw [abs_of_pos hb.1]; linarith [hb.2]))
    (fun b hb => f1_hasDerivAt_1 hb.1 (by linarith [hb.2]))
    hG1d1 hG1d2
    (fun b hb => f0_ode (by rw [abs_of_pos hb.1]; linarith [hb.2]))
    hG1eq
    (fun b hb => (f0_pos_on hb.1 (by linarith [hb.2])).ne')
    (fun b hb => f0_f1_wronskian b ⟨hb.1, by linarith [hb.2]⟩)
  rcases hspan1 with ⟨A0, A1, hAeq⟩
  have hG1_lim0 : Tendsto (fun b => (1 + 2 * cubicY b) * J1 (cubicA b)) (𝓝[>] 0)
      (𝓝 (3 * (2 * Real.pi / Real.sqrt 3))) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add (cubicY_tendsto_zero.const_mul 2)).mul
      (J1_tendsto_zero.comp cubicA_tendsto_zero)
    norm_num at h1; exact h1
  have hA_coeffs := extract_2_coeffs_bounded
    (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with b hb; exact hAeq b hb)
    f0_tendsto_zero f1_add_log_tendsto_zero hG1_lim0
  have hG1_id : ∀ b ∈ Set.Ioo (0 : ℝ) (1 / 8),
      (1 + 2 * cubicY b) * J1 (cubicA b) = (3 * (2 * Real.pi / Real.sqrt 3)) * f0 b := by
    intro b hb; rw [hAeq b hb, hA_coeffs.1, hA_coeffs.2]; ring
  -- Take b → (1/8)⁻ in hG1_id!
  have hG1_lim8 : Tendsto (fun b => (1 + 2 * cubicY b) * J1 (cubicA b)) (𝓝[<] (1 / 8))
      (𝓝 (2 * (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi)))) := by
    have h := cubic_factor_tendsto_eighth.mul (J1_tendsto_atTop.comp cubicA_tendsto_atTop)
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 8)] with b hb
    have hne : cubicA b ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (cubicA_pos hb.1 hb.2) _).ne'
    dsimp only [Function.comp_apply]; field_simp
  have hf0_lim8 : Tendsto (fun b => (3 * (2 * Real.pi / Real.sqrt 3)) * f0 b) (𝓝[<] (1 / 8))
      (𝓝 ((3 * (2 * Real.pi / Real.sqrt 3)) * f0 (1 / 8))) :=
    ((f0_hasDerivAt_1 (b := 1 / 8) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul _
  have hG1_lim8' : Tendsto (fun b => (1 + 2 * cubicY b) * J1 (cubicA b)) (𝓝[<] (1 / 8))
      (𝓝 ((3 * (2 * Real.pi / Real.sqrt 3)) * f0 (1 / 8))) :=
    hf0_lim8.congr' (by filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 8)] with b hb; exact (hG1_id b hb).symm)
  have hf0_eq_raw := tendsto_nhds_unique hG1_lim8' hG1_lim8
  have hf0_val : f0 (1 / 8) = Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi ^ 2) := by
    have h3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul : 6 * Real.pi * f0 (1 / 8) = 3 * Real.Gamma (1 / 3) ^ 3 / Real.pi := by
      have h1 : 3 * (2 * Real.pi / Real.sqrt 3) * f0 (1 / 8) * Real.sqrt 3 =
          2 * (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi)) * Real.sqrt 3 := by
        rw [hf0_eq_raw]
      have hL : 3 * (2 * Real.pi / Real.sqrt 3) * f0 (1 / 8) * Real.sqrt 3 = 6 * Real.pi * f0 (1 / 8) := by
        field_simp; ring
      have hR : 2 * (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi)) * Real.sqrt 3 =
          3 * Real.Gamma (1 / 3) ^ 3 / Real.pi := by
        field_simp
        rw [Real.sq_sqrt (by norm_num)]
      linarith
    rw [eq_div_iff (by positivity)]
    have h2 : 6 * Real.pi * f0 (1 / 8) * Real.pi = 3 * Real.Gamma (1 / 3) ^ 3 := by
      rw [hmul]; field_simp
    linarith
  -- Now do G3(b) = (1 + 2*cubicY b) * (J3(cubicA b) + (1/2) * J1(cubicA b))!
  let W : ℝ → ℝ := fun a => J3 a + (1 / 2 : ℝ) * J1 a
  let W' : ℝ → ℝ := fun a => J3' a + (1 / 2 : ℝ) * J1' a
  let W'' : ℝ → ℝ := fun a => J3'' a + (1 / 2 : ℝ) * J1'' a
  have hG3_ode := cubic_ode_invariance (w := W) (w' := W') (w'' := W'')
    (fun a ha => (J3_hasDerivAt ha).add ((J1_hasDerivAt ha).const_mul (1 / 2)))
    (fun a ha => (J3'_hasDerivAt ha).add ((J1'_hasDerivAt ha).const_mul (1 / 2)))
    (fun a ha => by dsimp only [W, W', W'']; linear_combination J3_ode ha + (1 / 2) * J1_ode ha)
  rcases hG3_ode with ⟨G3', G3'', hG3d1, hG3d2, hG3eq⟩
  have hspan3 := ode2_span_Ioo (a := 0) (b := 1 / 8) (cW := -1) (by norm_num) (by norm_num) (by norm_num)
    (fun b hb => f0_hasDerivAt_1 (by rw [abs_of_pos hb.1]; linarith [hb.2]))
    (fun b hb => f0_hasDerivAt_2 (by rw [abs_of_pos hb.1]; linarith [hb.2]))
    (fun b hb => f1_hasDerivAt_1 hb.1 (by linarith [hb.2]))
    hG3d1 hG3d2
    (fun b hb => f0_ode (by rw [abs_of_pos hb.1]; linarith [hb.2]))
    hG3eq
    (fun b hb => (f0_pos_on hb.1 (by linarith [hb.2])).ne')
    (fun b hb => f0_f1_wronskian b ⟨hb.1, by linarith [hb.2]⟩)
  rcases hspan3 with ⟨B0, B1, hBeq⟩
  -- Limit of (1 + 2*cubicY b) * W (cubicA b) + log b as b → 0⁺ is log 27!
  have hW_add_log : Tendsto (fun a => W a + Real.log a) (𝓝[>] 0) (𝓝 (Real.log 27)) := by
    have h := J3_add_log_tendsto_zero.add (J1_tendsto_zero.const_mul (1 / 2 : ℝ))
    have hval : Real.log 27 - Real.pi / Real.sqrt 3 + 1 / 2 * (2 * Real.pi / Real.sqrt 3) = Real.log 27 := by
      ring
    rw [hval] at h
    refine h.congr' ?_; filter_upwards with a; dsimp only [W]; ring
  have hG3_lim0 : Tendsto (fun b => (1 + 2 * cubicY b) * W (cubicA b) + Real.log b) (𝓝[>] 0)
      (𝓝 (Real.log 27)) := by
    have hr0 : Tendsto cubicR (𝓝[>] 0) (𝓝 0) := cubicR_tendsto_zero.mono_right nhdsWithin_le_nhds
    have hp_lim : Tendsto (fun b => 1 + 2 * cubicY b) (𝓝[>] 0) (𝓝 3) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add (cubicY_tendsto_zero.const_mul 2)
      norm_num at h; exact h
    have hq_lim : Tendsto (fun b => Real.log (9 * (1 - cubicR b + cubicR b ^ 2) / (1 - 2 * cubicR b) ^ 3))
        (𝓝[>] 0) (𝓝 (Real.log 9)) := by
      have hnum : Tendsto (fun b => 9 * (1 - cubicR b + cubicR b ^ 2)) (𝓝[>] 0) (𝓝 9) := by
        have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hr0).add (hr0.pow 2)).const_mul 9
        norm_num at h; exact h
      have hden : Tendsto (fun b => (1 - 2 * cubicR b) ^ 3) (𝓝[>] 0) (𝓝 1) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hr0.const_mul 2)).pow 3
        norm_num at h; exact h
      have hd := hnum.div hden (by norm_num)
      rw [div_one] at hd
      exact hd.log (by norm_num)
    have hrem : Tendsto (fun b => (2 / (1 - 2 * cubicR b)) * (cubicR b * Real.log b)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun b => 2 / (1 - 2 * cubicR b)) (𝓝[>] 0) (𝓝 2) := by
        have h := (tendsto_const_nhds (x := (2 : ℝ))).div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (hr0.const_mul 2)) (by norm_num)
        norm_num at h; exact h
      have h := h1.mul tendsto_rpow_third_mul_log_zero
      simpa [mul_zero, cubicR] using h
    have htot := ((hp_lim.mul (hW_add_log.comp cubicA_tendsto_zero)).sub (hp_lim.mul hq_lim)).sub hrem
    have hval : 3 * Real.log 27 - 3 * Real.log 9 - 0 = Real.log 27 := by
      have h27 : Real.log 27 = 3 * Real.log 3 := by
        rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
      have h9 : Real.log 9 = 2 * Real.log 3 := by
        rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    rw [hval] at htot
    refine htot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with b hb
    rcases cubicR_bounds hb.1 hb.2 with ⟨hrpos, hrlt⟩
    set r := cubicR b
    set d := 1 - 2 * r
    have hdpos : 0 < d := by dsimp only [d]; linarith
    have hqpos : 0 < 1 - r + r ^ 2 := by nlinarith
    have ha_eq : cubicA b = r * (9 * (1 - r + r ^ 2) / d ^ 3) := by
      dsimp only [cubicA, cubicY]
      rw [div_pow, div_sub_one (pow_ne_zero 3 hdpos.ne')]
      have : (1 + r) ^ 3 - d ^ 3 = r * (9 * (1 - r + r ^ 2)) := by dsimp only [d]; ring
      rw [this]; ring
    have hlogA : Real.log (cubicA b) = (1 / 3 : ℝ) * Real.log b + Real.log (9 * (1 - r + r ^ 2) / d ^ 3) := by
      rw [ha_eq, Real.log_mul hrpos.ne' (by positivity)]
      congr 1; dsimp only [r, cubicR]; rw [Real.log_rpow hb.1]
    have hp_eq : 1 + 2 * cubicY b = 3 / d := by
      dsimp only [cubicY]
      have : 1 + 2 * ((1 + r) / d) = (d + 2 * (1 + r)) / d := by field_simp [hdpos.ne']
      rw [this]; congr 1; dsimp only [d]; ring
    dsimp only [Function.comp_apply]
    rw [hlogA]
    have hdiff_p : (1 + 2 * cubicY b) * (1 / 3 : ℝ) - 1 = 2 * r / d := by
      rw [hp_eq]; field_simp [hdpos.ne']; dsimp only [d]; ring
    calc (1 + 2 * cubicY b) * (W (cubicA b) + (1 / 3 * Real.log b + Real.log (9 * (1 - r + r ^ 2) / d ^ 3))) -
            (1 + 2 * cubicY b) * Real.log (9 * (1 - r + r ^ 2) / d ^ 3) -
            2 / d * (r * Real.log b)
        = (1 + 2 * cubicY b) * W (cubicA b) + ((1 + 2 * cubicY b) * (1 / 3) - 1) * Real.log b +
            Real.log b - 2 * r / d * Real.log b := by ring
      _ = (1 + 2 * cubicY b) * W (cubicA b) + Real.log b := by rw [hdiff_p]; ring
  have hB_coeffs := extract_2_coeffs_log
    (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with b hb; exact hBeq b hb)
    f0_tendsto_zero f1_add_log_tendsto_zero hG3_lim0
  have hG3_id : ∀ b ∈ Set.Ioo (0 : ℝ) (1 / 8),
      (1 + 2 * cubicY b) * W (cubicA b) = f1 b := by
    intro b hb; rw [hBeq b hb, hB_coeffs.1, hB_coeffs.2]; ring
  -- Take b → (1/8)⁻ in hG3_id!
  have hW_atTop : Tendsto (fun a => a ^ ((1 : ℝ) / 3) * W a) atTop
      (𝓝 (0 + (1 / 2 : ℝ) * (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi)))) := by
    have h := J3_tendsto_atTop.add (J1_tendsto_atTop.const_mul (1 / 2 : ℝ))
    refine h.congr' ?_; filter_upwards with a; dsimp only [W]; ring
  have hG3_lim8 : Tendsto (fun b => (1 + 2 * cubicY b) * W (cubicA b)) (𝓝[<] (1 / 8))
      (𝓝 (2 * (0 + (1 / 2 : ℝ) * (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi))))) := by
    have h := cubic_factor_tendsto_eighth.mul (hW_atTop.comp cubicA_tendsto_atTop)
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 8)] with b hb
    have hne : cubicA b ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (cubicA_pos hb.1 hb.2) _).ne'
    dsimp only [Function.comp_apply]; field_simp
  have hf1_lim8 : Tendsto f1 (𝓝[<] (1 / 8)) (𝓝 (f1 (1 / 8))) :=
    (f1_hasDerivAt_1 (b := 1 / 8) (by norm_num) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hG3_lim8' : Tendsto (fun b => (1 + 2 * cubicY b) * W (cubicA b)) (𝓝[<] (1 / 8)) (𝓝 (f1 (1 / 8))) :=
    hf1_lim8.congr' (by filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 8)] with b hb; exact (hG3_id b hb).symm)
  have hf1_eq_raw := tendsto_nhds_unique hG3_lim8' hG3_lim8
  refine ⟨hf0_val, ?_⟩
  rw [hf1_eq_raw, hf0_val]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-! ### Clausen and logarithmic Clausen identities on (0, 1/5) -/

private noncomputable def Y1' (x : ℝ) : ℝ :=
  pserD1 cSeq x * Real.log |x| + Y0 x / x + pserD1 (fun k => cSeq k * hSeq k) x -
    Real.log 108 * pserD1 cSeq x

private noncomputable def Y1'' (x : ℝ) : ℝ :=
  pserD2 cSeq x * Real.log |x| + 2 * pserD1 cSeq x / x - Y0 x / x ^ 2 +
    pserD2 (fun k => cSeq k * hSeq k) x - Real.log 108 * pserD2 cSeq x

private noncomputable def Y1''' (x : ℝ) : ℝ :=
  pserD3 cSeq x * Real.log |x| + 3 * pserD2 cSeq x / x - 3 * pserD1 cSeq x / x ^ 2 +
    2 * Y0 x / x ^ 3 + pserD3 (fun k => cSeq k * hSeq k) x - Real.log 108 * pserD3 cSeq x

private lemma hasDerivAt_log_abs_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt (fun t : ℝ => Real.log |t|) (1 / x) x := by
  have h := (Real.hasDerivAt_log (neg_ne_zero.mpr hx.ne)).comp x (hasDerivAt_id x).neg
  have hev : (fun t : ℝ => Real.log (-t)) =ᶠ[𝓝 x] (fun t : ℝ => Real.log |t|) := by
    filter_upwards [Iio_mem_nhds hx] with t ht
    rw [abs_of_neg ht]
  refine (h.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hxne : x ≠ 0 := hx.ne
  field_simp

private lemma Y1_hasDerivAt_1 {x : ℝ} (hx0 : -1 < x) (hx1 : x < 0) : HasDerivAt Y1 (Y1' x) x := by
  have hx_abs : |x| < 1 := by rw [abs_of_neg hx1]; linarith
  have h0 := pser_hasDerivAt_1 polyBound_cSeq hx_abs
  have h1 := pser_hasDerivAt_1 polyBound_chSeq hx_abs
  have hlog := hasDerivAt_log_abs_neg hx1
  refine (((h0.mul hlog).add h1).sub (h0.const_mul (Real.log 108))).congr_deriv ?_
  dsimp only [Y1', Y0]; ring

private lemma Y1_hasDerivAt_2 {x : ℝ} (hx0 : -1 < x) (hx1 : x < 0) : HasDerivAt Y1' (Y1'' x) x := by
  have hx_abs : |x| < 1 := by rw [abs_of_neg hx1]; linarith
  have h0 := pser_hasDerivAt_1 polyBound_cSeq hx_abs
  have h0' := pser_hasDerivAt_2 polyBound_cSeq hx_abs
  have h1' := pser_hasDerivAt_2 polyBound_chSeq hx_abs
  have hlog := hasDerivAt_log_abs_neg hx1
  have hdiv := h0.div (hasDerivAt_id x) hx1.ne
  refine ((((h0'.mul hlog).add hdiv).add h1').sub (h0'.const_mul (Real.log 108))).congr_deriv ?_
  simp only [id_eq, Y1'', Y0]
  have hxne : x ≠ 0 := hx1.ne
  field_simp; ring

private lemma Y1_hasDerivAt_3 {x : ℝ} (hx0 : -1 < x) (hx1 : x < 0) : HasDerivAt Y1'' (Y1''' x) x := by
  have hx_abs : |x| < 1 := by rw [abs_of_neg hx1]; linarith
  have h0 := pser_hasDerivAt_1 polyBound_cSeq hx_abs
  have h0' := pser_hasDerivAt_2 polyBound_cSeq hx_abs
  have h0'' := pser_hasDerivAt_3 polyBound_cSeq hx_abs
  have h1'' := pser_hasDerivAt_3 polyBound_chSeq hx_abs
  have hlog := hasDerivAt_log_abs_neg hx1
  have hdiv1 := (h0'.const_mul 2).div (hasDerivAt_id x) hx1.ne
  have hdiv2 := h0.div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hx1.ne)
  refine (((((h0''.mul hlog).add hdiv1).sub hdiv2).add h1'').sub
    (h0''.const_mul (Real.log 108))).congr_deriv ?_
  simp only [Pi.pow_apply, id_eq, Y1''', Y0]
  have hxne : x ≠ 0 := hx1.ne
  field_simp; ring

private lemma Y1_ode {x : ℝ} (hx0 : -1 < x) (hx1 : x < 0) :
    x ^ 2 * (1 - x) * Y1''' x + x * (3 - 9 / 2 * x) * Y1'' x +
      (1 - 29 / 9 * x) * Y1' x - 1 / 9 * Y1 x = 0 := by
  have hx_abs : |x| < 1 := by rw [abs_of_neg hx1]; linarith
  have h0 := Y0_ode hx_abs
  have h1 := Y1t_ode hx_abs
  have hxne : x ≠ 0 := hx1.ne
  dsimp only [Y1, Y1', Y1'', Y1''']
  have hcomb :
      x ^ 2 * (1 - x) * (pserD3 cSeq x * Real.log |x| + 3 * pserD2 cSeq x / x -
          3 * pserD1 cSeq x / x ^ 2 + 2 * Y0 x / x ^ 3 +
          pserD3 (fun k => cSeq k * hSeq k) x - Real.log 108 * pserD3 cSeq x) +
        x * (3 - 9 / 2 * x) * (pserD2 cSeq x * Real.log |x| + 2 * pserD1 cSeq x / x -
          Y0 x / x ^ 2 + pserD2 (fun k => cSeq k * hSeq k) x - Real.log 108 * pserD2 cSeq x) +
        (1 - 29 / 9 * x) * (pserD1 cSeq x * Real.log |x| + Y0 x / x +
          pserD1 (fun k => cSeq k * hSeq k) x - Real.log 108 * pserD1 cSeq x) -
        1 / 9 * (Y0 x * Real.log |x| + Y1t x - Real.log 108 * Y0 x) =
      (Real.log |x| - Real.log 108) *
        (x ^ 2 * (1 - x) * pserD3 cSeq x + x * (3 - 9 / 2 * x) * pserD2 cSeq x +
          (1 - 29 / 9 * x) * pserD1 cSeq x - 1 / 9 * Y0 x) +
      (x ^ 2 * (1 - x) * pserD3 (fun k => cSeq k * hSeq k) x +
        x * (3 - 9 / 2 * x) * pserD2 (fun k => cSeq k * hSeq k) x +
        (1 - 29 / 9 * x) * pserD1 (fun k => cSeq k * hSeq k) x - 1 / 9 * Y1t x +
        3 * x * (1 - x) * pserD2 cSeq x + (3 - 6 * x) * pserD1 cSeq x - 13 / 18 * Y0 x) := by
    field_simp; ring
  rw [hcomb, h0, h1]; ring

private lemma clausen_at_eighth :
    Y0 (-9 / 16) = f0 (1 / 8) ^ 2 ∧ Y1 (-9 / 16) = -(f0 (1 / 8) * f1 (1 / 8)) := by
  have hx_range : ∀ b ∈ Set.Ioo (0 : ℝ) (1 / 5), -1 < -4 * b * (1 + b) ∧ -4 * b * (1 + b) < 0 := by
    intro b hb
    constructor <;> nlinarith [hb.1, hb.2]
  have hx_abs : ∀ b ∈ Set.Ioo (0 : ℝ) (1 / 5), |-4 * b * (1 + b)| < 1 := by
    intro b hb
    rcases hx_range b hb with ⟨h1, h2⟩
    rw [abs_of_neg h2]; linarith
  have hx_lim : Tendsto (fun b : ℝ => -4 * b * (1 + b)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun b : ℝ => -4 * b * (1 + b)) (𝓝[>] 0) (𝓝 (-4 * 0 * (1 + 0))) :=
      (((tendsto_id.const_mul (-4 : ℝ)).mul (tendsto_const_nhds.add tendsto_id))).mono_left
        nhdsWithin_le_nhds
    simpa using h
  have hY0_lim : Tendsto (fun b => Y0 (-4 * b * (1 + b))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Tendsto Y0 (𝓝 0) (𝓝 (Y0 0)) :=
      (pser_hasDerivAt_1 polyBound_cSeq (x := 0) (by norm_num)).continuousAt.tendsto
    have h0 : Y0 0 = 1 := by unfold Y0; rw [pser_eval_zero, cSeq_zero]
    rw [h0] at hc
    exact hc.comp hx_lim
  have hY1t_lim : Tendsto (fun b => Y1t (-4 * b * (1 + b))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto Y1t (𝓝 0) (𝓝 (Y1t 0)) :=
      (pser_hasDerivAt_1 polyBound_chSeq (x := 0) (by norm_num)).continuousAt.tendsto
    have h0 : Y1t 0 = 0 := by unfold Y1t; rw [pser_eval_zero]; simp [hSeq_zero]
    rw [h0] at hc
    exact hc.comp hx_lim
  -- Span for Y0:
  have hspan0 := ode3_span_Ioo (a := 0) (b := 1 / 5) (by norm_num) (by norm_num)
    (fun b hb => f0_hasDerivAt_1 (by rw [abs_of_pos hb.1]; linarith [hb.2]))
    (fun b hb => f0_hasDerivAt_2 (by rw [abs_of_pos hb.1]; linarith [hb.2]))
    (fun b hb => f1_hasDerivAt_1 hb.1 (by linarith [hb.2]))
    (fun b hb => f0_ode (by rw [abs_of_pos hb.1]; linarith [hb.2]))
    (fun b hb => (f0_pos_on hb.1 hb.2).ne')
    (fun b hb => f0_f1_wronskian b ⟨hb.1, by linarith [hb.2]⟩)
    (fun b hb => pser_hasDerivAt_1 polyBound_cSeq (hx_abs b hb))
    (fun b hb => pser_hasDerivAt_2 polyBound_cSeq (hx_abs b hb))
    (fun b hb => pser_hasDerivAt_3 polyBound_cSeq (hx_abs b hb))
    (fun b hb => Y0_ode (hx_abs b hb))
  rcases hspan0 with ⟨C0, C1, C2, hY0_span⟩
  have hC := extract_3_coeffs_bounded
    (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)] with b hb; exact hY0_span b hb)
    f0_tendsto_zero f1_add_log_tendsto_zero hY0_lim
  have hY0_eq : ∀ b ∈ Set.Ioo (0 : ℝ) (1 / 5), Y0 (-4 * b * (1 + b)) = f0 b ^ 2 := by
    intro b hb
    have h := hY0_span b hb
    change Y0 (-4 * b * (1 + b)) = C0 * f0 b ^ 2 + C1 * (f0 b * f1 b) + C2 * f1 b ^ 2 at h
    rw [h, hC.1, hC.2.1, hC.2.2]; ring
  -- Span for Y1:
  have hspan1 := ode3_span_Ioo (a := 0) (b := 1 / 5) (by norm_num) (by norm_num)
    (fun b hb => f0_hasDerivAt_1 (by rw [abs_of_pos hb.1]; linarith [hb.2]))
    (fun b hb => f0_hasDerivAt_2 (by rw [abs_of_pos hb.1]; linarith [hb.2]))
    (fun b hb => f1_hasDerivAt_1 hb.1 (by linarith [hb.2]))
    (fun b hb => f0_ode (by rw [abs_of_pos hb.1]; linarith [hb.2]))
    (fun b hb => (f0_pos_on hb.1 hb.2).ne')
    (fun b hb => f0_f1_wronskian b ⟨hb.1, by linarith [hb.2]⟩)
    (fun b hb => Y1_hasDerivAt_1 (hx_range b hb).1 (hx_range b hb).2)
    (fun b hb => Y1_hasDerivAt_2 (hx_range b hb).1 (hx_range b hb).2)
    (fun b hb => Y1_hasDerivAt_3 (hx_range b hb).1 (hx_range b hb).2)
    (fun b hb => Y1_ode (hx_range b hb).1 (hx_range b hb).2)
  rcases hspan1 with ⟨D0, D1, D2, hY1_span⟩
  have hY1_sub_log : Tendsto (fun b => Y1 (-4 * b * (1 + b)) - Real.log b) (𝓝[>] 0)
      (𝓝 (-Real.log 27)) := by
    have hlog4 : Tendsto (fun b : ℝ => Real.log (4 * (1 + b))) (𝓝[>] 0) (𝓝 (Real.log 4)) := by
      have h : Tendsto (fun b : ℝ => 4 * (1 + b)) (𝓝[>] 0) (𝓝 (4 * (1 + 0))) :=
        ((tendsto_const_nhds.add tendsto_id).const_mul 4).mono_left nhdsWithin_le_nhds
      norm_num at h
      exact h.log (by norm_num)
    have hf0_sq_log : Tendsto (fun b => (f0 b ^ 2 - 1) * Real.log b) (𝓝[>] 0) (𝓝 0) := by
      have h := (f0_tendsto_zero.add (tendsto_const_nhds (x := (1 : ℝ)))).mul f0_sub_one_mul_log_tendsto_zero
      rw [mul_zero] at h
      refine h.congr' ?_; filter_upwards with b; ring
    have htot := ((hf0_sq_log.add (hY0_lim.mul hlog4)).add hY1t_lim).sub
      (hY0_lim.const_mul (Real.log 108))
    have hval : 0 + 1 * Real.log 4 + 0 - Real.log 108 * 1 = -Real.log 27 := by
      have h108 : Real.log 108 = Real.log 4 + Real.log 27 := by
        rw [show (108 : ℝ) = 4 * 27 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    rw [hval] at htot
    refine htot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)] with b hb
    have h4b : -4 * b * (1 + b) < 0 := (hx_range b hb).2
    have habs : |-4 * b * (1 + b)| = b * (4 * (1 + b)) := by
      rw [abs_of_neg h4b]; ring
    have hlog_eq : Real.log |-4 * b * (1 + b)| = Real.log b + Real.log (4 * (1 + b)) := by
      rw [habs, Real.log_mul hb.1.ne' (by linarith [hb.1])]
    rw [Y1, hlog_eq, hY0_eq b hb]
    ring
  have hD := extract_3_coeffs_neg_log
    (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5)] with b hb; exact hY1_span b hb)
    f0_tendsto_zero f0_sub_one_mul_log_tendsto_zero f1_add_log_tendsto_zero hY1_sub_log
  have hY1_eq : ∀ b ∈ Set.Ioo (0 : ℝ) (1 / 5), Y1 (-4 * b * (1 + b)) = -(f0 b * f1 b) := by
    intro b hb; rw [hY1_span b hb, hD.1, hD.2.1, hD.2.2]; ring
  have h18 : (1 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 5) := ⟨by norm_num, by norm_num⟩
  have hval0 := hY0_eq (1 / 8) h18
  have hval1 := hY1_eq (1 / 8) h18
  rw [show -4 * (1 / 8 : ℝ) * (1 + 1 / 8) = -9 / 16 by norm_num] at hval0 hval1
  exact ⟨hval0, hval1⟩

end OMA_mo_507666

theorem OMA.solution : type_of% @OMA.S_mo_507666.main := by
  have hcl := OMA_mo_507666.clausen_at_eighth
  have hval := OMA_mo_507666.f0_and_f1_at_eighth
  have hY0 : OMA_mo_507666.Y0 (-9 / 16) = Real.Gamma (1 / 3) ^ 6 / (4 * Real.pi ^ 4) := by
    rw [hcl.1, hval.1]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  have hY1 : OMA_mo_507666.Y1 (-9 / 16) =
      -(Real.sqrt 3 * Real.pi) * (Real.Gamma (1 / 3) ^ 6 / (4 * Real.pi ^ 4)) := by
    have hsq : OMA_mo_507666.f0 (1 / 8) ^ 2 = Real.Gamma (1 / 3) ^ 6 / (4 * Real.pi ^ 4) := by
      rw [← hcl.1, hY0]
    rw [hcl.2, hval.2]
    linear_combination -(Real.sqrt 3 * Real.pi) * hsq
  have hlog : Real.log |(-9 / 16 : ℝ)| - Real.log 108 = -Real.log 192 := by
    rw [abs_of_neg (by norm_num : (-9 / 16 : ℝ) < 0),
        show -(-9 / 16 : ℝ) = 9 / 16 by norm_num,
        ← Real.log_div (by norm_num) (by norm_num),
        show (9 / 16 : ℝ) / 108 = (192 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hY1t : OMA_mo_507666.Y1t (-9 / 16) =
      Real.Gamma (1 / 3) ^ 6 / (4 * Real.pi ^ 4) * (Real.log 192 - Real.sqrt 3 * Real.pi) := by
    have hdef : OMA_mo_507666.Y1 (-9 / 16) =
        OMA_mo_507666.Y0 (-9 / 16) * (Real.log |(-9 / 16 : ℝ)| - Real.log 108) +
        OMA_mo_507666.Y1t (-9 / 16) := by
      unfold OMA_mo_507666.Y1; ring
    rw [hlog, hY0, hY1] at hdef
    linarith
  have hs : Summable (fun k : ℕ => (OMA_mo_507666.cSeq k * OMA_mo_507666.hSeq k) * (-9 / 16 : ℝ) ^ k) :=
    OMA_mo_507666.pser_summable OMA_mo_507666.polyBound_chSeq (by norm_num)
  have hhas : HasSum (fun k : ℕ => (OMA_mo_507666.cSeq k * OMA_mo_507666.hSeq k) * (-9 / 16 : ℝ) ^ k)
      (Real.Gamma (1 / 3) ^ 6 / (4 * Real.pi ^ 4) * (Real.log 192 - Real.sqrt 3 * Real.pi)) := by
    rw [← hY1t]
    exact hs.hasSum
  refine hhas.congr_fun fun k => ?_
  symm
  unfold OMA_mo_507666.cSeq OMA_mo_507666.hSeq
  have hpow : (-9 / 16 : ℝ) ^ k / (108 : ℝ) ^ k = (1 : ℝ) / (-192 : ℝ) ^ k := by
    rw [← div_pow, show (-9 / 16 : ℝ) / 108 = (-192 : ℝ)⁻¹ by norm_num, inv_pow, one_div]
  calc (((2 * k).choose k : ℝ) ^ 2 * ((3 * k).choose k : ℝ)) / (108 : ℝ) ^ k *
          (3 * (harmonic (3 * k) : ℝ) + 2 * (harmonic (2 * k) : ℝ) - 5 * (harmonic k : ℝ)) *
          (-9 / 16 : ℝ) ^ k
      = (((2 * k).choose k : ℝ) ^ 2 * ((3 * k).choose k : ℝ)) * ((-9 / 16 : ℝ) ^ k / (108 : ℝ) ^ k) *
          (3 * (harmonic (3 * k) : ℝ) + 2 * (harmonic (2 * k) : ℝ) - 5 * (harmonic k : ℝ)) := by ring
    _ = (((2 * k).choose k : ℝ) ^ 2 * ((3 * k).choose k : ℝ)) * (1 / (-192 : ℝ) ^ k) *
          (3 * (harmonic (3 * k) : ℝ) + 2 * (harmonic (2 * k) : ℝ) - 5 * (harmonic k : ℝ)) := by rw [hpow]
    _ = (((2 * k).choose k : ℝ) ^ 2 * ((3 * k).choose k : ℝ)) / (-192 : ℝ) ^ k *
          (3 * (harmonic (3 * k) : ℝ) + 2 * (harmonic (2 * k) : ℝ) - 5 * (harmonic k : ℝ)) := by ring

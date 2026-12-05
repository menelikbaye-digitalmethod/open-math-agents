import OMAStatements.S_oeis_a060454
import Mathlib

/-! Lattice points near the segment to `(1, 4, …, n²)`: the stated A060454 formula.

The integer quadratic form `Q(z) = (v·v)(z·z) - (z·v)²` is invariant under `z ↦ ±z + kv`, so
it suffices to bound `‖z - tv‖²` for `t ∈ [0, 1/2]`. There an endpoint estimate, a window of
sixteen squares and finite interval certificates (accepting a cell either by a distance bound or
because the rounding of `tv` is constant on it and its form value is large enough) give
`Q(z) > M - 1`, where `M` is `A060452(n)` for `n ≤ 37` and `A000538(n-1)` for `n ≥ 38`. -/

namespace OMA.S_oeis_a060454.Pf

open Finset

noncomputable abbrev p (i : ℕ) : ℝ := ((i : ℝ) + 1) ^ 2
noncomputable abbrev total (n : ℕ) : ℝ := ∑ i ∈ range n, p i ^ 2
noncomputable abbrev err (n : ℕ) (x : ℕ → ℤ) (t : ℝ) : ℝ :=
  ∑ i ∈ range n, ((x i : ℝ) - t * p i) ^ 2
noncomputable abbrev threshold (n : ℕ) : ℝ := 1 - p (n-1) ^ 2 / total n
noncomputable abbrev lowM (n : ℕ) (M : ℝ) : ℝ := (M - 1/2) / total n
noncomputable abbrev zz (n : ℕ) (z : ℕ → ℤ) : ℝ := ∑ i ∈ range n, (z i : ℝ) ^ 2
noncomputable abbrev zv (n : ℕ) (z : ℕ → ℤ) : ℝ := ∑ i ∈ range n, (z i : ℝ) * p i
noncomputable abbrev Q (n : ℕ) (z : ℕ → ℤ) : ℝ := total n * zz n z - zv n z ^ 2

/-! ## Algebra of the quadratic form -/

lemma err_expand (n : ℕ) (z : ℕ → ℤ) (t : ℝ) :
    err n z t = zz n z - 2 * t * zv n z + t ^ 2 * total n := by
  simp only [err, zz, zv, total, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma err_Q (n : ℕ) (z : ℕ → ℤ) (t : ℝ) :
    total n * err n z t = Q n z + (t * total n - zv n z) ^ 2 := by
  rw [err_expand]
  simp only [Q]
  ring

lemma zz_shift (n : ℕ) (z : ℕ → ℤ) (a b : ℤ) :
    zz n (fun i => a * z i + b * ((i : ℤ) + 1) ^ 2) =
      (a : ℝ) ^ 2 * zz n z + 2 * a * b * zv n z + (b : ℝ) ^ 2 * total n := by
  simp only [zz, zv, total, p, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

lemma zv_shift (n : ℕ) (z : ℕ → ℤ) (a b : ℤ) :
    zv n (fun i => a * z i + b * ((i : ℤ) + 1) ^ 2) = (a : ℝ) * zv n z + b * total n := by
  simp only [zv, total, p, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

lemma Q_shift (n : ℕ) (z : ℕ → ℤ) (a b : ℤ) :
    Q n (fun i => a * z i + b * ((i : ℤ) + 1) ^ 2) = (a : ℝ) ^ 2 * Q n z := by
  simp only [Q]
  rw [zz_shift, zv_shift]
  ring

lemma Q_int (n : ℕ) (z : ℕ → ℤ) : ∃ q : ℤ, Q n z = q :=
  ⟨(∑ i ∈ range n, (((i : ℤ) + 1) ^ 2) ^ 2) * (∑ i ∈ range n, z i ^ 2) -
      (∑ i ∈ range n, z i * ((i : ℤ) + 1) ^ 2) ^ 2, by
    simp only [Q, zz, zv, total, p]
    push_cast
    ring⟩

/-! ## Elementary estimates -/

lemma closestZero (k : ℤ) (u : ℝ) (h0 : 0 ≤ u) (hu : u ≤ 1/2) : u ^ 2 ≤ ((k : ℝ) - u) ^ 2 := by
  by_cases hk : k ≤ 0
  · have h : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h h0, sq_nonneg (k : ℝ)]
  · have h : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ k by linarith) (show 0 ≤ (k : ℝ) - 2 * u by linarith)]

lemma closestNonzero (k : ℤ) (hk : k ≠ 0) (u : ℝ) (h0 : 0 ≤ u) (hu : u ≤ 1/2) :
    (1 - u) ^ 2 ≤ ((k : ℝ) - u) ^ 2 := by
  by_cases h : k < 0
  · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ (-1 : ℤ) by omega)
    nlinarith [mul_nonneg (show 0 ≤ -(k : ℝ) - 1 by linarith)
      (show 0 ≤ -(k : ℝ) + 1 + 2 * u by linarith)]
  · have h' : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith)
      (show 0 ≤ (k : ℝ) + 1 - 2 * u by linarith)]

/-- A nearest integer: if `|m - u| ≤ 1/2` then `m` is at least as close to `u` as any `k`. -/
lemma closest (m k : ℤ) (u : ℝ) (h1 : (m : ℝ) - u ≤ 1/2) (h2 : u - m ≤ 1/2) :
    ((m : ℝ) - u) ^ 2 ≤ ((k : ℝ) - u) ^ 2 := by
  rcases lt_trichotomy k m with h | h | h
  · have hk : (k : ℝ) ≤ m - 1 := by exact_mod_cast (show k ≤ m - 1 by omega)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m - k by linarith)
      (show (0 : ℝ) ≤ 2 * u - k - m by linarith)]
  · rw [h]
  · have hk : (m : ℝ) + 1 ≤ k := by exact_mod_cast (show m + 1 ≤ k by omega)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ k - m by linarith)
      (show (0 : ℝ) ≤ k + m - 2 * u by linarith)]

lemma p_monotone : Monotone p := by
  intro i j hij
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  simp only [p]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma p_pos (i : ℕ) : 0 < p i := by
  simp only [p]
  positivity

lemma p_pred {n : ℕ} (hn : 1 ≤ n) : p (n-1) = (n : ℝ) ^ 2 := by
  simp only [p]
  rw [Nat.cast_sub hn]
  push_cast
  ring

lemma total_pos {n : ℕ} (hn : 0 < n) : 0 < total n := by
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  exact ⟨0, mem_range.mpr hn, sq_pos_of_pos (p_pos 0)⟩

lemma total_succ (n : ℕ) : total (n+1) = total n + p n ^ 2 := Finset.sum_range_succ _ _

lemma total_split {n : ℕ} (hn : 1 ≤ n) : total n = total (n-1) + p (n-1) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact total_succ m

lemma alg2 (T A B : ℝ) (hT : 0 < T) (h : T = A + B) : 1 - B / T = A / T := by
  field_simp
  linarith

lemma threshold_eq {n : ℕ} (hn : 1 ≤ n) : threshold n = total (n-1) / total n :=
  alg2 _ _ _ (total_pos (by omega)) (total_split hn)

lemma lowM_le_threshold {n : ℕ} (hn : 1 ≤ n) (M : ℝ) (hM : M ≤ total (n-1)) :
    lowM n M ≤ threshold n := by
  rw [threshold_eq hn]
  exact div_le_div_of_nonneg_right (by linarith) (total_pos (by omega)).le

lemma threshold_le_one {n : ℕ} (hn : 1 ≤ n) : threshold n ≤ 1 :=
  sub_le_self _ (div_nonneg (sq_nonneg _) (total_pos (by omega)).le)

lemma endpoint {n : ℕ} (hn : 0 < n) (x : ℕ → ℤ) (hx : ∃ j < n, x j ≠ 0)
    (t : ℝ) (ht : 0 ≤ t) (hnear : t * p (n-1) ≤ 1/2) : threshold n ≤ err n x t := by
  obtain ⟨j, hj, hx⟩ := hx
  have hS := total_pos hn
  have hp (i : ℕ) (hi : i < n) : t * p i ≤ t * p (n-1) :=
    mul_le_mul_of_nonneg_left (p_monotone (by omega)) ht
  have hsum := Finset.sum_le_sum (s := range n)
    (f := fun i => (t * p i) ^ 2 + if i = j then (1 - 2 * t * p (n-1)) else 0)
    (g := fun i => ((x i : ℝ) - t * p i) ^ 2) (by
      intro i hi
      have h1 := hp i (mem_range.mp hi)
      have h2 := mul_nonneg ht (p_pos i).le
      by_cases h : i = j
      · subst i
        simp only [if_true]
        nlinarith [closestNonzero (x j) hx _ h2 (h1.trans hnear)]
      · simp only [if_neg h, add_zero]
        exact closestZero _ _ h2 (h1.trans hnear))
  simp only [Finset.sum_add_distrib, mul_pow, ← Finset.mul_sum,
    Finset.sum_ite_eq', mem_range.mpr hj, if_true] at hsum
  change 1 - _ / total n ≤ _
  apply le_trans _ hsum
  change 1 - _ / total n ≤ t ^ 2 * total n + (1 - 2 * t * p (n-1))
  field_simp [hS.ne']
  nlinarith [sq_nonneg (t * total n - p (n-1))]

/-- Sixteen squares `(i+1)² ∈ (y/2, y]`, each at distance at least `1/4` after scaling by `t`. -/
lemma window {n : ℕ} (x : ℕ → ℤ) (t y : ℝ) (ht : 0 < t) (hty : t * y = 1/2)
    (hy : 3364 ≤ y) (hyn : y < (n : ℝ) ^ 2) : 1 ≤ err n x t := by
  set s := Real.sqrt y with hs
  have hy0 : 0 ≤ y := by linarith
  have hss : s ^ 2 = y := Real.sq_sqrt hy0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg y
  have hs58 : 58 ≤ s := by
    rw [hs, show (58 : ℝ) = Real.sqrt (58 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsn : s < n := by
    have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  set K := ⌊s⌋₊ with hK
  have hKle : (K : ℝ) ≤ s := Nat.floor_le hs0
  have hKgt : s < K + 1 := Nat.lt_floor_add_one s
  have hK58 : 58 ≤ K := Nat.le_floor (by exact_mod_cast hs58)
  have hKn : K < n := by exact_mod_cast hKle.trans_lt hsn
  have hsub : Ico (K-16) K ⊆ range n := fun i hi =>
    mem_range.mpr (by have := (mem_Ico.mp hi).2; omega)
  have e : t * (y / 2) = 1/4 := by linear_combination hty / 2
  have hsum := Finset.sum_le_sum (s := Ico (K-16) K) (f := fun _ => (1:ℝ)/16)
    (g := fun i => ((x i : ℝ) - t * p i) ^ 2) (by
      intro i hi
      obtain ⟨h1, h2⟩ := mem_Ico.mp hi
      have h3 : ((K - 16 : ℕ) : ℝ) ≤ i := by exact_mod_cast h1
      have h4 : ((K - 16 : ℕ) : ℝ) = (K : ℝ) - 16 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have h2' : (i : ℝ) + 1 ≤ K := by exact_mod_cast (show i + 1 ≤ K by omega)
      have hlo1 : s - 16 < (i : ℝ) + 1 := by linarith
      have hq : y / 2 ≤ (s - 16) ^ 2 := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ s - 58 by linarith)
          (show (0 : ℝ) ≤ s / 2 - 3 by linarith)]
      have lo : y / 2 < p i := by
        simp only [p]
        nlinarith [mul_lt_mul'' hlo1 hlo1 (by linarith) (by linarith)]
      have up : p i ≤ y := by
        simp only [p]
        rw [← hss]
        exact pow_le_pow_left₀ (by positivity) (h2'.trans hKle) 2
      have lo' := mul_lt_mul_of_pos_left lo ht
      have up' := mul_le_mul_of_nonneg_left up ht.le
      have h0 : 1/4 ≤ t * p i := by linarith
      calc (1:ℝ)/16 ≤ (t * p i) ^ 2 := by nlinarith
           _ ≤ _ := closestZero _ _ (by linarith) (by linarith))
  have hcard : (Ico (K-16) K).card = 16 := by rw [Nat.card_Ico]; omega
  rw [sum_const, hcard] at hsum
  have hbig := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => ((x i : ℝ) - t * p i) ^ 2)
    hsub (fun _ _ _ => sq_nonneg _)
  change 1 ≤ ∑ i ∈ range n, _
  norm_num at hsum
  linarith

/-! ## From the half-range bound to the quadratic form -/

lemma fromHalf {n : ℕ} (hn : 1 ≤ n) (M : ℝ)
    (half : ∀ z : ℕ → ℤ, (∃ j < n, z j ≠ 0) → ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → lowM n M ≤ err n z t)
    (w : ℕ → ℤ) (hw : ∃ j < n, w j ≠ 0) (h0 : 0 ≤ zv n w) (h1 : 2 * zv n w ≤ total n) :
    M - 1/2 ≤ Q n w := by
  have hS := total_pos (show 0 < n by omega)
  have hb := half w hw (zv n w / total n) (div_nonneg h0 hS.le)
    (by rw [div_le_iff₀ hS]; linarith)
  have he := err_Q n w (zv n w / total n)
  rw [div_mul_cancel₀ _ hS.ne', sub_self] at he
  have hl : total n * lowM n M = M - 1/2 := by
    simp only [lowM]
    field_simp
  have := mul_le_mul_of_nonneg_left hb hS.le
  nlinarith

lemma Qbound {n : ℕ} (hn : 1 ≤ n) (M : ℤ)
    (half : ∀ z : ℕ → ℤ, (∃ j < n, z j ≠ 0) → ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 →
      lowM n M ≤ err n z t)
    (z : ℕ → ℤ) (hz : ∀ m : ℤ, ∃ i < n, z i ≠ m * ((i : ℤ) + 1) ^ 2) :
    (M : ℝ) ≤ Q n z := by
  have hS := total_pos (show 0 < n by omega)
  set k : ℤ := ⌊zv n z / total n⌋ with hk
  have hk1 : (k : ℝ) ≤ zv n z / total n := Int.floor_le _
  have hk2 : zv n z / total n < k + 1 := Int.lt_floor_add_one _
  have hk1' : (k : ℝ) * total n ≤ zv n z := (le_div_iff₀ hS).mp hk1
  have hk2' : zv n z < (k + 1) * total n := (div_lt_iff₀ hS).mp hk2
  have hreal : (M : ℝ) - 1/2 ≤ Q n z := by
    by_cases hc : 2 * (zv n z - k * total n) ≤ total n
    · have hQ := Q_shift n z 1 (-k)
      have hv := zv_shift n z 1 (-k)
      push_cast at hQ hv
      rw [one_pow, one_mul] at hQ
      rw [← hQ]
      apply fromHalf hn _ half
      · obtain ⟨i, hi, hne⟩ := hz k
        exact ⟨i, hi, by intro h; apply hne; linarith⟩
      · rw [hv]; linarith
      · rw [hv]; linarith
    · have hQ := Q_shift n z (-1) (k + 1)
      have hv := zv_shift n z (-1) (k + 1)
      push_cast at hQ hv
      rw [neg_one_sq, one_mul] at hQ
      rw [← hQ]
      apply fromHalf hn _ half
      · obtain ⟨i, hi, hne⟩ := hz (k + 1)
        exact ⟨i, hi, by intro h; apply hne; linarith⟩
      · rw [hv]; linarith
      · rw [hv]; linarith
  obtain ⟨q, hq⟩ := Q_int n z
  rw [hq] at hreal ⊢
  have : M ≤ q := by
    by_contra! h
    have h' : (q : ℝ) ≤ M - 1 := by exact_mod_cast (show q ≤ M - 1 by omega)
    linarith
  exact_mod_cast this

lemma full {n : ℕ} (hn : 1 ≤ n) (M : ℤ) (hM : (M : ℝ) ≤ total n)
    (half : ∀ z : ℕ → ℤ, (∃ j < n, z j ≠ 0) → ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 →
      lowM n M ≤ err n z t)
    (z : ℕ → ℤ) (hz0 : ∃ i < n, z i ≠ 0) (hzv : ∃ i < n, (z i : ℝ) ≠ p i)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (M : ℝ) / total n ≤ err n z t := by
  have hS := total_pos (show 0 < n by omega)
  by_cases hpar : ∀ m : ℤ, ∃ i < n, z i ≠ m * ((i : ℤ) + 1) ^ 2
  · have hQ := Qbound hn M half z hpar
    have he := err_Q n z t
    rw [div_le_iff₀ hS]
    nlinarith [sq_nonneg (t * total n - zv n z)]
  · push Not at hpar
    obtain ⟨m, hm⟩ := hpar
    have hm0 : m ≠ 0 := by
      rintro rfl
      obtain ⟨i, hi, hne⟩ := hz0
      exact hne (by simpa using hm i hi)
    have hm1 : m ≠ 1 := by
      rintro rfl
      obtain ⟨i, hi, hne⟩ := hzv
      apply hne
      rw [hm i hi]
      push_cast
      ring
    have herr : err n z t = ((m : ℝ) - t) ^ 2 * total n := by
      simp only [err, total, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [hm i (mem_range.mp hi)]
      push_cast
      ring
    have hge : 1 ≤ ((m : ℝ) - t) ^ 2 := by
      rcases lt_or_gt_of_ne hm0 with h | h
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        nlinarith
      · have : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
        nlinarith
    have hT1 : 1 ≤ total n := by
      have h0 : p 0 ^ 2 = 1 := by simp [p]
      have := Finset.single_le_sum (f := fun i => p i ^ 2) (fun _ _ => sq_nonneg _)
        (mem_range.mpr (show 0 < n by omega))
      simp only [h0] at this
      exact this
    rw [herr, div_le_iff₀ hS]
    have h1 : total n ≤ ((m : ℝ) - t) ^ 2 * total n := by nlinarith
    have h2 : ((m : ℝ) - t) ^ 2 * total n ≤ ((m : ℝ) - t) ^ 2 * total n * total n :=
      le_mul_of_one_le_right (by positivity) hT1
    linarith

/-! ## The segment and the bridge to `d` -/

theorem brDist {n : ℕ} (z : ℕ → ℤ) (t : ℝ) :
    dist (pt fun i : Fin n => z i) (t • v n) ^ 2 = err n z t := by
  unfold err
  rw [EuclideanSpace.dist_sq_eq, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  change dist (z i : ℝ) (t * p i) ^ 2 = _
  rw [Real.dist_eq, sq_abs]

theorem brSeg (n : ℕ) : segment ℝ 0 (v n) =
    (fun t : ℝ => t • v n) '' Set.Icc (0:ℝ) 1 := by simp [segment_eq_image]

theorem brLower {n : ℕ} (A : ℝ)
    (hfull : ∀ (z : ℕ → ℤ), (∃ i < n, z i ≠ 0) → (∃ i < n, (z i : ℝ) ≠ p i) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → A ≤ err n z t)
    (x : Fin n → ℤ) (hx : pt x ≠ 0) (hv : pt x ≠ v n) :
    A ≤ Metric.infDist (pt x) (segment ℝ 0 (v n)) ^ 2 := by
  classical
  let z : ℕ → ℤ := fun i => if hi : i < n then x ⟨i, hi⟩ else 0
  have hz (i : Fin n) : z i = x i := dif_pos i.isLt
  have hcomp : IsCompact (segment ℝ 0 (v n)) := by
    rw [brSeg]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨y, hy, he⟩ := hcomp.exists_infDist_eq_dist ⟨0, left_mem_segment ..⟩ (pt x)
  rw [brSeg] at hy
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hy
  rw [he, show x = (fun i : Fin n => z i) from funext (fun i => (hz i).symm), brDist]
  apply hfull z _ _ t ht0 ht1
  · by_contra! ha
    apply hx
    ext i
    change (x i : ℝ) = 0
    rw [← hz i, ha i i.isLt, Int.cast_zero]
  · by_contra! ha
    apply hv
    ext i
    change (x i : ℝ) = p i
    rw [← hz i]
    exact ha i i.isLt

theorem bridgeGen (n : ℕ) (M : ℝ) (x : ℕ → ℤ) (hx0 : ∃ i < n, x i ≠ 0)
    (hxv : ∃ i < n, (x i : ℝ) ≠ p i) (h0 : 0 ≤ zv n x) (h1 : zv n x ≤ total n)
    (hQ : Q n x = M) (hS : 0 < total n)
    (hfull : ∀ (z : ℕ → ℤ), (∃ i < n, z i ≠ 0) → (∃ i < n, (z i : ℝ) ≠ p i) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → M / total n ≤ err n z t) :
    d n * ‖v n‖ ^ 2 = M := by
  classical
  let X : Fin n → ℤ := fun i => x i
  have hX0 : pt X ≠ 0 := by
    obtain ⟨i, hi, hne⟩ := hx0
    intro e
    have h := congrArg (fun a : EuclideanSpace ℝ (Fin n) => a ⟨i, hi⟩) e
    change (x i : ℝ) = 0 at h
    exact hne (by exact_mod_cast h)
  have hXv : pt X ≠ v n := by
    obtain ⟨i, hi, hne⟩ := hxv
    intro e
    have h := congrArg (fun a : EuclideanSpace ℝ (Fin n) => a ⟨i, hi⟩) e
    change (x i : ℝ) = p i at h
    exact hne h
  let t := zv n x / total n
  have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg h0 hS.le, (div_le_one hS).mpr h1⟩
  let r := Metric.infDist (pt X) (segment ℝ 0 (v n)) ^ 2
  have hmin : d n = M / total n := by
    apply le_antisymm
    · calc
        d n ≤ r := by
          unfold d
          refine csInf_le ?_ ?_
          swap
          · exact ⟨X, hX0, hXv, rfl⟩
          exact ⟨0, by rintro _ ⟨u, _, _, rfl⟩; exact sq_nonneg _⟩
        _ ≤ dist (pt X) (t • v n) ^ 2 := by
          apply pow_le_pow_left₀ Metric.infDist_nonneg _
          apply Metric.infDist_le_dist_of_mem
          rw [brSeg]
          exact ⟨t, ht, rfl⟩
        _ = err n x t := brDist x t
        _ = M / total n := by
          have he := err_Q n x t
          dsimp only [t] at he
          rw [div_mul_cancel₀ _ hS.ne', sub_self, hQ] at he
          rw [eq_div_iff hS.ne']
          linarith
    · unfold d
      refine le_csInf ?_ ?_
      · exact ⟨r, X, hX0, hXv, rfl⟩
      rintro _ ⟨u, hu0, hu1, rfl⟩
      exact brLower _ hfull u hu0 hu1
  have hnrm : ‖v n‖ ^ 2 = total n := by
    rw [EuclideanSpace.real_norm_sq_eq]
    dsimp only [total]
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hmin, hnrm]
  field_simp

end OMA.S_oeis_a060454.Pf

/-! ## Finite interval certificates -/

namespace OMA.S_oeis_a060454.Cert

open OMA.S_oeis_a060454.Pf

def pn (i : ℕ) : ℕ := (i + 1) ^ 2

def SN (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, pn i ^ 2

abbrev D : ℕ := 1099511627776

/-- Lower bound on the scaled distance to any multiple of `D`, on `[l*p, r*p]`. -/
def gap (l r p : ℕ) : ℕ :=
  min ((l*p) % D) (((l*p)/D + 1)*D - r*p)

theorem gap_sq (l r p : ℕ) (x : ℤ) (t : ℝ)
    (hl : (l : ℝ) ≤ D*t) (hr : D*t ≤ (r : ℝ)) :
    (gap l r p : ℝ)^2 ≤ (D : ℝ)^2 * ((x : ℝ)-t*p)^2 := by
  let q := l*p/D
  have decomp : (l*p)%D + D*q = l*p := Nat.mod_add_div _ _
  have h0 : (0 : ℝ) ≤ gap l r p := by positivity
  have hp : (0 : ℝ) ≤ p := by positivity
  by_cases hx : x ≤ (q : ℤ)
  · have hq : (x : ℝ) ≤ (q : ℝ) := by exact_mod_cast hx
    have hb : gap l r p ≤ (l*p)%D := min_le_left _ _
    have hn : gap l r p + D*q ≤ l*p := by omega
    have hb' : (gap l r p : ℝ) + D*(q : ℝ) ≤ (l : ℝ)*p := by exact_mod_cast hn
    have hz : (gap l r p : ℝ) ≤ (D : ℝ)*(t*p - x) := by
      nlinarith only [hb', mul_le_mul_of_nonneg_right hl hp, hq]
    nlinarith only [sq_le_sq' (by linarith : -((D : ℝ)*(t*p - x)) ≤ gap l r p) hz]
  · have hqi : (q : ℤ)+1 ≤ x := by omega
    have hq : (q : ℝ)+1 ≤ (x : ℝ) := by exact_mod_cast hqi
    by_cases h : r*p ≤ (q+1)*D
    · have hb : gap l r p ≤ (q+1)*D-r*p := min_le_right _ _
      have hn : gap l r p + r*p ≤ (q+1)*D := by omega
      have hb' : (gap l r p : ℝ) + (r : ℝ)*p ≤ ((q : ℝ)+1)*D := by exact_mod_cast hn
      have hz : (gap l r p : ℝ) ≤ (D : ℝ)*(x-t*p) := by
        nlinarith only [hb', mul_le_mul_of_nonneg_right hr hp, hq]
      nlinarith only [sq_le_sq' (by linarith : -((D : ℝ)*(x-t*p)) ≤ gap l r p) hz]
    · have hz : gap l r p = 0 := by
        exact le_antisymm ((min_le_right _ _).trans
          (Nat.sub_eq_zero_of_le (le_of_not_ge h)).le) (Nat.zero_le _)
      rw [hz]; norm_num; positivity

def score (l r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => score l r n + gap l r (pn n) ^ 2

/-- The nearest integer to `l*p/D`. -/
def rd (l p : ℕ) : ℕ := (2 * l * p + D) / (2 * D)

/-- The rounding of `t*p` is `rd l p` for all `t` in the cell. -/
def okc (l r p : ℕ) : Bool :=
  decide (2 * rd l p * D ≤ 2 * l * p + D) && decide (2 * r * p ≤ (2 * rd l p + 1) * D)

def allOk (l r : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => allOk l r n && okc l r (pn n)

def sumR2 (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumR2 l n + rd l (pn n) ^ 2

def sumRP (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumRP l n + rd l (pn n) * pn n

/-- Constant rounding on the cell, with form value at least `M`. -/
def rndOK (n M l r : ℕ) : Bool :=
  allOk l r n && decide (M + sumRP l n ^ 2 ≤ SN n * sumR2 l n)

/-- Bounded-depth bisection: each accepted leaf proves its bound on the whole cell. -/
def cover (n k M : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | h+1, l, r => if k ≤ score l r n ∨ rndOK n M l r = true then true else
      cover n k M h l ((l+r)/2) && cover n k M h ((l+r)/2) r

theorem pn_cast (i : ℕ) : ((pn i : ℕ) : ℝ) = p i := by
  simp only [pn, p]
  push_cast
  ring

theorem SN_eq (n : ℕ) : (SN n : ℝ) = total n := by
  simp only [SN, total, Nat.cast_sum, Nat.cast_pow, pn_cast]

theorem score_le (n l r : ℕ) (x : ℕ → ℤ) (t : ℝ)
    (hl : (l : ℝ) ≤ D*t) (hr : D*t ≤ (r : ℝ)) :
    (score l r n : ℝ) ≤ (D : ℝ)^2 * err n x t := by
  induction n with
  | zero => simp [score, err]
  | succ n ih =>
    have hg := gap_sq l r (pn n) (x n) t hl hr
    rw [pn_cast] at hg
    rw [score, Nat.cast_add, Nat.cast_pow, err, Finset.sum_range_succ, mul_add]
    exact add_le_add ih hg

theorem allOk_spec (l r : ℕ) : ∀ n, allOk l r n = true → ∀ i < n, okc l r (pn i) = true := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    rw [allOk, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih h.1 i hi
    · rw [hi]; exact h.2

theorem sumR2_eq (l n : ℕ) : (sumR2 l n : ℝ) = zz n (fun i => (rd l (pn i) : ℤ)) := by
  induction n with
  | zero => simp [sumR2, zz]
  | succ n ih =>
    rw [sumR2, Nat.cast_add, ih, zz, zz, Finset.sum_range_succ]
    push_cast
    ring

theorem sumRP_eq (l n : ℕ) : (sumRP l n : ℝ) = zv n (fun i => (rd l (pn i) : ℤ)) := by
  induction n with
  | zero => simp [sumRP, zv]
  | succ n ih =>
    rw [sumRP, Nat.cast_add, ih, zv, zv, Finset.sum_range_succ, Nat.cast_mul, pn_cast]
    push_cast
    ring

theorem rnd_sound (n M l r : ℕ) (x : ℕ → ℤ) (t : ℝ) (hc : rndOK n M l r = true)
    (hl : (l : ℝ) ≤ D*t) (hr : D*t ≤ (r : ℝ)) : (M : ℝ) ≤ total n * err n x t := by
  rw [rndOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨ha, hq⟩ := hc
  let ρ : ℕ → ℤ := fun i => (rd l (pn i) : ℤ)
  have hD : (0:ℝ) < D := by norm_num [D]
  have hle : err n ρ t ≤ err n x t := by
    apply Finset.sum_le_sum
    intro i hi
    have hok := allOk_spec l r n ha i (Finset.mem_range.mp hi)
    rw [okc, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hok
    obtain ⟨h1, h2⟩ := hok
    have h1' : 2 * (rd l (pn i) : ℝ) * D ≤ 2 * l * (pn i : ℝ) + D := by exact_mod_cast h1
    have h2' : 2 * (r : ℝ) * (pn i : ℝ) ≤ (2 * (rd l (pn i) : ℝ) + 1) * D := by
      exact_mod_cast h2
    have hp0 : (0:ℝ) ≤ (pn i : ℝ) := Nat.cast_nonneg _
    have hlp := mul_le_mul_of_nonneg_right hl hp0
    have hrp := mul_le_mul_of_nonneg_right hr hp0
    rw [pn_cast] at h1' h2' hp0 hlp hrp
    have hρ : ((ρ i : ℤ) : ℝ) = (rd l (pn i) : ℝ) := by simp [ρ]
    apply closest
    · rw [hρ]
      by_contra! h
      nlinarith [mul_lt_mul_of_pos_right h hD]
    · rw [hρ]
      by_contra! h
      nlinarith [mul_lt_mul_of_pos_right h hD]
  have hQ : (M : ℝ) ≤ Q n ρ := by
    have hq' : (M : ℝ) + (sumRP l n : ℝ) ^ 2 ≤ (SN n : ℝ) * (sumR2 l n : ℝ) := by
      exact_mod_cast hq
    rw [SN_eq, sumR2_eq, sumRP_eq] at hq'
    simp only [Q]
    linarith
  have he := err_Q n ρ t
  have hT : 0 ≤ total n := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith [sq_nonneg (t * total n - zv n ρ), mul_le_mul_of_nonneg_left hle hT]

theorem cover_sound (n k M h l r : ℕ) (x : ℕ → ℤ) (t : ℝ)
    (hc : cover n k M h l r = true) (hl : (l : ℝ) ≤ D*t) (hr : D*t ≤ (r : ℝ)) :
    (k : ℝ) ≤ (D : ℝ)^2 * err n x t ∨ (M : ℝ) ≤ total n * err n x t := by
  induction h generalizing l r with
  | zero => simp [cover] at hc
  | succ h ih =>
    rw [cover] at hc
    split at hc
    · rename_i hk
      rcases hk with hk | hk
      · exact Or.inl ((Nat.cast_le.mpr hk).trans (score_le n l r x t hl hr))
      · exact Or.inr (rnd_sound n M l r x t hk hl hr)
    · rw [Bool.and_eq_true] at hc
      rcases le_total (D*t) (((l+r)/2 : ℕ) : ℝ) with hh | hh
      · exact ih _ _ hc.1 hl hh
      · exact ih _ _ hc.2 hh hr

def leftEnd (n : ℕ) : ℕ := D / (2 * n ^ 2)

def req (n M : ℕ) : ℕ := D^2 * (2 * M - 1) / (2 * SN n) + 1

theorem scaled_lo (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (hl : 1 / (2 * p (n-1)) ≤ t) :
    (leftEnd n : ℝ) ≤ D*t := by
  rw [p_pred hn] at hl
  have hpn : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : (leftEnd n : ℝ) * (2 * (n : ℝ) ^ 2) ≤ D := by
    exact_mod_cast Nat.div_mul_le_self D (2 * n ^ 2)
  have hz := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n ^ 2)).mpr hu
  calc
    (leftEnd n : ℝ) ≤ D / (2 * n ^ 2) := hz
    _ = D * (1 / (2 * n ^ 2)) := by ring
    _ ≤ D*t := mul_le_mul_of_nonneg_left hl (by positivity)

theorem cert_apply (n M k h : ℕ) (hn : 1 ≤ n) (hc : cover n k M h (leftEnd n) (D/2) = true)
    (hk : D^2 * (2 * M) ≤ k * (2 * SN n) + D^2)
    (x : ℕ → ℤ) (t : ℝ) (hl : 1 / (2 * p (n-1)) ≤ t) (hr : t ≤ 1/2) :
    lowM n M ≤ err n x t := by
  have hS := total_pos (show 0 < n by omega)
  have hD : (0:ℝ) < (D:ℝ)^2 := by positivity
  have hk' : (D:ℝ)^2 * (2 * M) ≤ k * (2 * total n) + (D:ℝ)^2 := by
    rw [← SN_eq]; exact_mod_cast hk
  simp only [lowM]
  rw [div_le_iff₀ hS]
  rcases cover_sound _ _ _ _ _ _ x t hc (scaled_lo n hn t hl) (by norm_num [D]; linarith)
    with h | h
  · have h2 : (D:ℝ)^2 * (2 * M - 1) ≤ (D:ℝ)^2 * (2 * (err n x t * total n)) := by
      nlinarith [mul_le_mul_of_nonneg_right h (le_of_lt hS)]
    have := le_of_mul_le_mul_left h2 hD
    linarith
  · nlinarith

end OMA.S_oeis_a060454.Cert

/-! ## The two clauses -/

namespace OMA.S_oeis_a060454.Main

open OMA.S_oeis_a060454.Pf OMA.S_oeis_a060454.Cert Finset

def M1 (n : ℕ) : ℕ := (A060452 n).toNat

def Mt (n : ℕ) : ℤ := ∑ i ∈ range (n-1), (((i : ℤ) + 1) ^ 2) ^ 2

set_option maxHeartbeats 0 in
theorem cert1 (n : ℕ) (hn : 2 ≤ n) (hm : n ≤ 37) :
    cover n (req n (M1 n)) (M1 n) 48 (leftEnd n) (D/2) = true ∧
    D^2 * (2 * M1 n) ≤ req n (M1 n) * (2 * SN n) + D^2 ∧
    ((M1 n : ℕ) : ℤ) = A060452 n ∧ A060452 n ≤ Mt n := by
  interval_cases n <;> decide +kernel

set_option maxHeartbeats 0 in
theorem cert2 (n : ℕ) (hn : 38 ≤ n) (hm : n ≤ 57) :
    cover n (req n (SN (n-1))) (SN (n-1)) 48 (leftEnd n) (D/2) = true ∧
    D^2 * (2 * SN (n-1)) ≤ req n (SN (n-1)) * (2 * SN n) + D^2 := by
  interval_cases n <;> decide +kernel

set_option maxHeartbeats 0 in
theorem cert58 : cover 58 (D^2) (SN 58) 48 (D/6728) (D/2) = true := by
  decide +kernel

theorem Mt_cast (n : ℕ) : (Mt n : ℝ) = total (n-1) := by
  simp only [Mt, total, p]
  push_cast
  rfl

theorem SN_pred_cast (n : ℕ) : ((SN (n-1) : ℕ) : ℝ) = (Mt n : ℝ) := by
  rw [SN_eq, Mt_cast]

theorem compact58 (x : ℕ → ℤ) (t : ℝ) (hl : 1/6728 ≤ t) (hr : t ≤ 1/2) : 1 ≤ err 58 x t := by
  have hS := total_pos (show 0 < 58 by norm_num)
  have h := cover_sound _ _ _ _ _ _ x t cert58
    (by norm_num [D]; linarith)
    (by norm_num [D]; linarith)
  rw [SN_eq] at h
  have hD : (0 : ℝ) < (D : ℝ)^2 := by positivity
  rcases h with h | h
  · push_cast at h
    nlinarith
  · nlinarith

lemma half1 {n : ℕ} (hn : 2 ≤ n) (hm : n ≤ 37) (z : ℕ → ℤ) (hz : ∃ j < n, z j ≠ 0) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) : lowM n (A060452 n) ≤ err n z t := by
  obtain ⟨hc, hk, hM, hle⟩ := cert1 n hn hm
  have hle' : (A060452 n : ℝ) ≤ total (n-1) := by
    rw [← Mt_cast]; exact_mod_cast hle
  by_cases hnear : t * p (n-1) ≤ 1/2
  · exact (lowM_le_threshold (by omega) _ hle').trans (endpoint (by omega) z hz t ht hnear)
  have hp := p_pos (n-1)
  have h := cert_apply n (M1 n) _ 48 (by omega) hc hk z t (by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith) ht'
  rwa [show ((M1 n : ℕ) : ℝ) = (A060452 n : ℝ) by exact_mod_cast hM] at h

lemma half2 {n : ℕ} (hn : 38 ≤ n) (z : ℕ → ℤ) (hz : ∃ j < n, z j ≠ 0) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) : lowM n (Mt n) ≤ err n z t := by
  have hn' : 0 < n := by omega
  have hS := total_pos hn'
  have hlow : lowM n (Mt n) ≤ threshold n :=
    lowM_le_threshold (by omega) _ (by rw [Mt_cast])
  by_cases hnear : t * p (n-1) ≤ 1/2
  · exact hlow.trans (endpoint hn' z hz t ht hnear)
  have hfar := lt_of_not_ge hnear
  have hp := p_pos (n-1)
  have htpos : 0 < t := by
    by_contra! h
    have := le_antisymm h ht
    subst t
    norm_num at hfar
  by_cases hsmall : n < 58
  · obtain ⟨hc, hk⟩ := cert2 n hn (by omega)
    have h := cert_apply n (SN (n-1)) _ 48 (by omega) hc hk z t (by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith) ht'
    rwa [SN_pred_cast] at h
  have hth : lowM n (Mt n) ≤ 1 := hlow.trans (threshold_le_one (by omega))
  apply hth.trans
  let y : ℝ := 1 / (2 * t)
  have hty : t * y = 1/2 := by dsimp [y]; field_simp
  by_cases hy : 3364 ≤ y
  · apply window z t y htpos hty hy
    rw [p_pred (by omega)] at hfar
    by_contra! h
    have := mul_le_mul_of_nonneg_left h ht
    linarith
  · have hl : 1/6728 ≤ t := by
      have : 1 / (2 * t) < 3364 := lt_of_not_ge hy
      have hb := (div_lt_iff₀ (show 0 < 2 * t by positivity)).mp this
      linarith
    apply (compact58 z t hl ht').trans
    apply Finset.sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    exact fun _ _ _ => sq_nonneg _

lemma sum_Icc_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Icc 1 n, f k = ∑ i ∈ range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

theorem part1 (n : ℕ) (hn : 2 ≤ n) (hm : n ≤ 37) :
    d n * ‖v n‖ ^ 2 = (A060452 n : ℝ) := by
  obtain ⟨_, _, _, hle⟩ := cert1 n hn hm
  have hS := total_pos (show 0 < n by omega)
  have hle' : (A060452 n : ℝ) ≤ total (n-1) := by
    rw [← Mt_cast]; exact_mod_cast hle
  have hM : (A060452 n : ℝ) ≤ total n := by
    rw [total_split (by omega : 1 ≤ n)]; nlinarith [sq_nonneg (p (n-1))]
  let x : ℕ → ℤ := fun i => ((i : ℤ) + 1) ^ 2 / 4
  have e1 : ∑ k ∈ Icc 1 n, (k : ℤ) ^ 4 = ∑ i ∈ range n, (((i : ℤ) + 1) ^ 2) ^ 2 := by
    rw [sum_Icc_one]
    exact sum_congr rfl (fun i _ => by push_cast; ring)
  have e2 : ∑ k ∈ Icc 1 n, ((k ^ 2 / 4 : ℕ) : ℤ) ^ 2 = ∑ i ∈ range n, x i ^ 2 := by
    rw [sum_Icc_one]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [x]
    push_cast
    ring
  have e3 : ∑ k ∈ Icc 1 n, (k : ℤ) ^ 2 * ((k ^ 2 / 4 : ℕ) : ℤ) =
      ∑ i ∈ range n, x i * ((i : ℤ) + 1) ^ 2 := by
    rw [sum_Icc_one]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [x]
    push_cast
    ring
  have hA : A060452 n = (∑ i ∈ range n, (((i : ℤ) + 1) ^ 2) ^ 2) * (∑ i ∈ range n, x i ^ 2) -
      (∑ i ∈ range n, x i * ((i : ℤ) + 1) ^ 2) ^ 2 := by
    rw [A060452, e1, e2, e3]
  have hQ : Q n x = (A060452 n : ℝ) := by
    rw [hA]
    simp only [Q, zz, zv, total, p]
    push_cast
    ring
  have hx0 : ∀ i, (0:ℝ) ≤ (x i : ℝ) := fun i => by
    have : 0 ≤ x i := Int.ediv_nonneg (by positivity) (by norm_num)
    exact_mod_cast this
  have hx1 : ∀ i, (x i : ℝ) ≤ p i := fun i => by
    have : x i ≤ ((i : ℤ) + 1) ^ 2 := Int.ediv_le_self _ (by positivity)
    have h' : ((x i : ℤ) : ℝ) ≤ ((((i : ℤ) + 1) ^ 2 : ℤ) : ℝ) := by exact_mod_cast this
    simpa [p] using h'
  apply bridgeGen n _ x _ _ _ _ hQ hS (fun z hz0 hzv t ht0 ht1 =>
    full (by omega) _ hM (fun w hw s hs0 hs1 => half1 hn hm w hw s hs0 hs1)
      z hz0 hzv t ht0 ht1)
  · exact ⟨1, by omega, by norm_num [x]⟩
  · exact ⟨0, by omega, by norm_num [x, p]⟩
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hx0 i) (p_pos i).le)
  · apply Finset.sum_le_sum
    intro i _
    have := mul_le_mul_of_nonneg_right (hx1 i) (p_pos i).le
    simpa [sq] using this

theorem part2 (n : ℕ) (hn : 38 ≤ n) :
    d n * ‖v n‖ ^ 2 = ∑ k ∈ Finset.range n, (k : ℝ) ^ 4 := by
  have hS := total_pos (show 0 < n by omega)
  have hsplit := total_split (show 1 ≤ n by omega)
  have hM : (Mt n : ℝ) ≤ total n := by
    rw [Mt_cast, hsplit]; nlinarith [sq_nonneg (p (n-1))]
  let x : ℕ → ℤ := fun i => if i = n - 1 then 1 else 0
  have hzz : zz n x = 1 := by
    simp only [zz, x]
    rw [Finset.sum_eq_single (n-1)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  have hzv : zv n x = p (n-1) := by
    simp only [zv, x]
    rw [Finset.sum_eq_single (n-1)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  have hQ : Q n x = (Mt n : ℝ) := by
    simp only [Q]
    rw [hzz, hzv, Mt_cast, hsplit]
    ring
  have hpn := p_pred (show 1 ≤ n by omega)
  have hres := bridgeGen n _ x ⟨n-1, by omega, by simp [x]⟩
    ⟨n-1, by omega, by
      simp only [x, if_pos rfl, Int.cast_one, hpn]
      have : (38 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith⟩
    (by rw [hzv]; exact (p_pos _).le)
    (by
      have hp1 : 1 ≤ p (n-1) := by
        rw [hpn]
        have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith
      have ht0 : 0 ≤ total (n-1) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      rw [hzv, hsplit]
      nlinarith [mul_nonneg (show 0 ≤ p (n-1) by linarith) (show 0 ≤ p (n-1) - 1 by linarith)])
    hQ hS (fun z hz0 hzv t ht0 ht1 =>
      full (by omega) _ hM (fun w hw s hs0 hs1 => half2 hn w hw s hs0 hs1)
        z hz0 hzv t ht0 ht1)
  rw [hres, Mt_cast]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [Finset.sum_range_succ']
  simp only [total, p, Nat.succ_sub_one]
  push_cast
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end OMA.S_oeis_a060454.Main

theorem OMA.solution : type_of% @OMA.S_oeis_a060454.main :=
  ⟨OMA.S_oeis_a060454.Main.part1, OMA.S_oeis_a060454.Main.part2⟩

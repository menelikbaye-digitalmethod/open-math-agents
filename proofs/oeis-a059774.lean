import OMAStatements.S_oeis_a059774
import Mathlib

/-! Lattice points near the segment to `(1, 2, …, n)`: the stated A059774 conjecture.

The integer quadratic form `Q(z) = (P·P)(z·z) - (z·P)²` is invariant under `z ↦ ±z + kP`, so
it suffices to bound `‖z - tP‖²` for `t ∈ [0, 1/2]`; there an endpoint estimate, a window of
sixteen consecutive coordinates and a finite interval certificate give `Q(z) > A000330(n-1) - 1`. -/

namespace OMA.S_oeis_a059774.Pf

open Finset

noncomputable abbrev p (i : ℕ) : ℝ := (i : ℝ) + 1
noncomputable abbrev total (n : ℕ) : ℝ := ∑ i ∈ range n, p i ^ 2
noncomputable abbrev err (n : ℕ) (x : ℕ → ℤ) (t : ℝ) : ℝ :=
  ∑ i ∈ range n, ((x i : ℝ) - t * p i) ^ 2
noncomputable abbrev threshold (n : ℕ) : ℝ := 1 - p (n-1) ^ 2 / total n
noncomputable abbrev lowb (n : ℕ) : ℝ := threshold n - 1 / (2 * total n)
noncomputable abbrev zz (n : ℕ) (z : ℕ → ℤ) : ℝ := ∑ i ∈ range n, (z i : ℝ) ^ 2
noncomputable abbrev zv (n : ℕ) (z : ℕ → ℤ) : ℝ := ∑ i ∈ range n, (z i : ℝ) * p i
noncomputable abbrev Q (n : ℕ) (z : ℕ → ℤ) : ℝ := total n * zz n z - zv n z ^ 2

/-! ## The segment and the bridge to `d` -/

theorem brDist {n : ℕ} (z : ℕ → ℤ) (t : ℝ) :
    dist (pt fun i : Fin n => z i) (t • P n) ^ 2 = err n z t := by
  unfold err
  rw [EuclideanSpace.dist_sq_eq, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  change dist (z i : ℝ) (t * p i) ^ 2 = _
  rw [Real.dist_eq, sq_abs]

theorem brSeg (n : ℕ) : segment ℝ 0 (P n) =
    (fun t : ℝ => t • P n) '' Set.Icc (0:ℝ) 1 := by simp [segment_eq_image]

theorem brLower {n : ℕ} (A : ℝ)
    (full : ∀ (z : ℕ → ℤ), (∃ i < n, z i ≠ 0) → (∃ i < n, (z i : ℝ) ≠ p i) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → A ≤ err n z t)
    (x : Fin n → ℤ) (hx : pt x ≠ 0) (hv : pt x ≠ P n) :
    A ≤ Metric.infDist (pt x) (segment ℝ 0 (P n)) ^ 2 := by
  classical
  let z : ℕ → ℤ := fun i => if hi : i < n then x ⟨i, hi⟩ else 0
  have hz (i : Fin n) : z i = x i := dif_pos i.isLt
  have hcomp : IsCompact (segment ℝ 0 (P n)) := by
    rw [brSeg]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨y, hy, he⟩ := hcomp.exists_infDist_eq_dist ⟨0, left_mem_segment ..⟩ (pt x)
  rw [brSeg] at hy
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hy
  rw [he, show x = (fun i : Fin n => z i) from funext (fun i => (hz i).symm), brDist]
  apply full z _ _ t ht0 ht1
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

theorem bridge (n : ℕ) (hn : 2 ≤ n)
    (full : ∀ (z : ℕ → ℤ), (∃ i < n, z i ≠ 0) → (∃ i < n, (z i : ℝ) ≠ p i) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → threshold n ≤ err n z t) :
    d n * ‖P n‖ ^ 2 = ∑ i ∈ Finset.range (n - 1), ((i : ℝ) + 1) ^ 2 := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let S := total (k+1)
  let Pk := p k
  have hS : S = total k + Pk ^ 2 := Finset.sum_range_succ _ _
  have hPs : (2:ℝ) ≤ Pk := by
    have : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    change 2 ≤ (k : ℝ) + 1
    linarith
  have hk : 0 ≤ total k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0 < S := by nlinarith
  let t := Pk / S
  have ht : t ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith) hs.le
    · exact (div_le_one hs).mpr (by nlinarith)
  let z (i : ℕ) : ℤ := if i = k then 1 else 0
  let x : Fin (k+1) → ℤ := fun i => z i
  have hx : pt x ≠ 0 := by
    intro e
    have h := congrArg (fun a : EuclideanSpace ℝ (Fin (k+1)) => a (Fin.last k)) e
    change (z k : ℝ) = 0 at h
    simp [z] at h
  have hv : pt x ≠ P (k+1) := by
    intro e
    have h := congrArg (fun a : EuclideanSpace ℝ (Fin (k+1)) => a (Fin.last k)) e
    change (z k : ℝ) = Pk at h
    simp only [z, if_pos rfl, Int.cast_one] at h
    linarith
  let r := Metric.infDist (pt x) (segment ℝ 0 (P (k+1))) ^ 2
  have hmin : d (k+1) = 1 - Pk ^ 2 / S := by
    apply le_antisymm
    · calc
        d (k+1) ≤ r := by
          unfold d
          refine csInf_le ?_ ?_
          swap
          · exact ⟨x, hx, hv, rfl⟩
          exact ⟨0, by rintro _ ⟨u, _, _, rfl⟩; exact sq_nonneg _⟩
        _ ≤ dist (pt x) (t • P (k+1)) ^ 2 := by
          apply pow_le_pow_left₀ Metric.infDist_nonneg _
          apply Metric.infDist_le_dist_of_mem
          rw [brSeg]
          exact ⟨t, ht, rfl⟩
        _ = (∑ i ∈ Finset.range k, ((z i : ℝ) - t * p i) ^ 2) + (1 - t * Pk) ^ 2 := by
          change dist (pt fun i : Fin (k+1) => z i) _ ^ 2 = _
          rw [brDist, err, Finset.sum_range_succ]; simp [z, Pk]
        _ = t ^ 2 * total k + (1 - t * Pk) ^ 2 := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          simp [z, ne_of_lt (Finset.mem_range.mp hi), mul_pow]
        _ = 1 - Pk ^ 2 / S := by
          dsimp only [t]
          rw [show total k = S - Pk ^ 2 by linarith]
          field_simp; ring
    · unfold d
      refine le_csInf ?_ ?_
      · exact ⟨r, x, hx, hv, rfl⟩
      rintro _ ⟨u, h0, h1, rfl⟩
      exact brLower _ full u h0 h1
  have hnrm : ‖P (k+1)‖ ^ 2 = S := by
    rw [EuclideanSpace.real_norm_sq_eq]
    dsimp only [S, total]
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hmin, hnrm]
  change (1 - Pk ^ 2 / S) * S = total k
  field_simp
  linarith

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

lemma p_monotone : Monotone p := by
  intro i j hij
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  simp only [p]
  linarith

lemma p_pos (i : ℕ) : 0 < p i := by
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  simp only [p]
  linarith

lemma p_pred {n : ℕ} (hn : 1 ≤ n) : p (n-1) = n := by
  simp only [p]
  rw [Nat.cast_sub hn]
  push_cast
  ring

lemma total_pos {n : ℕ} (hn : 0 < n) : 0 < total n := by
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  exact ⟨0, mem_range.mpr hn, sq_pos_of_pos (p_pos 0)⟩

lemma total_succ (n : ℕ) : total (n+1) = total n + p n ^ 2 := Finset.sum_range_succ _ _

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

/-- Sixteen consecutive coordinates `i + 1 ∈ (y/2, y]`, each at distance at least `1/4`. -/
lemma window {n : ℕ} (x : ℕ → ℤ) (t y : ℝ) (ht : 0 < t) (hty : t * y = 1/2)
    (hy : 32 ≤ y) (hyn : y < n) : 1 ≤ err n x t := by
  set N := ⌊y⌋₊ with hN
  have hy0 : 0 ≤ y := by linarith
  have hNle : (N : ℝ) ≤ y := Nat.floor_le hy0
  have hNgt : y < N + 1 := Nat.lt_floor_add_one y
  have hN32 : 32 ≤ N := Nat.le_floor (by exact_mod_cast hy)
  have hNn : N < n := by exact_mod_cast hNle.trans_lt hyn
  have hsub : Ico (N-16) N ⊆ range n := fun i hi =>
    mem_range.mpr (by have := (mem_Ico.mp hi).2; omega)
  have e : t * (y / 2) = 1/4 := by linear_combination hty / 2
  have hsum := Finset.sum_le_sum (s := Ico (N-16) N) (f := fun _ => (1:ℝ)/16)
    (g := fun i => ((x i : ℝ) - t * p i) ^ 2) (by
      intro i hi
      obtain ⟨h1, h2⟩ := mem_Ico.mp hi
      have h3 : ((N - 16 : ℕ) : ℝ) ≤ i := by exact_mod_cast h1
      have h4 : ((N - 16 : ℕ) : ℝ) = (N : ℝ) - 16 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have h2' : (i : ℝ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
      have lo : y / 2 < p i := by simp only [p]; linarith
      have up : p i ≤ y := by simp only [p]; linarith
      have lo' := mul_lt_mul_of_pos_left lo ht
      have up' := mul_le_mul_of_nonneg_left up ht.le
      have h0 : 1/4 ≤ t * p i := by linarith
      calc (1:ℝ)/16 ≤ (t * p i) ^ 2 := by nlinarith
           _ ≤ _ := closestZero _ _ (by linarith) (by linarith))
  have hcard : (Ico (N-16) N).card = 16 := by rw [Nat.card_Ico]; omega
  rw [sum_const, hcard] at hsum
  have hbig := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => ((x i : ℝ) - t * p i) ^ 2)
    hsub (fun _ _ _ => sq_nonneg _)
  change 1 ≤ ∑ i ∈ range n, _
  norm_num at hsum
  linarith

lemma halfBound
    (compact : ∀ n, 10 ≤ n → n < 32 → ∀ x t, 1 / (2 * p (n-1)) ≤ t → t ≤ 1/2 →
      lowb n ≤ err n x t)
    (compact32 : ∀ x t, 1/64 ≤ t → t ≤ 1/2 → 1 ≤ err 32 x t)
    {n : ℕ} (hn : 10 ≤ n) (x : ℕ → ℤ) (hx : ∃ j < n, x j ≠ 0) (t : ℝ) (ht : 0 ≤ t)
    (ht' : t ≤ 1/2) : lowb n ≤ err n x t := by
  have hn' : 0 < n := by omega
  have hS := total_pos hn'
  have hlow : lowb n ≤ threshold n := by
    have : 0 < 1 / (2 * total n) := by positivity
    simp only [lowb]
    linarith
  by_cases hnear : t * p (n-1) ≤ 1/2
  · exact hlow.trans (endpoint hn' x hx t ht hnear)
  have hfar := lt_of_not_ge hnear
  have hp := p_pos (n-1)
  have htpos : 0 < t := by
    by_contra! h
    have := le_antisymm h ht
    subst t
    norm_num at hfar
  by_cases hsmall : n < 32
  · apply compact n hn hsmall x t _ ht'
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hth : lowb n ≤ 1 := hlow.trans (sub_le_self _ (div_nonneg (sq_nonneg _) hS.le))
  apply hth.trans
  let y : ℝ := 1 / (2 * t)
  have hty : t * y = 1/2 := by dsimp [y]; field_simp
  by_cases hy : 32 ≤ y
  · apply window x t y htpos hty hy
    rw [p_pred (by omega)] at hfar
    by_contra! h
    have := mul_le_mul_of_nonneg_left h ht
    linarith
  · have hl : 1/64 ≤ t := by
      have : 1 / (2 * t) < 32 := lt_of_not_ge hy
      have hb := (div_lt_iff₀ (show 0 < 2 * t by positivity)).mp this
      linarith
    apply (compact32 x t hl ht').trans
    apply Finset.sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    exact fun _ _ _ => sq_nonneg _

/-! ## The integer quadratic form -/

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
    zz n (fun i => a * z i + b * ((i : ℤ) + 1)) =
      (a : ℝ) ^ 2 * zz n z + 2 * a * b * zv n z + (b : ℝ) ^ 2 * total n := by
  simp only [zz, zv, total, p, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

lemma zv_shift (n : ℕ) (z : ℕ → ℤ) (a b : ℤ) :
    zv n (fun i => a * z i + b * ((i : ℤ) + 1)) = (a : ℝ) * zv n z + b * total n := by
  simp only [zv, total, p, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

lemma Q_shift (n : ℕ) (z : ℕ → ℤ) (a b : ℤ) :
    Q n (fun i => a * z i + b * ((i : ℤ) + 1)) = (a : ℝ) ^ 2 * Q n z := by
  simp only [Q]
  rw [zz_shift, zv_shift]
  ring

lemma Q_int (n : ℕ) (z : ℕ → ℤ) : ∃ q : ℤ, Q n z = q :=
  ⟨(∑ i ∈ range n, ((i : ℤ) + 1) ^ 2) * (∑ i ∈ range n, z i ^ 2) -
      (∑ i ∈ range n, z i * ((i : ℤ) + 1)) ^ 2, by
    simp only [Q, zz, zv, total, p]
    push_cast
    ring⟩

lemma total_nat (m : ℕ) : ∃ q : ℤ, total m = q :=
  ⟨∑ i ∈ range m, ((i : ℤ) + 1) ^ 2, by simp only [total, p]; push_cast; ring⟩

lemma alg1 (T A B : ℝ) (hT : 0 < T) (h : T = A + B) :
    T * (1 - B / T - 1 / (2 * T)) = A - 1/2 := by
  field_simp
  linarith

lemma alg2 (T A B : ℝ) (hT : 0 < T) (h : T = A + B) : 1 - B / T = A / T := by
  field_simp
  linarith

/-- From the half-range bound to the quadratic form, for `0 ≤ z·P ≤ (P·P)/2`. -/
lemma fromHalf {n : ℕ} (hn : 10 ≤ n)
    (half : ∀ z : ℕ → ℤ, (∃ j < n, z j ≠ 0) → ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → lowb n ≤ err n z t)
    (w : ℕ → ℤ) (hw : ∃ j < n, w j ≠ 0) (h0 : 0 ≤ zv n w) (h1 : 2 * zv n w ≤ total n) :
    total (n-1) - 1/2 ≤ Q n w := by
  have hS := total_pos (show 0 < n by omega)
  have hb := half w hw (zv n w / total n) (div_nonneg h0 hS.le)
    (by rw [div_le_iff₀ hS]; linarith)
  have he := err_Q n w (zv n w / total n)
  rw [div_mul_cancel₀ _ hS.ne', sub_self] at he
  have hsplit : total n = total (n-1) + p (n-1) ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact total_succ m
  have hl : total n * lowb n = total (n-1) - 1/2 := alg1 _ _ _ hS hsplit
  have := mul_le_mul_of_nonneg_left hb hS.le
  nlinarith

lemma Qbound {n : ℕ} (hn : 10 ≤ n)
    (half : ∀ z : ℕ → ℤ, (∃ j < n, z j ≠ 0) → ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → lowb n ≤ err n z t)
    (z : ℕ → ℤ) (hz : ∀ m : ℤ, ∃ i < n, z i ≠ m * ((i : ℤ) + 1)) :
    total (n-1) ≤ Q n z := by
  have hS := total_pos (show 0 < n by omega)
  set k : ℤ := ⌊zv n z / total n⌋ with hk
  have hk1 : (k : ℝ) ≤ zv n z / total n := Int.floor_le _
  have hk2 : zv n z / total n < k + 1 := Int.lt_floor_add_one _
  have hk1' : (k : ℝ) * total n ≤ zv n z := (le_div_iff₀ hS).mp hk1
  have hk2' : zv n z < (k + 1) * total n := (div_lt_iff₀ hS).mp hk2
  have hreal : total (n-1) - 1/2 ≤ Q n z := by
    by_cases hc : 2 * (zv n z - k * total n) ≤ total n
    · have hQ := Q_shift n z 1 (-k)
      have hv := zv_shift n z 1 (-k)
      push_cast at hQ hv
      rw [one_pow, one_mul] at hQ
      rw [← hQ]
      apply fromHalf hn half
      · obtain ⟨i, hi, hne⟩ := hz k
        exact ⟨i, hi, by intro h; apply hne; linarith⟩
      · rw [hv]; linarith
      · rw [hv]; linarith
    · have hQ := Q_shift n z (-1) (k + 1)
      have hv := zv_shift n z (-1) (k + 1)
      push_cast at hQ hv
      rw [neg_one_sq, one_mul] at hQ
      rw [← hQ]
      apply fromHalf hn half
      · obtain ⟨i, hi, hne⟩ := hz (k + 1)
        exact ⟨i, hi, by intro h; apply hne; linarith⟩
      · rw [hv]; linarith
      · rw [hv]; linarith
  obtain ⟨q, hq⟩ := Q_int n z
  obtain ⟨a, ha⟩ := total_nat (n-1)
  rw [hq, ha] at hreal ⊢
  have : a ≤ q := by
    by_contra! h
    have h' : (q : ℝ) ≤ a - 1 := by exact_mod_cast (show q ≤ a - 1 by omega)
    linarith
  exact_mod_cast this

lemma full {n : ℕ} (hn : 10 ≤ n)
    (half : ∀ z : ℕ → ℤ, (∃ j < n, z j ≠ 0) → ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → lowb n ≤ err n z t)
    (z : ℕ → ℤ) (hz0 : ∃ i < n, z i ≠ 0) (hzv : ∃ i < n, (z i : ℝ) ≠ p i)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : threshold n ≤ err n z t := by
  have hS := total_pos (show 0 < n by omega)
  have hsplit : total n = total (n-1) + p (n-1) ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact total_succ m
  have hth : threshold n = total (n-1) / total n := alg2 _ _ _ hS hsplit
  by_cases hpar : ∀ m : ℤ, ∃ i < n, z i ≠ m * ((i : ℤ) + 1)
  · have hQ := Qbound hn half z hpar
    have he := err_Q n z t
    rw [hth, div_le_iff₀ hS]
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
    have hthr : threshold n ≤ 1 := sub_le_self _ (div_nonneg (sq_nonneg _) hS.le)
    rw [herr]
    nlinarith

end OMA.S_oeis_a059774.Pf

/-! ## A finite interval certificate for `10 ≤ n ≤ 32` -/

namespace OMA.S_oeis_a059774.Cert

open OMA.S_oeis_a059774.Pf

def SN (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (i + 1) ^ 2

abbrev D : ℕ := 1048576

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
  | n+1 => score l r n + gap l r (n+1) ^ 2

/-- Bounded-depth bisection: each accepted leaf proves its lower bound on the whole cell. -/
def cover (n k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | h+1, l, r => if k ≤ score l r n then true else
      cover n k h l ((l+r)/2) && cover n k h ((l+r)/2) r

theorem score_le (n l r : ℕ) (x : ℕ → ℤ) (t : ℝ)
    (hl : (l : ℝ) ≤ D*t) (hr : D*t ≤ (r : ℝ)) :
    (score l r n : ℝ) ≤ (D : ℝ)^2 * err n x t := by
  induction n with
  | zero => simp [score, err]
  | succ n ih =>
    have hg := gap_sq l r (n+1) (x n) t hl hr
    push_cast at hg
    rw [score, Nat.cast_add, Nat.cast_pow, err, Finset.sum_range_succ, mul_add]
    exact add_le_add ih hg

theorem cover_sound (n k h l r : ℕ) (x : ℕ → ℤ) (t : ℝ)
    (hc : cover n k h l r = true) (hl : (l : ℝ) ≤ D*t) (hr : D*t ≤ (r : ℝ)) :
    (k : ℝ) ≤ (D : ℝ)^2 * err n x t := by
  induction h generalizing l r with
  | zero => simp [cover] at hc
  | succ h ih =>
    rw [cover] at hc
    split at hc
    · rename_i hk
      exact (Nat.cast_le.mpr hk).trans (score_le n l r x t hl hr)
    · rw [Bool.and_eq_true] at hc
      rcases le_total (D*t) (((l+r)/2 : ℕ) : ℝ) with hh | hh
      · exact ih _ _ hc.1 hl hh
      · exact ih _ _ hc.2 hh hr

def leftEnd (n : ℕ) : ℕ := D / (2 * n)

def required (n : ℕ) : ℕ :=
  if n = 32 then D^2 else D^2 * (2 * SN n - (2 * n^2 + 1)) / (2 * SN n) + 1

set_option maxHeartbeats 8000000 in
theorem certificates (n : ℕ) (hn : 10 ≤ n) (hm : n ≤ 32) :
    cover n (required n) 24 (leftEnd n) (D/2) = true ∧
    D^2 * (2 * SN n) ≤ required n * (2 * SN n) + D^2 * (2 * n^2 + 1) := by
  interval_cases n <;> decide +kernel

theorem SN_eq (n : ℕ) : (SN n : ℝ) = total n := by
  simp only [SN, total, p]
  push_cast
  rfl

theorem scaled_lo (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (hl : 1 / (2 * p (n-1)) ≤ t) :
    (leftEnd n : ℝ) ≤ D*t := by
  rw [p_pred hn] at hl
  have hpn : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : (leftEnd n : ℝ) * (2 * (n : ℝ)) ≤ D := by
    exact_mod_cast Nat.div_mul_le_self D (2 * n)
  have hz := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mpr hu
  calc
    (leftEnd n : ℝ) ≤ D / (2 * n) := hz
    _ = D * (1 / (2 * n)) := by ring
    _ ≤ D*t := mul_le_mul_of_nonneg_left hl (by positivity)

theorem compact (n : ℕ) (hn : 10 ≤ n) (hm : n < 32) (x : ℕ → ℤ) (t : ℝ)
    (hl : 1 / (2 * p (n-1)) ≤ t) (hr : t ≤ 1/2) : lowb n ≤ err n x t := by
  obtain ⟨hc, hk⟩ := certificates n hn hm.le
  have h := cover_sound _ _ _ _ _ x t hc (scaled_lo n (by omega) t hl)
    (by norm_num [D]; linarith)
  have hS := total_pos (show 0 < n by omega)
  have hk' : (D : ℝ)^2 * (2 * total n) ≤
      (required n : ℝ) * (2 * total n) + (D : ℝ)^2 * (2 * (n : ℝ)^2 + 1) := by
    rw [← SN_eq]
    exact_mod_cast hk
  have hlow : lowb n = 1 - (2 * (n : ℝ)^2 + 1) / (2 * total n) := by
    simp only [lowb, threshold]
    rw [p_pred (by omega)]
    field_simp
    ring
  rw [hlow]
  have hD : (0 : ℝ) < (D : ℝ)^2 := by positivity
  calc
    1 - (2 * (n : ℝ)^2 + 1) / (2 * total n) ≤ (required n : ℝ) / D^2 := by
      rw [le_div_iff₀ hD]
      have hT : (0:ℝ) < 2 * total n := by positivity
      have e : (1 - (2 * (n : ℝ)^2 + 1) / (2 * total n)) * D^2 =
          ((D : ℝ)^2 * (2 * total n) - (D : ℝ)^2 * (2 * (n:ℝ)^2 + 1)) / (2 * total n) := by
        rw [eq_div_iff hT.ne', sub_mul, sub_mul, one_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
          mul_div_cancel_right₀ _ hT.ne']
        ring
      rw [e, div_le_iff₀ hT]
      linarith
    _ ≤ _ := by apply (div_le_iff₀ hD).mpr; linarith only [h]

theorem compact32 (x : ℕ → ℤ) (t : ℝ) (hl : 1/64 ≤ t) (hr : t ≤ 1/2) : 1 ≤ err 32 x t := by
  have hc := (certificates 32 (by decide) (by decide)).1
  have h := cover_sound _ _ _ _ _ x t hc
    (by change ((D / (2 * 32) : ℕ) : ℝ) ≤ (D : ℝ) * t; norm_num [D]; linarith)
    (by norm_num [D]; linarith)
  change (((D^2 : ℕ)) : ℝ) ≤ (D : ℝ)^2 * _ at h
  have hD : (0 : ℝ) < (D : ℝ)^2 := by positivity
  push_cast at h
  nlinarith

end OMA.S_oeis_a059774.Cert

open OMA.S_oeis_a059774.Pf OMA.S_oeis_a059774.Cert in
theorem OMA.solution : type_of% @OMA.S_oeis_a059774.main := by
  intro n hn
  apply bridge n (by omega)
  intro z hz0 hzv t ht0 ht1
  apply full hn _ z hz0 hzv t ht0 ht1
  intro w hw s hs0 hs1
  exact halfBound compact compact32 hn w hw s hs0 hs1

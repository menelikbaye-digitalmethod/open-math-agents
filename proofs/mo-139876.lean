import OMAStatements.S_mo_139876

/-!
Disproof of the constant-width linear measure conjecture using the Reuleaux triangle.
-/

namespace MO139876

open Set MeasureTheory
open scoped NNReal ENNReal

abbrev proj := OMA.S_mo_139876.proj

noncomputable def s3 : ℝ := Real.sqrt 3

lemma s3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)

lemma s3_nonneg : 0 ≤ s3 := s3_pos.le

lemma s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma s3_cube : s3 ^ 3 = 3 * s3 := by
  calc
    s3 ^ 3 = s3 * s3 ^ 2 := by ring
    _ = 3 * s3 := by rw [s3_sq]; ring

def v0 : ℝ × ℝ := (1, 0)
noncomputable def v1 : ℝ × ℝ := (-1 / 2, s3 / 2)
noncomputable def v2 : ℝ × ℝ := (-1 / 2, -s3 / 2)

def disk (v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | (x.1 - v.1) ^ 2 + (x.2 - v.2) ^ 2 ≤ 3}

noncomputable def K : Set (ℝ × ℝ) :=
  disk v0 ∩ disk v1 ∩ disk v2

noncomputable def rot (x : ℝ × ℝ) : ℝ × ℝ :=
  (-x.1 / 2 - (s3 / 2) * x.2, (s3 / 2) * x.1 - x.2 / 2)

noncomputable def m (u : ℝ × ℝ) : ℝ :=
  (sInf (proj u '' K) + sSup (proj u '' K)) / 2

lemma disk_isClosed (v : ℝ × ℝ) : IsClosed (disk v) := by
  have hc : Continuous (fun x : ℝ × ℝ => (x.1 - v.1) ^ 2 + (x.2 - v.2) ^ 2) := by
    fun_prop
  exact isClosed_Iic.preimage hc

lemma disk_isBounded (v : ℝ × ℝ) : Bornology.IsBounded (disk v) := by
  refine (Metric.isBounded_iff_subset_closedBall v).mpr ⟨s3, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, Prod.dist_eq]
  have hx' : (x.1 - v.1) ^ 2 + (x.2 - v.2) ^ 2 ≤ s3 ^ 2 := by
    rw [s3_sq]
    exact hx
  have h1 : |x.1 - v.1| ≤ s3 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x.2 - v.2), s3_nonneg]
  have h2 : |x.2 - v.2| ≤ s3 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x.1 - v.1), s3_nonneg]
  exact max_le (by simpa [Real.dist_eq] using h1) (by simpa [Real.dist_eq] using h2)

lemma K_isCompact : IsCompact K := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact ((disk_isClosed v0).inter (disk_isClosed v1)).inter (disk_isClosed v2)
  · exact (disk_isBounded v0).subset (Set.inter_subset_left.trans Set.inter_subset_left)

private lemma sq_convex_comb_le (x y v a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y - v) ^ 2 ≤ a * (x - v) ^ 2 + b * (y - v) ^ 2 := by
  have hv : a * x + b * y - v = a * (x - v) + b * (y - v) := by
    calc
      a * x + b * y - v = a * x + b * y - (a + b) * v := by rw [hab, one_mul]
      _ = a * (x - v) + b * (y - v) := by ring
  have ha' : a = 1 - b := by linarith
  have hdiff : a * (x - v) ^ 2 + b * (y - v) ^ 2 - (a * x + b * y - v) ^ 2 =
      a * b * (x - y) ^ 2 := by
    rw [hv, ha']
    ring
  nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]

lemma disk_convex (v : ℝ × ℝ) : Convex ℝ (disk v) := by
  intro x hx y hy a b ha hb hab
  change (a * x.1 + b * y.1 - v.1) ^ 2 + (a * x.2 + b * y.2 - v.2) ^ 2 ≤ 3
  have hx' : (x.1 - v.1) ^ 2 + (x.2 - v.2) ^ 2 ≤ 3 := hx
  have hy' : (y.1 - v.1) ^ 2 + (y.2 - v.2) ^ 2 ≤ 3 := hy
  have h1 := sq_convex_comb_le x.1 y.1 v.1 a b ha hb hab
  have h2 := sq_convex_comb_le x.2 y.2 v.2 a b ha hb hab
  nlinarith

lemma K_convex : Convex ℝ K :=
  ((disk_convex v0).inter (disk_convex v1)).inter (disk_convex v2)

lemma K_interior_nonempty : (interior K).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 (1 / 4), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  intro x hx
  rw [Metric.mem_ball, Prod.dist_eq] at hx
  have h1 : |x.1| < 1 / 4 := by
    simpa [Real.dist_eq] using (max_lt_iff.mp hx).1
  have h2 : |x.2| < 1 / 4 := by
    simpa [Real.dist_eq] using (max_lt_iff.mp hx).2
  have hx1_lo : -1 / 4 < x.1 := by linarith [abs_lt.mp h1]
  have hx1_hi : x.1 < 1 / 4 := by linarith [abs_lt.mp h1]
  have hx2_lo : -1 / 4 < x.2 := by linarith [abs_lt.mp h2]
  have hx2_hi : x.2 < 1 / 4 := by linarith [abs_lt.mp h2]
  have hs3_ub : s3 < 2 := by nlinarith [s3_sq, s3_pos]
  have hs3_pos' : 0 < s3 := s3_pos
  have hx1_bnd : (x.1 + 1 / 2) ^ 2 < 1 := by nlinarith
  have hx2_bnd1 : (x.2 - s3 / 2) ^ 2 < 2 := by nlinarith [sq_nonneg (x.2 - s3 / 2)]
  have hx2_bnd2 : (x.2 + s3 / 2) ^ 2 < 2 := by nlinarith [sq_nonneg (x.2 + s3 / 2)]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (x.1 - 1) ^ 2 + (x.2 - 0) ^ 2 ≤ 3
    nlinarith
  · change (x.1 - (-1 / 2)) ^ 2 + (x.2 - s3 / 2) ^ 2 ≤ 3
    linarith [show x.1 - (-1 / 2) = x.1 + 1 / 2 by ring]
  · change (x.1 - (-1 / 2)) ^ 2 + (x.2 - (-s3 / 2)) ^ 2 ≤ 3
    linarith [show x.1 - (-1 / 2) = x.1 + 1 / 2 by ring,
      show x.2 - (-s3 / 2) = x.2 + s3 / 2 by ring]

lemma rot_v0 : rot v0 = v1 := by
  simp [rot, v0, v1]

lemma rot_v1 : rot v1 = v2 := by
  ext <;> simp [rot, v1, v2]
  · nlinarith [s3_sq]
  · ring

lemma rot_v2 : rot v2 = v0 := by
  ext <;> simp [rot, v2, v0]
  · nlinarith [s3_sq]
  · ring

lemma rot_rot_rot (x : ℝ × ℝ) : rot (rot (rot x)) = x := by
  ext <;> simp [rot] <;> ring_nf <;> rw [s3_cube, s3_sq] <;> ring

lemma rot_dist_sq (x y : ℝ × ℝ) :
    ((rot x).1 - (rot y).1) ^ 2 + ((rot x).2 - (rot y).2) ^ 2 =
      (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
  simp only [rot]
  ring_nf
  rw [s3_sq]
  ring

lemma mem_K_rot_iff (x : ℝ × ℝ) : rot x ∈ K ↔ x ∈ K := by
  have d0 : rot x ∈ disk v0 ↔ x ∈ disk v2 := by
    simp only [disk, Set.mem_ofPred_eq]
    rw [← rot_v2, rot_dist_sq]
  have d1 : rot x ∈ disk v1 ↔ x ∈ disk v0 := by
    simp only [disk, Set.mem_ofPred_eq]
    rw [← rot_v0, rot_dist_sq]
  have d2 : rot x ∈ disk v2 ↔ x ∈ disk v1 := by
    simp only [disk, Set.mem_ofPred_eq]
    rw [← rot_v1, rot_dist_sq]
  simp only [K, Set.mem_inter_iff, d0, d1, d2]
  tauto

lemma rot_image_K : rot '' K = K := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_K_rot_iff x).mpr hx
  · intro hy
    refine ⟨rot (rot y), ?_, rot_rot_rot y⟩
    exact (mem_K_rot_iff _).mpr ((mem_K_rot_iff y).mpr hy)

lemma proj_rot (u x : ℝ × ℝ) : proj (rot u) (rot x) = proj u x := by
  simp only [proj, OMA.S_mo_139876.proj, rot]
  ring_nf
  rw [s3_sq]
  ring

lemma proj_rot_image_K (u : ℝ × ℝ) : proj (rot u) '' K = proj u '' K := by
  calc
    proj (rot u) '' K = proj (rot u) '' (rot '' K) := by rw [rot_image_K]
    _ = (fun x => proj (rot u) (rot x)) '' K := Set.image_image _ _ _
    _ = proj u '' K := by
      congr 1
      ext x
      exact proj_rot u x

lemma unit_rot {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    (rot u).1 ^ 2 + (rot u).2 ^ 2 = 1 := by
  have h := rot_dist_sq u 0
  have h0 : rot (0 : ℝ × ℝ) = 0 := by simp [rot]
  rw [h0] at h
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at h
  linarith

lemma proj_rot_v0 (u : ℝ × ℝ) : proj (rot u) v0 = proj u v2 := by
  rw [← rot_v2, proj_rot]

lemma proj_rot_rot_v0 (u : ℝ × ℝ) : proj (rot (rot u)) v0 = proj u v1 := by
  rw [← rot_v2, proj_rot, ← rot_v1, proj_rot]

lemma v0_mem_K : v0 ∈ K := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (1 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2 ≤ 3; norm_num
  · change (1 - (-1 / 2 : ℝ)) ^ 2 + (0 - s3 / 2) ^ 2 ≤ 3
    nlinarith [s3_sq]
  · change (1 - (-1 / 2 : ℝ)) ^ 2 + (0 - (-s3 / 2)) ^ 2 ≤ 3
    nlinarith [s3_sq]

lemma sector_bounds {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (hu1 : u.1 ≤ -s3 / 2) :
    IsLeast (proj u '' K) (proj u v0) ∧ IsGreatest (proj u '' K) (proj u v0 + s3) := by
  have hu2_sq : u.2 ^ 2 ≤ 1 / 4 := by
    have hsq : u.1 ^ 2 ≥ 3 / 4 := by
      have h1 : 0 ≤ -u.1 - s3 / 2 := by linarith
      have h2 : 0 ≤ -u.1 + s3 / 2 := by linarith [s3_nonneg]
      nlinarith [mul_nonneg h1 h2, s3_sq]
    linarith
  have hu2_abs : |u.2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hu2_lo : -1 / 2 ≤ u.2 := by linarith [(abs_le.mp hu2_abs).1]
  have hu2_hi : u.2 ≤ 1 / 2 := (abs_le.mp hu2_abs).2
  have hc1 : 0 ≤ -u.1 + s3 * u.2 := by
    nlinarith [s3_nonneg]
  have hc2 : 0 ≤ -u.1 - s3 * u.2 := by
    nlinarith [s3_nonneg]
  refine ⟨⟨⟨v0, v0_mem_K, rfl⟩, ?_⟩, ⟨⟨(1 + s3 * u.1, s3 * u.2), ?_, ?_⟩, ?_⟩⟩
  · rintro _ ⟨x, ⟨⟨hx0, hx1⟩, hx2⟩, rfl⟩
    change (x.1 - (-1 / 2)) ^ 2 + (x.2 - s3 / 2) ^ 2 ≤ 3 at hx1
    change (x.1 - (-1 / 2)) ^ 2 + (x.2 - (-s3 / 2)) ^ 2 ≤ 3 at hx2
    have hA : 3 * (x.1 - 1) - s3 * x.2 ≤ 0 := by
      have hid : (x.1 - (-1 / 2)) ^ 2 + (x.2 - s3 / 2) ^ 2 - 3 =
          (x.1 - 1) ^ 2 + x.2 ^ 2 + (3 * (x.1 - 1) - s3 * x.2) := by
        nlinarith [s3_sq]
      nlinarith [sq_nonneg (x.1 - 1), sq_nonneg x.2]
    have hB : 3 * (x.1 - 1) + s3 * x.2 ≤ 0 := by
      have hid : (x.1 - (-1 / 2)) ^ 2 + (x.2 - (-s3 / 2)) ^ 2 - 3 =
          (x.1 - 1) ^ 2 + x.2 ^ 2 + (3 * (x.1 - 1) + s3 * x.2) := by
        nlinarith [s3_sq]
      nlinarith [sq_nonneg (x.1 - 1), sq_nonneg x.2]
    have hid2 : (-u.1 + s3 * u.2) * (3 * (x.1 - 1) - s3 * x.2) +
        (-u.1 - s3 * u.2) * (3 * (x.1 - 1) + s3 * x.2) =
        -6 * (u.1 * (x.1 - 1) + u.2 * x.2) := by
      ring_nf
      rw [s3_sq]
      ring
    have hneg : (-u.1 + s3 * u.2) * (3 * (x.1 - 1) - s3 * x.2) +
        (-u.1 - s3 * u.2) * (3 * (x.1 - 1) + s3 * x.2) ≤ 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hc1 hA, mul_nonpos_of_nonneg_of_nonpos hc2 hB]
    have hdiff : 0 ≤ u.1 * (x.1 - 1) + u.2 * x.2 := by linarith
    simp only [proj, OMA.S_mo_139876.proj, v0]
    linarith
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (1 + s3 * u.1 - 1) ^ 2 + (s3 * u.2 - 0) ^ 2 ≤ 3
      calc
        (1 + s3 * u.1 - 1) ^ 2 + (s3 * u.2 - 0) ^ 2
          = s3 ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
        _ = 3 := by rw [s3_sq, hu, mul_one]
        _ ≤ 3 := le_rfl
    · change (1 + s3 * u.1 - (-1 / 2)) ^ 2 + (s3 * u.2 - s3 / 2) ^ 2 ≤ 3
      have hcalc : (1 + s3 * u.1 - (-1 / 2)) ^ 2 + (s3 * u.2 - s3 / 2) ^ 2 =
          s3 ^ 2 * (u.1 ^ 2 + u.2 ^ 2) + 3 * (1 + s3 * u.1 - u.2) := by
        ring_nf
        rw [s3_sq]
        ring
      rw [hcalc, s3_sq, hu, mul_one]
      have hs3u1 : s3 * u.1 ≤ -3 / 2 := by nlinarith [s3_sq, s3_nonneg]
      linarith
    · change (1 + s3 * u.1 - (-1 / 2)) ^ 2 + (s3 * u.2 - (-s3 / 2)) ^ 2 ≤ 3
      have hcalc : (1 + s3 * u.1 - (-1 / 2)) ^ 2 + (s3 * u.2 - (-s3 / 2)) ^ 2 =
          s3 ^ 2 * (u.1 ^ 2 + u.2 ^ 2) + 3 * (1 + s3 * u.1 + u.2) := by
        ring_nf
        rw [s3_sq]
        ring
      rw [hcalc, s3_sq, hu, mul_one]
      have hs3u1 : s3 * u.1 ≤ -3 / 2 := by nlinarith [s3_sq, s3_nonneg]
      linarith
  · simp only [proj, OMA.S_mo_139876.proj, v0]
    calc
      u.1 * (1 + s3 * u.1) + u.2 * (s3 * u.2)
        = u.1 + s3 * (u.1 ^ 2 + u.2 ^ 2) := by ring
      _ = u.1 * 1 + u.2 * 0 + s3 := by rw [hu]; ring
  · rintro _ ⟨x, ⟨⟨hx0, _⟩, _⟩, rfl⟩
    change (x.1 - 1) ^ 2 + (x.2 - 0) ^ 2 ≤ 3 at hx0
    have hcs : (u.1 * (x.1 - 1) + u.2 * x.2) ^ 2 ≤
        (u.1 ^ 2 + u.2 ^ 2) * ((x.1 - 1) ^ 2 + x.2 ^ 2) := by
      nlinarith [sq_nonneg (u.1 * x.2 - u.2 * (x.1 - 1))]
    have hsq : (u.1 * (x.1 - 1) + u.2 * x.2) ^ 2 ≤ s3 ^ 2 := by
      rw [s3_sq]
      nlinarith
    have hle : u.1 * (x.1 - 1) + u.2 * x.2 ≤ s3 := by
      nlinarith [s3_nonneg]
    simp only [proj, OMA.S_mo_139876.proj, v0]
    linarith

lemma neg_bounds {u : ℝ × ℝ} {a : ℝ}
    (h : IsLeast (proj (-u) '' K) a ∧ IsGreatest (proj (-u) '' K) (a + s3)) :
    IsLeast (proj u '' K) (-(a + s3)) ∧ IsGreatest (proj u '' K) (-a) := by
  have himg : proj u '' K = Neg.neg '' (proj (-u) '' K) := by
    ext y
    simp only [Set.mem_image, proj, OMA.S_mo_139876.proj, Prod.fst_neg, Prod.snd_neg]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-(u.1 * x.1 + u.2 * x.2), ⟨x, hx, by ring⟩, by ring⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by ring⟩
  rw [himg]
  constructor
  · refine ⟨Set.mem_image_of_mem _ h.2.1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact neg_le_neg (h.2.2 hz)
  · refine ⟨Set.mem_image_of_mem _ h.1.1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact neg_le_neg (h.1.2 hz)

private lemma abs_add_le_max_abs (a b : ℝ) : |a| + |b| ≤ max |a + b| |a - b| := by
  rcases abs_cases a with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases abs_cases b with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · rw [ha1, hb1]
    exact le_trans (by rw [abs_of_nonneg (by linarith)]) (le_max_left _ _)
  · rw [ha1, hb1]
    refine le_trans ?_ (le_max_right _ _)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [ha1, hb1]
    refine le_trans ?_ (le_max_right _ _)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [ha1, hb1]
    refine le_trans ?_ (le_max_left _ _)
    rw [abs_of_nonpos (by linarith)]
    linarith

lemma exists_proj_ge {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    s3 / 2 ≤ |proj u v0| ∨ s3 / 2 ≤ |proj u v1| ∨ s3 / 2 ≤ |proj u v2| := by
  by_cases h0 : s3 / 2 ≤ |proj u v0|
  · exact Or.inl h0
  · push Not at h0
    have h0' : |u.1| < s3 / 2 := by
      simpa [proj, OMA.S_mo_139876.proj, v0] using h0
    have hu1_sq : u.1 ^ 2 < 3 / 4 := by
      have : |u.1| ^ 2 < (s3 / 2) ^ 2 := by nlinarith [abs_nonneg u.1, s3_nonneg]
      rw [sq_abs] at this
      nlinarith [s3_sq]
    have hu2_sq : 1 / 4 < u.2 ^ 2 := by linarith
    have hu2_gt : 1 / 2 < |u.2| := by
      nlinarith [sq_abs u.2, abs_nonneg u.2]
    have hs3_half_nn : 0 ≤ s3 / 2 := div_nonneg s3_nonneg (by norm_num)
    have hmax : |u.1| / 2 + (s3 / 2) * |u.2| ≤ max |proj u v1| |proj u v2| := by
      have hp1 : proj u v1 = -u.1 / 2 + (s3 / 2) * u.2 := by
        simp [proj, OMA.S_mo_139876.proj, v1]; ring
      have hp2 : proj u v2 = -u.1 / 2 - (s3 / 2) * u.2 := by
        simp [proj, OMA.S_mo_139876.proj, v2]; ring
      rw [hp1, hp2]
      have ha : |-u.1 / 2| = |u.1| / 2 := by
        rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hb : |(s3 / 2) * u.2| = (s3 / 2) * |u.2| := by
        rw [abs_mul, abs_of_nonneg hs3_half_nn]
      rw [← ha, ← hb]
      exact abs_add_le_max_abs (-u.1 / 2) ((s3 / 2) * u.2)
    have hsq : (s3 / 2) ^ 2 ≤ (|u.1| / 2 + (s3 / 2) * |u.2|) ^ 2 := by
      have hs3u2 : |u.1| ≤ s3 * |u.2| := by
        nlinarith [s3_nonneg, abs_nonneg u.1, abs_nonneg u.2]
      have hid : (|u.1| / 2 + (s3 / 2) * |u.2|) ^ 2 - (s3 / 2) ^ 2 =
          (|u.1| / 2) * (s3 * |u.2| - |u.1|) + (3 / 4) * (u.1 ^ 2 + u.2 ^ 2 - 1) := by
        ring_nf
        rw [s3_sq, sq_abs, sq_abs]
        ring
      have hdiff_nn : 0 ≤ (|u.1| / 2 + (s3 / 2) * |u.2|) ^ 2 - (s3 / 2) ^ 2 := by
        rw [hid, hu]
        nlinarith [abs_nonneg u.1, hs3u2]
      linarith
    have hge : s3 / 2 ≤ max |proj u v1| |proj u v2| := by
      have hnonneg : 0 ≤ |u.1| / 2 + (s3 / 2) * |u.2| :=
        add_nonneg (div_nonneg (abs_nonneg u.1) (by norm_num))
          (mul_nonneg hs3_half_nn (abs_nonneg u.2))
      have hle : s3 / 2 ≤ |u.1| / 2 + (s3 / 2) * |u.2| := by
        nlinarith [s3_nonneg]
      exact hle.trans hmax
    exact Or.inr (le_max_iff.mp hge)

lemma exists_sector_width {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    ∃ a : ℝ, IsLeast (proj u '' K) a ∧ IsGreatest (proj u '' K) (a + s3) := by
  have from_v0 : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 = 1 → s3 / 2 ≤ |proj w v0| →
      ∃ a : ℝ, IsLeast (proj w '' K) a ∧ IsGreatest (proj w '' K) (a + s3) := by
    intro w hw hge
    have hw1 : s3 / 2 ≤ |w.1| := by
      simpa [proj, OMA.S_mo_139876.proj, v0] using hge
    rcases le_or_gt w.1 0 with hw_le | hw_gt
    · exact ⟨proj w v0, sector_bounds hw (by linarith [abs_of_nonpos hw_le])⟩
    · have hneg : (-w).1 ^ 2 + (-w).2 ^ 2 = 1 := by simp; linarith
      have hneg1 : (-w).1 ≤ -s3 / 2 := by
        simp only [Prod.fst_neg]
        linarith [abs_of_pos hw_gt]
      have hb := neg_bounds (sector_bounds hneg hneg1)
      have heq : -(proj (-w) v0 + s3) + s3 = -proj (-w) v0 := by ring
      rw [← heq] at hb
      exact ⟨-(proj (-w) v0 + s3), hb⟩
  rcases exists_proj_ge hu with h0 | h1 | h2
  · exact from_v0 u hu h0
  · rw [← proj_rot_rot_v0 u] at h1
    rw [← proj_rot_image_K u, ← proj_rot_image_K (rot u)]
    exact from_v0 (rot (rot u)) (unit_rot (unit_rot hu)) h1
  · rw [← proj_rot_v0 u] at h2
    rw [← proj_rot_image_K u]
    exact from_v0 (rot u) (unit_rot hu) h2

lemma K_constant_width {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    IsLeast (proj u '' K) (m u - s3 / 2) ∧ IsGreatest (proj u '' K) (m u + s3 / 2) := by
  rcases exists_sector_width hu with ⟨a, ha_min, ha_max⟩
  have hinf : sInf (proj u '' K) = a := ha_min.csInf_eq
  have hsup : sSup (proj u '' K) = a + s3 := ha_max.csSup_eq
  have hm : m u = a + s3 / 2 := by
    simp only [m, hinf, hsup]
    ring
  rw [hm]
  have h1 : a + s3 / 2 - s3 / 2 = a := by ring
  have h2 : a + s3 / 2 + s3 / 2 = a + s3 := by ring
  rw [h1, h2]
  exact ⟨ha_min, ha_max⟩

lemma m_v0 : m v0 = 1 - s3 / 2 := by
  have hv0_unit : (-v0).1 ^ 2 + (-v0).2 ^ 2 = 1 := by simp [v0]
  have hv0_sec : (-v0).1 ≤ -s3 / 2 := by
    simp only [Prod.fst_neg, v0]
    nlinarith [s3_sq, s3_nonneg]
  have h := neg_bounds (sector_bounds hv0_unit hv0_sec)
  have hinf : sInf (proj v0 '' K) = -(proj (-v0) v0 + s3) := h.1.csInf_eq
  have hsup : sSup (proj v0 '' K) = -proj (-v0) v0 := h.2.csSup_eq
  have hp : proj (-v0) v0 = -1 := by simp [proj, OMA.S_mo_139876.proj, v0]
  simp only [m, hinf, hsup, hp]
  ring

lemma m_v1 : m v1 = 1 - s3 / 2 := by
  have h : m (rot v0) = m v0 := by simp [m, proj_rot_image_K]
  rw [rot_v0] at h
  rw [h, m_v0]

lemma m_v2 : m v2 = 1 - s3 / 2 := by
  have h : m (rot v1) = m v1 := by simp [m, proj_rot_image_K]
  rw [rot_v1] at h
  rw [h, m_v1]

lemma continuous_proj (u : ℝ × ℝ) : Continuous (proj u) := by
  change Continuous (fun x : ℝ × ℝ => u.1 * x.1 + u.2 * x.2)
  fun_prop

lemma map_proj_eq {μ : Measure (ℝ × ℝ)} {c : ℝ≥0}
    (hstrip : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 → ∀ a b : ℝ,
      μ (proj u ⁻¹' Ioc a b) = (c : ℝ≥0∞) * volume (Ioc a b ∩ Icc (m u - s3 / 2) (m u + s3 / 2)))
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    μ.map (proj u) = (c : ℝ≥0∞) • volume.restrict (Icc (m u - s3 / 2) (m u + s3 / 2)) := by
  refine Measure.ext_of_Ioc' _ _ ?_ ?_
  · intro a b _
    rw [Measure.map_apply (continuous_proj u).measurable measurableSet_Ioc, hstrip u hu a b]
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
    exact ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt measure_Ioc_lt_top)
  · intro a b _
    rw [Measure.map_apply (continuous_proj u).measurable measurableSet_Ioc, hstrip u hu a b,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc]

lemma integral_proj_eq {μ : Measure (ℝ × ℝ)} {c : ℝ≥0}
    (hstrip : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 → ∀ a b : ℝ,
      μ (proj u ⁻¹' Ioc a b) = (c : ℝ≥0∞) * volume (Ioc a b ∩ Icc (m u - s3 / 2) (m u + s3 / 2)))
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    Integrable (proj u) μ ∧ ∫ x, proj u x ∂μ = (c : ℝ) * s3 * m u := by
  have hmap := map_proj_eq hstrip hu
  have hint_id : Integrable (fun y : ℝ => y)
      ((c : ℝ≥0∞) • volume.restrict (Icc (m u - s3 / 2) (m u + s3 / 2))) := by
    refine Integrable.smul_measure ?_ ENNReal.coe_ne_top
    exact continuous_id.continuousOn.integrableOn_Icc
  have hint : Integrable (proj u) μ := by
    refine (integrable_map_measure continuous_id.aestronglyMeasurable
      (continuous_proj u).measurable.aemeasurable).mp ?_
    rw [hmap]
    exact hint_id
  refine ⟨hint, ?_⟩
  have h1 : ∫ x, proj u x ∂μ = ∫ y : ℝ, y ∂(μ.map (proj u)) :=
    (integral_map (continuous_proj u).measurable.aemeasurable continuous_id.aestronglyMeasurable).symm
  rw [h1, hmap, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  have h2 : ∫ y in Icc (m u - s3 / 2) (m u + s3 / 2), y =
      ∫ y in Ioc (m u - s3 / 2) (m u + s3 / 2), y :=
    MeasureTheory.integral_Icc_eq_integral_Ioc
  rw [h2, ← intervalIntegral.integral_of_le (by linarith [s3_pos]), integral_id]
  ring

end MO139876

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139876.main) := by
  intro hmain
  rcases hmain MO139876.K MO139876.s3 MO139876.m
    MO139876.K_isCompact MO139876.K_convex MO139876.K_interior_nonempty MO139876.s3_pos
    (fun _ hu => MO139876.K_constant_width hu) with ⟨μ, c, hc_pos, _, hstrip⟩
  have hv0 : MO139876.v0.1 ^ 2 + MO139876.v0.2 ^ 2 = 1 := by
    simp [MO139876.v0]
  have hv1 : MO139876.v1.1 ^ 2 + MO139876.v1.2 ^ 2 = 1 := by
    simp only [MO139876.v1]
    nlinarith [MO139876.s3_sq]
  have hv2 : MO139876.v2.1 ^ 2 + MO139876.v2.2 ^ 2 = 1 := by
    simp only [MO139876.v2]
    nlinarith [MO139876.s3_sq]
  have ⟨hint0, hi0⟩ := MO139876.integral_proj_eq hstrip hv0
  have ⟨hint1, hi1⟩ := MO139876.integral_proj_eq hstrip hv1
  have ⟨hint2, hi2⟩ := MO139876.integral_proj_eq hstrip hv2
  have hsum_fn : (fun x : ℝ × ℝ =>
      MO139876.proj MO139876.v0 x + MO139876.proj MO139876.v1 x + MO139876.proj MO139876.v2 x) =
      fun _ => (0 : ℝ) := by
    ext x
    simp [MO139876.proj, OMA.S_mo_139876.proj, MO139876.v0, MO139876.v1, MO139876.v2]
    ring
  have hzero : ∫ x, (MO139876.proj MO139876.v0 x + MO139876.proj MO139876.v1 x +
      MO139876.proj MO139876.v2 x) ∂μ = 0 := by
    rw [hsum_fn, MeasureTheory.integral_zero]
  have hint01 : MeasureTheory.Integrable
      (fun x => MO139876.proj MO139876.v0 x + MO139876.proj MO139876.v1 x) μ :=
    hint0.add hint1
  have hadd : ∫ x, (MO139876.proj MO139876.v0 x + MO139876.proj MO139876.v1 x +
      MO139876.proj MO139876.v2 x) ∂μ =
      (∫ x, MO139876.proj MO139876.v0 x ∂μ) + (∫ x, MO139876.proj MO139876.v1 x ∂μ) +
        (∫ x, MO139876.proj MO139876.v2 x ∂μ) := by
    rw [MeasureTheory.integral_add hint01 hint2, MeasureTheory.integral_add hint0 hint1]
  rw [hzero, hi0, hi1, hi2, MO139876.m_v0, MO139876.m_v1, MO139876.m_v2] at hadd
  have hc_real : (0 : ℝ) < c := hc_pos
  have hs3_lt : MO139876.s3 < 2 := by
    nlinarith [MO139876.s3_sq, MO139876.s3_pos]
  have hm_pos : 0 < 1 - MO139876.s3 / 2 := by linarith
  have hprod_pos : 0 < (c : ℝ) * MO139876.s3 * (1 - MO139876.s3 / 2) := by
    have hs3_pos : 0 < MO139876.s3 := MO139876.s3_pos
    positivity
  linarith

import OMAReductions.R_Erdos982_erdos_982_R1_H2_R1_H1_R1

-- Step Erdos982.erdos_982.R1.H2.R1.H1.R1.H1
-- Credit: @sprajs

/-! Erdős #982, convex 12-gons: the smallest enclosing circle in elementary form.

Let `O` minimise `z ↦ max_i |z - p i|` (compactness), `R` the minimum and `T` the vertices at distance `R`. Then `O`
lies in the convex hull of `p '' T` (otherwise a separating direction decreases the maximum). By Carathéodory `O` is
a positive combination of two or three points of `p '' T`. A vertex `x` beyond a chord `a b` of the circle (as seen
from `O`) and inside the disc sees the chord at a non-acute angle (`cap_inner`). -/

open private E982C.o3 E982C.d2 from OMAReductions.R_Erdos982_erdos_982_R1

open EuclideanGeometry

namespace SEC982

/-- The cap lemma in coordinates centred at the circle: `u, v` on the circle, `y` in the disc, the centre weakly on
the left of `u v` and `y` weakly on the right. -/
private theorem capG0 (u0 u1 v0 v1 y0 y1 R : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = R ^ 2) (hv : v0 ^ 2 + v1 ^ 2 = R ^ 2)
    (hy : y0 ^ 2 + y1 ^ 2 ≤ R ^ 2) (hne : u0 ≠ v0 ∨ u1 ≠ v1) (hk : 0 ≤ u1 * v0 - u0 * v1)
    (hs : (u0 - v0) * (y1 - v1) - (u1 - v1) * (y0 - v0) ≤ 0) :
    (u0 - y0) * (v0 - y0) + (u1 - y1) * (v1 - y1) ≤ 0 := by
  have hD : 0 ≤ (y0 - u0) * (u0 + v0) + (y1 - u1) * (u1 + v1) := by
    rcases hk.eq_or_lt with hk0 | hkpos
    · have hM : 0 < (u0 - v0) ^ 2 + (u1 - v1) ^ 2 := by
        rcases hne with h | h
        · have := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
          nlinarith [sq_nonneg (u1 - v1)]
        · have := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
          nlinarith [sq_nonneg (u0 - v0)]
      have hNM : ((u0 + v0) ^ 2 + (u1 + v1) ^ 2) * ((u0 - v0) ^ 2 + (u1 - v1) ^ 2) =
          4 * (u1 * v0 - u0 * v1) ^ 2 + ((u0 ^ 2 + u1 ^ 2) - (v0 ^ 2 + v1 ^ 2)) ^ 2 := by ring
      rw [← hk0, hu, hv] at hNM
      have hNM' : ((u0 + v0) ^ 2 + (u1 + v1) ^ 2) * ((u0 - v0) ^ 2 + (u1 - v1) ^ 2) = 0 := by
        rw [hNM]; ring
      have hN0 : (u0 + v0) ^ 2 + (u1 + v1) ^ 2 = 0 := by
        rcases mul_eq_zero.mp hNM' with h | h
        · exact h
        · linarith
      have h1 : u0 + v0 = 0 := by nlinarith [sq_nonneg (u0 + v0), sq_nonneg (u1 + v1)]
      have h2 : u1 + v1 = 0 := by nlinarith [sq_nonneg (u0 + v0), sq_nonneg (u1 + v1)]
      rw [h1, h2]
      simp
    · have hid : 2 * (u1 * v0 - u0 * v1) * ((y0 - u0) * (u0 + v0) + (y1 - u1) * (u1 + v1)) =
          -(((u0 - v0) * (y1 - v1) - (u1 - v1) * (y0 - v0)) * ((u0 + v0) ^ 2 + (u1 + v1) ^ 2)) +
            (u0 * v1 + u0 * y1 - u1 * v0 - u1 * y0 + v0 * y1 - v1 * y0) *
              ((u0 ^ 2 + u1 ^ 2) - (v0 ^ 2 + v1 ^ 2)) := by ring
      rw [hu, hv, sub_self, mul_zero, add_zero] at hid
      have hN : 0 ≤ (u0 + v0) ^ 2 + (u1 + v1) ^ 2 := by positivity
      have hpos : 0 ≤ 2 * (u1 * v0 - u0 * v1) * ((y0 - u0) * (u0 + v0) + (y1 - u1) * (u1 + v1)) := by
        rw [hid]
        nlinarith [mul_nonneg (neg_nonneg.mpr hs) hN]
      by_contra hneg
      push Not at hneg
      nlinarith [mul_pos hkpos (neg_pos.mpr hneg)]
  have e : (u0 - y0) * (v0 - y0) + (u1 - y1) * (v1 - y1) =
      (y0 ^ 2 + y1 ^ 2) - (u0 ^ 2 + u1 ^ 2) - ((y0 - u0) * (u0 + v0) + (y1 - u1) * (u1 + v1)) := by ring
  rw [e]
  linarith

private theorem inner_coord (a b x : ℝ²) :
    inner ℝ (a - x) (b - x) = (a 0 - x 0) * (b 0 - x 0) + (a 1 - x 1) * (b 1 - x 1) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private theorem d2_of_dist_eq {O a : ℝ²} {R : ℝ} (h : dist O a = R) : E982C.d2 O a = R ^ 2 := by
  rw [← h, E982C.dist_eq_sqrt_d2, Real.sq_sqrt (E982C.d2_nonneg _ _)]

private theorem d2_of_dist_le {O a : ℝ²} {R : ℝ} (h : dist O a ≤ R) : E982C.d2 O a ≤ R ^ 2 := by
  rw [E982C.dist_eq_sqrt_d2] at h
  exact (Real.sqrt_le_left (le_trans (Real.sqrt_nonneg _) h)).mp h

/-- The cap lemma: `a, b` on the circle of centre `O`, `x` in the disc, `O` weakly on the left of `a b` and `x`
weakly on the right: `x` sees `a b` at a non-acute angle. -/
private theorem cap_inner {a b x O : ℝ²} {R : ℝ} (ha : dist O a = R) (hb : dist O b = R) (hx : dist O x ≤ R)
    (hab : a ≠ b) (hO : 0 ≤ E982C.o3 a b O) (hxs : E982C.o3 a b x ≤ 0) : inner ℝ (a - x) (b - x) ≤ 0 := by
  have ha2 := d2_of_dist_eq ha
  have hb2 := d2_of_dist_eq hb
  have hx2 := d2_of_dist_le hx
  unfold E982C.d2 at ha2 hb2 hx2
  unfold E982C.o3 at hO hxs
  have hne : a 0 - O 0 ≠ b 0 - O 0 ∨ a 1 - O 1 ≠ b 1 - O 1 := by
    by_contra hcon
    push Not at hcon
    apply hab
    ext i
    fin_cases i
    · simpa using sub_left_injective hcon.1
    · simpa using sub_left_injective hcon.2
  have h := capG0 (a 0 - O 0) (a 1 - O 1) (b 0 - O 0) (b 1 - O 1) (x 0 - O 0) (x 1 - O 1) R
    (by linarith [show (a 0 - O 0) ^ 2 + (a 1 - O 1) ^ 2 = (O 0 - a 0) ^ 2 + (O 1 - a 1) ^ 2 by ring])
    (by linarith [show (b 0 - O 0) ^ 2 + (b 1 - O 1) ^ 2 = (O 0 - b 0) ^ 2 + (O 1 - b 1) ^ 2 by ring])
    (by linarith [show (x 0 - O 0) ^ 2 + (x 1 - O 1) ^ 2 = (O 0 - x 0) ^ 2 + (O 1 - x 1) ^ 2 by ring])
    hne (by linarith [show (a 1 - O 1) * (b 0 - O 0) - (a 0 - O 0) * (b 1 - O 1) =
      (a 0 - b 0) * (O 1 - b 1) - (a 1 - b 1) * (O 0 - b 0) by ring])
    (by linarith [show (a 0 - O 0 - (b 0 - O 0)) * (x 1 - O 1 - (b 1 - O 1)) -
      (a 1 - O 1 - (b 1 - O 1)) * (x 0 - O 0 - (b 0 - O 0)) =
      (a 0 - b 0) * (x 1 - b 1) - (a 1 - b 1) * (x 0 - b 0) by ring])
  rw [inner_coord]
  linarith [show (a 0 - O 0 - (x 0 - O 0)) * (b 0 - O 0 - (x 0 - O 0)) +
    (a 1 - O 1 - (x 1 - O 1)) * (b 1 - O 1 - (x 1 - O 1)) =
    (a 0 - x 0) * (b 0 - x 0) + (a 1 - x 1) * (b 1 - x 1) by ring]

/-- A centre minimising the largest distance to the points. -/
private theorem exists_center (p : Fin 12 → ℝ²) : ∃ O : ℝ², ∀ z : ℝ²,
    (Finset.univ.sup' Finset.univ_nonempty fun i => dist O (p i)) ≤
      Finset.univ.sup' Finset.univ_nonempty fun i => dist z (p i) := by
  have hcont : Continuous fun z : ℝ² => Finset.univ.sup' Finset.univ_nonempty fun i => dist z (p i) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => continuous_id.dist continuous_const
  have hlim : Filter.Tendsto (fun z : ℝ² => Finset.univ.sup' Finset.univ_nonempty fun i => dist z (p i))
      (Filter.cocompact ℝ²) Filter.atTop :=
    Filter.tendsto_atTop_mono (fun z => Finset.le_sup' (fun i => dist z (p i)) (Finset.mem_univ (0 : Fin 12)))
      (tendsto_dist_right_cocompact_atTop (p 0))
  exact hcont.exists_forall_le hlim

/-- At a minimising centre no direction `v` points strictly towards all the farthest points. -/
private theorem no_escape (p : Fin 12 → ℝ²) (O : ℝ²) (R : ℝ)
    (hR : R = Finset.univ.sup' Finset.univ_nonempty fun i => dist O (p i))
    (hmin : ∀ z : ℝ², R ≤ Finset.univ.sup' Finset.univ_nonempty fun i => dist z (p i)) (v : ℝ²) :
    ∃ i, dist O (p i) = R ∧ inner ℝ v (p i - O) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have hle : ∀ i, dist O (p i) ≤ R := fun i => hR ▸ Finset.le_sup' (fun i => dist O (p i)) (Finset.mem_univ i)
  have hR0 : 0 ≤ R := le_trans dist_nonneg (hle 0)
  have key : ∀ i, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), dist (O + t • v) (p i) < R := by
    intro i
    rcases (hle i).lt_or_eq with hlt | heq
    · have hc : Continuous fun t : ℝ => dist (O + t • v) (p i) := by fun_prop
      have h0 : (fun t : ℝ => dist (O + t • v) (p i)) 0 < R := by simpa using hlt
      exact (hc.continuousAt.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
    · have hs : 0 < inner ℝ v (p i - O) := hcon i heq
      have hc : Continuous fun t : ℝ => t * ‖v‖ ^ 2 := by fun_prop
      have h0 : (fun t : ℝ => t * ‖v‖ ^ 2) 0 < 2 * inner ℝ v (p i - O) := by simpa using hs
      have ev1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t * ‖v‖ ^ 2 < 2 * inner ℝ v (p i - O) :=
        (hc.continuousAt.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
      filter_upwards [ev1, self_mem_nhdsWithin] with t ht htpos
      have htpos' : 0 < t := htpos
      have hsq : dist (O + t • v) (p i) ^ 2 < R ^ 2 := by
        rw [dist_eq_norm, show O + t • v - p i = (O - p i) + t • v by abel, norm_add_sq_real, norm_smul,
          inner_smul_right, ← dist_eq_norm, heq, Real.norm_eq_abs, mul_pow, sq_abs]
        have e : inner ℝ (O - p i) v = - inner ℝ v (p i - O) := by
          rw [real_inner_comm, ← inner_neg_right, neg_sub]
        rw [e]
        nlinarith [mul_pos htpos' (sub_pos.mpr ht)]
      exact lt_of_pow_lt_pow_left₀ 2 hR0 hsq
  obtain ⟨t, ht⟩ := (Filter.eventually_all.mpr key).exists
  have := hmin (O + t • v)
  have hlt : (Finset.univ.sup' Finset.univ_nonempty fun i => dist (O + t • v) (p i)) < R :=
    (Finset.sup'_lt_iff _).mpr fun i _ => ht i
  linarith

/-- The centre lies in the convex hull of the farthest points. -/
private theorem center_mem_hull (p : Fin 12 → ℝ²) (O : ℝ²) (R : ℝ)
    (hesc : ∀ v : ℝ², ∃ i, dist O (p i) = R ∧ inner ℝ v (p i - O) ≤ 0) :
    O ∈ convexHull ℝ (p '' {i | dist O (p i) = R}) := by
  by_contra hO
  have hfin : (p '' {i | dist O (p i) = R}).Finite := (Set.toFinite _).image p
  obtain ⟨f, u, hfO, hfb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (hfin.isCompact_convexHull ℝ).isClosed hO
  obtain ⟨i, hi, hin⟩ := hesc ((InnerProductSpace.toDual ℝ ℝ²).symm f)
  rw [InnerProductSpace.toDual_symm_apply, map_sub] at hin
  have := hfb (p i) (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
  linarith

private theorem coord_three (O a b c : ℝ²) (wa wb wc : ℝ) (hO : O = wa • a + wb • b + wc • c) (k : Fin 2) :
    O k = wa * a k + wb * b k + wc * c k := by
  rw [hO]; simp

/-- The centre is a convex combination of three farthest vertices `a < b < c`. -/
private theorem of_three (p : Fin 12 → ℝ²) (hinj : Function.Injective p) (hp : IsCcwConvexPolygon p) (O : ℝ²)
    (R : ℝ) (hle : ∀ i, dist O (p i) ≤ R) {a b c : Fin 12} (hab : a < b) (hbc : b < c)
    (ha : dist O (p a) = R) (hb : dist O (p b) = R) (hc : dist O (p c) = R) {wa wb wc : ℝ} (hwa : 0 ≤ wa)
    (hwb : 0 ≤ wb) (hwc : 0 ≤ wc) (hsum : wa + wb + wc = 1) (hO : O = wa • p a + wb • p b + wc • p c) :
    ∃ a b c : Fin 12, a < b ∧ b ≤ c ∧ ∀ x : Fin 12,
      (a < x → x < b → inner ℝ (p a - p x) (p b - p x) ≤ 0) ∧
      (b < x → x < c → inner ℝ (p b - p x) (p c - p x) ≤ 0) ∧
      (x < a ∨ c < x → inner ℝ (p c - p x) (p a - p x) ≤ 0) := by
  have hΔ := E982C.o3_of_ccw hp hab hbc
  have h0 := coord_three O (p a) (p b) (p c) wa wb wc hO 0
  have h1 := coord_three O (p a) (p b) (p c) wa wb wc hO 1
  have hwa' : wa = 1 - wb - wc := by linarith
  have hOa : E982C.o3 (p a) (p b) O = wc * E982C.o3 (p a) (p b) (p c) := by
    unfold E982C.o3; rw [h0, h1, hwa']; ring
  have hOb : E982C.o3 (p b) (p c) O = wa * E982C.o3 (p a) (p b) (p c) := by
    unfold E982C.o3; rw [h0, h1, hwa']; ring
  have hOc : E982C.o3 (p c) (p a) O = wb * E982C.o3 (p a) (p b) (p c) := by
    unfold E982C.o3; rw [h0, h1, hwa']; ring
  refine ⟨a, b, c, hab, hbc.le, fun x => ⟨fun hax hxb => ?_, fun hbx hxc => ?_, fun hx => ?_⟩⟩
  · refine cap_inner ha hb (hle x) (hinj.ne hab.ne) (by rw [hOa]; positivity) ?_
    have := E982C.o3_of_ccw hp hax hxb
    have e := E982C.o3_swap (p a) (p x) (p b)
    linarith
  · refine cap_inner hb hc (hle x) (hinj.ne hbc.ne) (by rw [hOb]; positivity) ?_
    have := E982C.o3_of_ccw hp hbx hxc
    have e := E982C.o3_swap (p b) (p x) (p c)
    linarith
  · refine cap_inner hc ha (hle x) (hinj.ne (hab.trans hbc).ne') (by rw [hOc]; positivity) ?_
    rcases hx with hx | hx
    · have := E982C.o3_of_ccw hp hx (hab.trans hbc)
      have e : E982C.o3 (p c) (p a) (p x) = - E982C.o3 (p x) (p a) (p c) := by unfold E982C.o3; ring
      linarith
    · have := E982C.o3_of_ccw hp (hab.trans hbc) hx
      have e : E982C.o3 (p c) (p a) (p x) = - E982C.o3 (p a) (p c) (p x) := by unfold E982C.o3; ring
      linarith

/-- The centre is a combination of two farthest vertices `a < b` (so it is their midpoint). -/
private theorem of_two (p : Fin 12 → ℝ²) (hinj : Function.Injective p) (hp : IsCcwConvexPolygon p) (O : ℝ²)
    (R : ℝ) (hle : ∀ i, dist O (p i) ≤ R) {a b : Fin 12} (hab : a < b)
    (ha : dist O (p a) = R) (hb : dist O (p b) = R) {wa wb : ℝ} (hsum : wa + wb = 1)
    (hO : O = wa • p a + wb • p b) :
    ∃ a b c : Fin 12, a < b ∧ b ≤ c ∧ ∀ x : Fin 12,
      (a < x → x < b → inner ℝ (p a - p x) (p b - p x) ≤ 0) ∧
      (b < x → x < c → inner ℝ (p b - p x) (p c - p x) ≤ 0) ∧
      (x < a ∨ c < x → inner ℝ (p c - p x) (p a - p x) ≤ 0) := by
  have h0 : O 0 = wa * p a 0 + wb * p b 0 := by rw [hO]; simp
  have h1 : O 1 = wa * p a 1 + wb * p b 1 := by rw [hO]; simp
  have hwa' : wa = 1 - wb := by linarith
  have hOa : E982C.o3 (p a) (p b) O = 0 := by unfold E982C.o3; rw [h0, h1, hwa']; ring
  have hOb : E982C.o3 (p b) (p a) O = 0 := by unfold E982C.o3; rw [h0, h1, hwa']; ring
  refine ⟨a, b, b, hab, le_rfl, fun x => ⟨fun hax hxb => ?_, fun hbx hxb => absurd hbx (not_lt.mpr hxb.le),
    fun hx => ?_⟩⟩
  · refine cap_inner ha hb (hle x) (hinj.ne hab.ne) hOa.ge ?_
    have := E982C.o3_of_ccw hp hax hxb
    have e := E982C.o3_swap (p a) (p x) (p b)
    linarith
  · refine cap_inner hb ha (hle x) (hinj.ne hab.ne') hOb.ge ?_
    rcases hx with hx | hx
    · have := E982C.o3_of_ccw hp hx hab
      have e : E982C.o3 (p b) (p a) (p x) = - E982C.o3 (p x) (p a) (p b) := by unfold E982C.o3; ring
      linarith
    · have := E982C.o3_of_ccw hp hab hx
      have e : E982C.o3 (p b) (p a) (p x) = - E982C.o3 (p a) (p b) (p x) := by unfold E982C.o3; ring
      linarith

/-- Three distinct farthest vertices, in any order. -/
private theorem of_three_any (p : Fin 12 → ℝ²) (hinj : Function.Injective p) (hp : IsCcwConvexPolygon p) (O : ℝ²)
    (R : ℝ) (hle : ∀ i, dist O (p i) ≤ R) {a b c : Fin 12} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : dist O (p a) = R) (hb : dist O (p b) = R) (hc : dist O (p c) = R) {wa wb wc : ℝ} (hwa : 0 ≤ wa)
    (hwb : 0 ≤ wb) (hwc : 0 ≤ wc) (hsum : wa + wb + wc = 1) (hO : O = wa • p a + wb • p b + wc • p c) :
    ∃ a b c : Fin 12, a < b ∧ b ≤ c ∧ ∀ x : Fin 12,
      (a < x → x < b → inner ℝ (p a - p x) (p b - p x) ≤ 0) ∧
      (b < x → x < c → inner ℝ (p b - p x) (p c - p x) ≤ 0) ∧
      (x < a ∨ c < x → inner ℝ (p c - p x) (p a - p x) ≤ 0) := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3
  · exact of_three p hinj hp O R hle h1 h2 ha hb hc hwa hwb hwc hsum hO
  · exact absurd (h1.trans h2) (not_lt.mpr h3.le)
  · exact of_three p hinj hp O R hle h3 h2 ha hc hb hwa hwc hwb (by linarith) (by rw [hO]; abel)
  · exact of_three p hinj hp O R hle h3 h1 hc ha hb hwc hwa hwb (by linarith) (by rw [hO]; abel)
  · exact of_three p hinj hp O R hle h1 h3 hb ha hc hwb hwa hwc (by linarith) (by rw [hO]; abel)
  · exact of_three p hinj hp O R hle h2 h3 hb hc ha hwb hwc hwa (by linarith) (by rw [hO]; abel)
  · exact absurd (h2.trans h1) (not_lt.mpr h3.le)
  · exact of_three p hinj hp O R hle h2 h1 hc hb ha hwc hwb hwa (by linarith) (by rw [hO]; abel)

end SEC982

theorem OMA.solution : OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.H1 := by
  intro p hinj hp
  obtain ⟨O, hmin⟩ := SEC982.exists_center p
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Finset.univ.sup' Finset.univ_nonempty fun i => dist O (p i) := ⟨_, rfl⟩
  have hle : ∀ i, dist O (p i) ≤ R := fun i =>
    hR ▸ Finset.le_sup' (fun i => dist O (p i)) (Finset.mem_univ i)
  have hhull := SEC982.center_mem_hull p O R (SEC982.no_escape p O R hR (fun z => hR ▸ hmin z))
  obtain ⟨ι, hfi, z, w, hz, hai, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hhull
  have hcard : Fintype.card ι ≤ 3 := by
    have h1 := hai.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ 2 := by
      have := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
      simpa using this
    omega
  have hsel : ∀ j, ∃ t : Fin 12, dist O (p t) = R ∧ p t = z j := fun j => by
    obtain ⟨t, ht, he⟩ := hz ⟨j, rfl⟩
    exact ⟨t, ht, he⟩
  choose t ht1 ht2 using hsel
  have htinj : Function.Injective t := fun i j h => hai.injective (by rw [← ht2 i, ← ht2 j, h])
  obtain ⟨k, ⟨e⟩⟩ : ∃ k, Nonempty (ι ≃ Fin k) := ⟨_, ⟨Fintype.equivFin ι⟩⟩
  have hk : k ≤ 3 := by
    have := Fintype.card_congr e
    simp at this
    omega
  have hW1 : ∑ j : Fin k, w (e.symm j) = 1 := by rw [Equiv.sum_comp e.symm w]; exact hw1
  have hWz : ∑ j : Fin k, w (e.symm j) • p (t (e.symm j)) = O := by
    rw [← hwz, ← Equiv.sum_comp e.symm (fun i => w i • z i)]
    exact Finset.sum_congr rfl fun j _ => by rw [ht2]
  have hTinj : Function.Injective fun j : Fin k => t (e.symm j) := htinj.comp e.symm.injective
  interval_cases k
  · simp at hW1
  · simp only [Fin.sum_univ_one] at hW1 hWz
    rw [hW1, one_smul] at hWz
    have hR0 : R = 0 := by rw [← ht1 (e.symm 0), ← hWz, dist_self]
    have h0 : p 0 = O := by
      have := hle 0
      rw [hR0] at this
      exact (dist_le_zero.mp this).symm
    have h1 : p 1 = O := by
      have := hle 1
      rw [hR0] at this
      exact (dist_le_zero.mp this).symm
    exact absurd (hinj (h0.trans h1.symm)) (by decide)
  · simp only [Fin.sum_univ_two] at hW1 hWz
    have hne : t (e.symm 0) ≠ t (e.symm 1) := fun h => absurd (hTinj h) (by decide)
    rcases lt_or_gt_of_ne hne with h | h
    · exact SEC982.of_two p hinj hp O R hle h (ht1 _) (ht1 _) hW1 hWz.symm
    · exact SEC982.of_two p hinj hp O R hle h (ht1 _) (ht1 _) (wa := w (e.symm 1)) (wb := w (e.symm 0))
        (by linarith) (by rw [← hWz]; abel)
  · simp only [Fin.sum_univ_three] at hW1 hWz
    exact SEC982.of_three_any p hinj hp O R hle (fun h => absurd (hTinj h) (by decide))
      (fun h => absurd (hTinj h) (by decide)) (fun h => absurd (hTinj h) (by decide)) (ht1 _) (ht1 _) (ht1 _)
      (hw _).le (hw _).le (hw _).le hW1 hWz.symm

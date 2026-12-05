import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R3

/-!
# Projective Chart Normalization for Three Noncollinear Anchors

Given three noncollinear anchors `u, v, r ∈ V`, we send the line `line[ℝ, u, v]` to infinity
and `r` to the origin via barycentric coordinates `(x, y, z)` relative to `(u, v, r)` and the
projective map `f(p) = (x(p) / z(p), y(p) / z(p))`. Deleting the at most four points of `V` on
`line[ℝ, u, v]` preserves five-free noncollinearity, turns the pencils at `v`, `u`, and `r` into
vertical lines, horizontal lines, and radial lines through the origin, preserves all but at most
four four-point lines through each surviving point, and yields an injective partial permutation
under three successive fiber sections.
-/

namespace ProjectiveChartR4H2R4H2R3H2

open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R4 (four_points line_through)

private noncomputable def mkPt (a b : ℝ) : ℝ² :=
  a • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : ℝ²) +
    b • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : ℝ²)

private lemma mkPt_zero (a b : ℝ) : mkPt a b 0 = a := by
  simp [mkPt]

private lemma mkPt_one (a b : ℝ) : mkPt a b 1 = b := by
  simp [mkPt]

private lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma mkPt_zero_zero : mkPt 0 0 = (0 : ℝ²) :=
  r2_ext (by simp [mkPt]) (by simp [mkPt])

private def det2 (a b : ℝ²) : ℝ := a 0 * b 1 - a 1 * b 0

private lemma lineMap_coord (a b : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b t) i = t * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

private lemma mem_line_iff_det2 {a b q : ℝ²} (hab : a ≠ b) :
    q ∈ line[ℝ, a, b] ↔ det2 (b - a) (q - a) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [det2, PiLp.sub_apply, lineMap_coord]
    ring
  · intro hd
    have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hab (r2_ext (by linarith) (by linarith))
    simp only [det2, PiLp.sub_apply] at hd
    rcases hne with h0 | h1
    · refine ⟨(q 0 - a 0) / (b 0 - a 0), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]
        field_simp
        ring
      · rw [lineMap_coord]
        have hmul : (q 0 - a 0) * (b 1 - a 1) = (b 0 - a 0) * (q 1 - a 1) := by linarith
        field_simp
        linarith
    · refine ⟨(q 1 - a 1) / (b 1 - a 1), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]
        have hmul : (b 0 - a 0) * (q 1 - a 1) = (q 0 - a 0) * (b 1 - a 1) := by linarith
        field_simp
        linarith
      · rw [lineMap_coord]
        field_simp
        ring

private lemma collinear_iff_det2 (S : Set ℝ²) :
    Collinear ℝ S ↔ ∀ p ∈ S, ∀ q ∈ S, ∀ s ∈ S, det2 (q - p) (s - p) = 0 := by
  constructor
  · intro hcol p hp q hq s hs
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p0, w, hw⟩ := hcol
    obtain ⟨tp, rfl⟩ := hw p hp
    obtain ⟨tq, rfl⟩ := hw q hq
    obtain ⟨ts, rfl⟩ := hw s hs
    simp only [det2, vadd_eq_add, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro hdet
    by_cases hsub : S.Subsingleton
    · rw [collinear_iff_exists_forall_eq_smul_vadd]
      rcases S.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
      · exact ⟨0, 0, by simp⟩
      · exact ⟨p0, 0, fun p hp => ⟨0, by rw [zero_smul, zero_vadd, hsub hp hp0]⟩⟩
    · rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨p, hp, q, hq, hpq⟩ := hsub
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p, q - p, fun s hs => ?_⟩
      have hmem : s ∈ line[ℝ, p, q] := (mem_line_iff_det2 hpq).mpr (hdet p hp q hq s hs)
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
      refine ⟨t, ?_⟩
      rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub]

private lemma card_filter_line_le_four {V : Finset ℝ²} (h5 : NonCollinearFor 5 (V : Set ℝ²))
    {a b : ℝ²} (hab : a ≠ b) :
    (V.filter (fun q => q ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hgt
  obtain ⟨S5, hS5_sub, hS5_card⟩ :=
    Finset.exists_subset_card_eq (show 5 ≤ (V.filter (fun q => q ∈ line[ℝ, a, b])).card by omega)
  have hS5V : (S5 : Set ℝ²) ⊆ (V : Set ℝ²) := fun x hx =>
    (Finset.mem_filter.mp (hS5_sub hx)).1
  have hS5_ncard : (S5 : Set ℝ²).ncard = 5 := by
    rw [Set.ncard_coe_finset, hS5_card]
  have hS5_col : Collinear ℝ (S5 : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b - a, fun x hx => ?_⟩
    have hxL : x ∈ line[ℝ, a, b] := (Finset.mem_filter.mp (hS5_sub hx)).2
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
    refine ⟨t, ?_⟩
    rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub]
  exact h5 (S5 : Set ℝ²) hS5V S5.finite_toSet hS5_ncard hS5_col

private def Δ (u v r : ℝ²) : ℝ := det2 (u - r) (v - r)

private lemma delta_ne_zero {u v r : ℝ²} (htri : ¬ Collinear ℝ ({u, v, r} : Set ℝ²)) :
    Δ u v r ≠ 0 := by
  intro h0
  apply htri
  rw [collinear_iff_det2]
  intro p hp q hq s hs
  have hΔ : (u 0 - r 0) * (v 1 - r 1) - (u 1 - r 1) * (v 0 - r 0) = 0 := by
    simpa [Δ, det2, PiLp.sub_apply] using h0
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq hs
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    rcases hs with rfl | rfl | rfl <;>
    simp only [det2, PiLp.sub_apply] <;> linarith

private lemma ne_of_delta_ne_zero {u v r : ℝ²} (hΔ : Δ u v r ≠ 0) :
    u ≠ v ∧ u ≠ r ∧ v ≠ r := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; apply hΔ; simp [Δ, det2, PiLp.sub_apply]; ring
  · rintro rfl; apply hΔ; simp [Δ, det2, PiLp.sub_apply]
  · rintro rfl; apply hΔ; simp [Δ, det2, PiLp.sub_apply]

private noncomputable def bx (u v r p : ℝ²) : ℝ := det2 (p - r) (v - r) / Δ u v r
private noncomputable def by_ (u v r p : ℝ²) : ℝ := det2 (u - r) (p - r) / Δ u v r
private noncomputable def bz (u v r p : ℝ²) : ℝ := 1 - bx u v r p - by_ u v r p

private lemma reconstruct {u v r : ℝ²} (hΔ : Δ u v r ≠ 0) (p : ℝ²) :
    p 0 = r 0 + bx u v r p * (u 0 - r 0) + by_ u v r p * (v 0 - r 0) ∧
    p 1 = r 1 + bx u v r p * (u 1 - r 1) + by_ u v r p * (v 1 - r 1) := by
  have h0 : Δ u v r * (r 0 + bx u v r p * (u 0 - r 0) + by_ u v r p * (v 0 - r 0)) =
      Δ u v r * p 0 := by
    have hmul_x : Δ u v r * (bx u v r p * (u 0 - r 0)) = det2 (p - r) (v - r) * (u 0 - r 0) := by
      rw [← mul_assoc, bx, mul_div_cancel₀ _ hΔ]
    have hmul_y : Δ u v r * (by_ u v r p * (v 0 - r 0)) = det2 (u - r) (p - r) * (v 0 - r 0) := by
      rw [← mul_assoc, by_, mul_div_cancel₀ _ hΔ]
    rw [mul_add, mul_add, hmul_x, hmul_y]
    simp only [Δ, det2, PiLp.sub_apply]
    ring
  have h1 : Δ u v r * (r 1 + bx u v r p * (u 1 - r 1) + by_ u v r p * (v 1 - r 1)) =
      Δ u v r * p 1 := by
    have hmul_x : Δ u v r * (bx u v r p * (u 1 - r 1)) = det2 (p - r) (v - r) * (u 1 - r 1) := by
      rw [← mul_assoc, bx, mul_div_cancel₀ _ hΔ]
    have hmul_y : Δ u v r * (by_ u v r p * (v 1 - r 1)) = det2 (u - r) (p - r) * (v 1 - r 1) := by
      rw [← mul_assoc, by_, mul_div_cancel₀ _ hΔ]
    rw [mul_add, mul_add, hmul_x, hmul_y]
    simp only [Δ, det2, PiLp.sub_apply]
    ring
  exact ⟨(mul_left_cancel₀ hΔ h0).symm, (mul_left_cancel₀ hΔ h1).symm⟩

private lemma bary_r {u v r : ℝ²} :
    bx u v r r = 0 ∧ by_ u v r r = 0 ∧ bz u v r r = 1 := by
  simp [bx, by_, bz, det2]

private lemma bary_u {u v r : ℝ²} (hΔ : Δ u v r ≠ 0) :
    bx u v r u = 1 ∧ by_ u v r u = 0 ∧ bz u v r u = 0 := by
  have hx : bx u v r u = 1 := div_self hΔ
  have hy : by_ u v r u = 0 := by
    simp only [by_, det2, PiLp.sub_apply]
    have : (u 0 - r 0) * (u 1 - r 1) - (u 1 - r 1) * (u 0 - r 0) = 0 := by ring
    rw [this, zero_div]
  refine ⟨hx, hy, ?_⟩
  simp [bz, hx, hy]

private lemma bary_v {u v r : ℝ²} (hΔ : Δ u v r ≠ 0) :
    bx u v r v = 0 ∧ by_ u v r v = 1 ∧ bz u v r v = 0 := by
  have hx : bx u v r v = 0 := by
    simp only [bx, det2, PiLp.sub_apply]
    have : (v 0 - r 0) * (v 1 - r 1) - (v 1 - r 1) * (v 0 - r 0) = 0 := by ring
    rw [this, zero_div]
  have hy : by_ u v r v = 1 := div_self hΔ
  refine ⟨hx, hy, ?_⟩
  simp [bz, hx, hy]

private lemma det2_eq_bary {u v r : ℝ²} (hΔ : Δ u v r ≠ 0) (p q s : ℝ²) :
    det2 (q - p) (s - p) =
      Δ u v r * ((bx u v r q - bx u v r p) * (by_ u v r s - by_ u v r p) -
        (by_ u v r q - by_ u v r p) * (bx u v r s - bx u v r p)) := by
  obtain ⟨hp0, hp1⟩ := reconstruct hΔ p
  obtain ⟨hq0, hq1⟩ := reconstruct hΔ q
  obtain ⟨hs0, hs1⟩ := reconstruct hΔ s
  simp only [det2, Δ, PiLp.sub_apply]
  rw [hp0, hp1, hq0, hq1, hs0, hs1]
  ring

private lemma bz_eq_zero_iff {u v r : ℝ²} (hΔ : Δ u v r ≠ 0) (p : ℝ²) :
    bz u v r p = 0 ↔ p ∈ line[ℝ, u, v] := by
  have huv : u ≠ v := (ne_of_delta_ne_zero hΔ).1
  rw [mem_line_iff_det2 huv, det2_eq_bary hΔ u v p]
  obtain ⟨hxu, hyu, _⟩ := bary_u hΔ
  obtain ⟨hxv, hyv, _⟩ := bary_v hΔ
  rw [hxu, hyu, hxv, hyv]
  simp only [mul_eq_zero, hΔ, false_or, bz]
  constructor <;> intro h <;> linarith

private noncomputable def chart (u v r p : ℝ²) : ℝ² :=
  mkPt (bx u v r p / bz u v r p) (by_ u v r p / bz u v r p)

private lemma chart_zero (u v r p : ℝ²) : chart u v r p 0 = bx u v r p / bz u v r p :=
  mkPt_zero _ _

private lemma chart_one (u v r p : ℝ²) : chart u v r p 1 = by_ u v r p / bz u v r p :=
  mkPt_one _ _

private lemma chart_r (u v r : ℝ²) : chart u v r r = (0 : ℝ²) := by
  obtain ⟨hx, hy, hz⟩ := bary_r (u := u) (v := v) (r := r)
  simp [chart, hx, hy, hz, mkPt_zero_zero]

private lemma chart_injOn {u v r : ℝ²} (hΔ : Δ u v r ≠ 0) :
    Set.InjOn (chart u v r) {p : ℝ² | bz u v r p ≠ 0} := by
  intro p hp q hq heq
  have h0 : bx u v r p / bz u v r p = bx u v r q / bz u v r q := by
    have := congrArg (fun w : ℝ² => w 0) heq
    simpa [chart_zero] using this
  have h1 : by_ u v r p / bz u v r p = by_ u v r q / bz u v r q := by
    have := congrArg (fun w : ℝ² => w 1) heq
    simpa [chart_one] using this
  have hinv_p : 1 + bx u v r p / bz u v r p + by_ u v r p / bz u v r p = 1 / bz u v r p := by
    have hz : bz u v r p ≠ 0 := hp
    dsimp [bz] at hz ⊢
    field_simp [hz]
    ring
  have hinv_q : 1 + bx u v r q / bz u v r q + by_ u v r q / bz u v r q = 1 / bz u v r q := by
    have hz : bz u v r q ≠ 0 := hq
    dsimp [bz] at hz ⊢
    field_simp [hz]
    ring
  have hinv : 1 / bz u v r p = 1 / bz u v r q := by rw [← hinv_p, ← hinv_q, h0, h1]
  have hz_eq : bz u v r p = bz u v r q := by
    have hp' : bz u v r p ≠ 0 := hp
    have hq' : bz u v r q ≠ 0 := hq
    field_simp [hp', hq'] at hinv
    linarith
  have hx_eq : bx u v r p = bx u v r q := by
    rw [hz_eq] at h0
    have hq' : bz u v r q ≠ 0 := hq
    exact (div_left_inj' hq').mp h0
  have hy_eq : by_ u v r p = by_ u v r q := by
    rw [hz_eq] at h1
    have hq' : bz u v r q ≠ 0 := hq
    exact (div_left_inj' hq').mp h1
  obtain ⟨hp0, hp1⟩ := reconstruct hΔ p
  obtain ⟨hq0, hq1⟩ := reconstruct hΔ q
  exact r2_ext (by rw [hp0, hq0, hx_eq, hy_eq]) (by rw [hp1, hq1, hx_eq, hy_eq])

private lemma det2_chart {u v r : ℝ²} (hΔ : Δ u v r ≠ 0) {p q s : ℝ²}
    (hp : bz u v r p ≠ 0) (hq : bz u v r q ≠ 0) (hs : bz u v r s ≠ 0) :
    det2 (q - p) (s - p) =
      Δ u v r * bz u v r p * bz u v r q * bz u v r s *
        det2 (chart u v r q - chart u v r p) (chart u v r s - chart u v r p) := by
  rw [det2_eq_bary hΔ p q s]
  simp only [det2, PiLp.sub_apply, chart_zero, chart_one]
  set xp := bx u v r p; set yp := by_ u v r p
  set xq := bx u v r q; set yq := by_ u v r q
  set xs := bx u v r s; set ys := by_ u v r s
  have hzp : bz u v r p = 1 - xp - yp := rfl
  have hzq : bz u v r q = 1 - xq - yq := rfl
  have hzs : bz u v r s = 1 - xs - ys := rfl
  field_simp [hp, hq, hs]
  rw [hzp, hzq, hzs]
  ring

private lemma chart_zero_eq_iff {u v r : ℝ²} (hΔ : Δ u v r ≠ 0) {p q : ℝ²}
    (hp : bz u v r p ≠ 0) (hq : bz u v r q ≠ 0) :
    chart u v r q 0 = chart u v r p 0 ↔ q ∈ line[ℝ, v, p] := by
  have hvp : v ≠ p := by
    rintro rfl
    exact hp (bary_v hΔ).2.2
  rw [mem_line_iff_det2 hvp, det2_eq_bary hΔ v p q]
  obtain ⟨hxv, hyv, _⟩ := bary_v hΔ
  rw [hxv, hyv]
  simp only [chart_zero, mul_eq_zero, hΔ, false_or]
  rw [div_eq_div_iff hq hp]
  simp only [bz]
  constructor <;> intro h <;> linarith

private lemma chart_one_eq_iff {u v r : ℝ²} (hΔ : Δ u v r ≠ 0) {p q : ℝ²}
    (hp : bz u v r p ≠ 0) (hq : bz u v r q ≠ 0) :
    chart u v r q 1 = chart u v r p 1 ↔ q ∈ line[ℝ, u, p] := by
  have hup : u ≠ p := by
    rintro rfl
    exact hp (bary_u hΔ).2.2
  rw [mem_line_iff_det2 hup, det2_eq_bary hΔ u p q]
  obtain ⟨hxu, hyu, _⟩ := bary_u hΔ
  rw [hxu, hyu]
  simp only [chart_one, mul_eq_zero, hΔ, false_or]
  rw [div_eq_div_iff hq hp]
  simp only [bz]
  constructor <;> intro h <;> linarith

private lemma chart_radial_eq_iff {u v r : ℝ²} (hΔ : Δ u v r ≠ 0) {p q : ℝ²}
    (hp : bz u v r p ≠ 0) (hq : bz u v r q ≠ 0) (hrp : r ≠ p) :
    chart u v r q 1 * chart u v r p 0 = chart u v r q 0 * chart u v r p 1 ↔
      q ∈ line[ℝ, r, p] := by
  rw [mem_line_iff_det2 hrp, det2_eq_bary hΔ r p q]
  obtain ⟨hxr, hyr, _⟩ := bary_r (u := u) (v := v) (r := r)
  rw [hxr, hyr]
  simp only [chart_zero, chart_one, mul_eq_zero, hΔ, false_or]
  have hprod : bz u v r q * bz u v r p ≠ 0 := mul_ne_zero hq hp
  constructor
  · intro h
    have hmul : by_ u v r q * bx u v r p = bx u v r q * by_ u v r p := by
      field_simp [hp, hq] at h
      linarith
    linarith
  · intro h
    field_simp [hp, hq]
    linarith

private lemma chart_zero_ne_zero {u v r : ℝ²} (hΔ : Δ u v r ≠ 0) {p : ℝ²}
    (hp : bz u v r p ≠ 0) (hnrv : p ∉ line[ℝ, r, v]) :
    chart u v r p 0 ≠ 0 := by
  rw [chart_zero]
  refine div_ne_zero ?_ hp
  intro hx0
  apply hnrv
  have hrv : r ≠ v := (ne_of_delta_ne_zero hΔ).2.2.symm
  rw [mem_line_iff_det2 hrv, det2_eq_bary hΔ r v p]
  obtain ⟨hxr, hyr, _⟩ := bary_r (u := u) (v := v) (r := r)
  obtain ⟨hxv, hyv, _⟩ := bary_v hΔ
  rw [hxr, hyr, hxv, hyv, hx0]
  ring

private lemma chart_one_ne_zero {u v r : ℝ²} (hΔ : Δ u v r ≠ 0) {p : ℝ²}
    (hp : bz u v r p ≠ 0) (hnru : p ∉ line[ℝ, r, u]) :
    chart u v r p 1 ≠ 0 := by
  rw [chart_one]
  refine div_ne_zero ?_ hp
  intro hy0
  apply hnru
  have hru : r ≠ u := (ne_of_delta_ne_zero hΔ).2.1.symm
  rw [mem_line_iff_det2 hru, det2_eq_bary hΔ r u p]
  obtain ⟨hxr, hyr, _⟩ := bary_r (u := u) (v := v) (r := r)
  obtain ⟨hxu, hyu, _⟩ := bary_u hΔ
  rw [hxr, hyr, hxu, hyu, hy0]
  ring

private lemma fiber_section {α β : Type*} [DecidableEq β] (S : Finset α) (g : α → β) (c : ℕ)
    (hcap : ∀ t ∈ S.image g, (S.filter (fun x => g x = t)).card ≤ c) :
    ∃ Q ⊆ S, Set.InjOn g (Q : Set α) ∧ S.card ≤ c * Q.card := by
  have hsurj : Set.SurjOn g (S : Set α) ((S.image g : Finset β) : Set β) := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨x, hx, rfl⟩
  obtain ⟨Q, hQS, hinj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hsurj
  refine ⟨Q, hQS, hinj, ?_⟩
  have hcard_img : (S.image g).card = Q.card := by
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hmaps : Set.MapsTo g (S : Set α) ((S.image g : Finset β) : Set β) :=
    fun x hx => Finset.mem_image_of_mem g hx
  calc
    S.card = ∑ t ∈ S.image g, (S.filter (fun x => g x = t)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _t ∈ S.image g, c := Finset.sum_le_sum hcap
    _ = (S.image g).card * c := by simp
    _ = c * Q.card := by rw [hcard_img, mul_comm]

private lemma noncollinear_chart_image {V V' : Finset ℝ²} {u v r : ℝ²}
    (h5 : NonCollinearFor 5 (V : Set ℝ²)) (hΔ : Δ u v r ≠ 0)
    (hV'V : V' ⊆ V) (hV'z : ∀ p ∈ V', bz u v r p ≠ 0) :
    NonCollinearFor 5 ((V'.image (chart u v r) : Finset ℝ²) : Set ℝ²) := by
  intro S hS_sub hS_fin hS_ncard hS_col
  let f := chart u v r
  let S0 : Set ℝ² := (V' : Set ℝ²) ∩ f ⁻¹' S
  have hS0_sub_V' : S0 ⊆ (V' : Set ℝ²) := Set.inter_subset_left
  have hS0_sub_V : S0 ⊆ (V : Set ℝ²) := hS0_sub_V'.trans (Finset.coe_subset.mpr hV'V)
  have hS0_fin : S0.Finite := V'.finite_toSet.subset hS0_sub_V'
  have hS0_img : f '' S0 = S := by
    ext y
    constructor
    · rintro ⟨x, ⟨_, hxf⟩, rfl⟩
      exact hxf
    · intro hy
      have hyT : y ∈ ((V'.image f : Finset ℝ²) : Set ℝ²) := hS_sub hy
      rw [Finset.coe_image] at hyT
      obtain ⟨x, hxV', rfl⟩ := hyT
      exact ⟨x, ⟨hxV', hy⟩, rfl⟩
  have hinj : Set.InjOn f S0 :=
    (chart_injOn hΔ).mono (fun x hx => hV'z x hx.1)
  have hS0_ncard : S0.ncard = 5 := by
    rw [← hinj.ncard_image, hS0_img, hS_ncard]
  have hS0_col : Collinear ℝ S0 := by
    rw [collinear_iff_det2] at hS_col ⊢
    intro p hp q hq s hs
    have hfp : f p ∈ S := hp.2
    have hfq : f q ∈ S := hq.2
    have hfs : f s ∈ S := hs.2
    rw [det2_chart hΔ (hV'z p hp.1) (hV'z q hq.1) (hV'z s hs.1),
      hS_col (f p) hfp (f q) hfq (f s) hfs, mul_zero]
  exact h5 S0 hS0_sub_V hS0_fin hS0_ncard hS0_col

end ProjectiveChartR4H2R4H2R3H2

open EuclideanGeometry ProjectiveChartR4H2R4H2R3H2 OMA.R_Erdos101_erdos_101_R4 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3.H2 := by
  classical
  intro a ha
  refine ⟨a / 72, by positivity, Nat.ceil (40 / a) + 1, ?_⟩
  intro V W u v r A hN h5 hWV hu hv hr htri hWcard hA hpencils
  have hΔ : Δ u v r ≠ 0 := delta_ne_zero htri
  obtain ⟨huv, hur, hvr⟩ := ne_of_delta_ne_zero hΔ
  let f : ℝ² → ℝ² := chart u v r
  let D : Finset ℝ² := V.filter (fun p => bz u v r p = 0)
  let V' : Finset ℝ² := V.filter (fun p => bz u v r p ≠ 0)
  let T : Finset ℝ² := V'.image f
  have hD_eq : D = V.filter (fun p => p ∈ line[ℝ, u, v]) := by
    ext p
    simp [D, bz_eq_zero_iff hΔ]
  have hD_card : D.card ≤ 4 := by
    rw [hD_eq]
    exact card_filter_line_le_four h5 huv
  have hV'_sub : V' ⊆ V := Finset.filter_subset _ _
  have hV'_z : ∀ p ∈ V', bz u v r p ≠ 0 := fun p hp => (Finset.mem_filter.mp hp).2
  have hf_inj : Set.InjOn f (V' : Set ℝ²) :=
    (chart_injOn hΔ).mono (fun p hp => hV'_z p hp)
  have hT_card_eq : T.card = V'.card := Finset.card_image_of_injOn hf_inj
  have hV_split : D.card + V'.card = V.card := by
    simpa [D, V'] using Finset.card_filter_add_card_filter_not (s := V)
      (p := fun p => bz u v r p = 0)
  have hT_card_ge : V.card ≤ T.card + 4 := by omega
  have hT_card_le : T.card ≤ V.card := by omega
  have hrV' : r ∈ V' := by
    refine Finset.mem_filter.mpr ⟨hr, ?_⟩
    rw [(bary_r (u := u) (v := v) (r := r)).2.2]
    norm_num
  have h0T : (0 : ℝ²) ∈ T := by
    rw [← chart_r u v r]
    exact Finset.mem_image_of_mem f hrV'
  have hT5 : NonCollinearFor 5 (T : Set ℝ²) :=
    noncollinear_chart_image h5 hΔ hV'_sub hV'_z
  have huD : u ∈ D := Finset.mem_filter.mpr ⟨hu, (bary_u hΔ).2.2⟩
  have hvD : v ∈ D := Finset.mem_filter.mpr ⟨hv, (bary_v hΔ).2.2⟩
  let Bad : Finset ℝ² := D ∪ D.biUnion (fun d => V.filter (fun p => p ∈ line[ℝ, r, d]))
  have hBad_card : Bad.card ≤ 20 := by
    have hbi : (D.biUnion (fun d => V.filter (fun p => p ∈ line[ℝ, r, d]))).card ≤ 16 := by
      calc
        (D.biUnion (fun d => V.filter (fun p => p ∈ line[ℝ, r, d]))).card
            ≤ ∑ d ∈ D, (V.filter (fun p => p ∈ line[ℝ, r, d])).card := Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ D, 4 := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hrd : r ≠ d := by
            rintro rfl
            have hz0 : bz u v r r = 0 := (Finset.mem_filter.mp hd).2
            rw [(bary_r (u := u) (v := v) (r := r)).2.2] at hz0
            norm_num at hz0
          exact card_filter_line_le_four h5 hrd
        _ = D.card * 4 := by simp
        _ ≤ 4 * 4 := Nat.mul_le_mul_right 4 hD_card
        _ = 16 := by norm_num
    have hun := Finset.card_union_le D (D.biUnion (fun d => V.filter (fun p => p ∈ line[ℝ, r, d])))
    dsimp only [Bad]
    omega
  let Wg : Finset ℝ² := W \ Bad
  have hWg_sub_W : Wg ⊆ W := Finset.sdiff_subset
  have hWg_sub_V' : Wg ⊆ V' := by
    intro p hp
    have hpW : p ∈ W := (Finset.mem_sdiff.mp hp).1
    have hpNotBad : p ∉ Bad := (Finset.mem_sdiff.mp hp).2
    refine Finset.mem_filter.mpr ⟨hWV hpW, fun hz0 => ?_⟩
    exact hpNotBad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hWV hpW, hz0⟩))
  have hWg_not_radial : ∀ p ∈ Wg, ∀ d ∈ D, p ∉ line[ℝ, r, d] := by
    intro p hp d hd hmem
    have hpW : p ∈ W := (Finset.mem_sdiff.mp hp).1
    have hpNotBad : p ∉ Bad := (Finset.mem_sdiff.mp hp).2
    apply hpNotBad
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, hd, ?_⟩)
    exact Finset.mem_filter.mpr ⟨hWV hpW, hmem⟩
  have hWg_card : W.card ≤ Wg.card + 20 := by
    have hs : W.card ≤ Wg.card + Bad.card := by
      have := Finset.card_le_card (show W ⊆ Wg ∪ Bad from fun x hx => by
        by_cases hb : x ∈ Bad
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hb⟩))
      exact this.trans (Finset.card_union_le _ _)
    omega
  let P0 : Finset ℝ² := Wg.image f
  have hP0_sub_T : P0 ⊆ T := Finset.image_subset_image hWg_sub_V'
  have hP0_card : P0.card = Wg.card :=
    Finset.card_image_of_injOn (hf_inj.mono (Finset.coe_subset.mpr hWg_sub_V'))
  have hfib_props : ∀ w ∈ P0,
      w 0 ≠ 0 ∧ w 1 ≠ 0 ∧
      (T.filter (fun q => q 0 = w 0)).card = 3 ∧
      (T.filter (fun q => q 1 = w 1)).card = 3 ∧
      (T.filter (fun q => q 1 * w 0 = q 0 * w 1)).card = 4 := by
    intro w hw
    obtain ⟨p, hpWg, rfl⟩ := Finset.mem_image.mp hw
    have hpW : p ∈ W := hWg_sub_W hpWg
    have hpV' : p ∈ V' := hWg_sub_V' hpWg
    have hpz : bz u v r p ≠ 0 := hV'_z p hpV'
    have hpnru : p ∉ line[ℝ, r, u] := hWg_not_radial p hpWg u huD
    have hpnrv : p ∉ line[ℝ, r, v] := hWg_not_radial p hpWg v hvD
    have hrp : r ≠ p := fun h => hpnru (h ▸ left_mem_affineSpan_pair ℝ r u)
    have hup : u ≠ p := by rintro rfl; exact hpz (bary_u hΔ).2.2
    have hvp : v ≠ p := by rintro rfl; exact hpz (bary_v hΔ).2.2
    have h0ne : f p 0 ≠ 0 := chart_zero_ne_zero hΔ hpz hpnrv
    have h1ne : f p 1 ≠ 0 := chart_one_ne_zero hΔ hpz hpnru
    have hL_v : line[ℝ, v, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
      obtain ⟨L, hLA, hvL, hpL⟩ := (hpencils p hpW).1 v (by simp)
      rw [line_through (hA L hLA) hvL hpL hvp]
      exact hA L hLA
    have hL_u : line[ℝ, u, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
      obtain ⟨L, hLA, huL, hpL⟩ := (hpencils p hpW).1 u (by simp)
      rw [line_through (hA L hLA) huL hpL hup]
      exact hA L hLA
    have hL_r : line[ℝ, r, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
      obtain ⟨L, hLA, hrL, hpL⟩ := (hpencils p hpW).1 r (by simp)
      rw [line_through (hA L hLA) hrL hpL hrp]
      exact hA L hLA
    have hcol : (T.filter (fun q => q 0 = f p 0)).card = 3 := by
      have heq : T.filter (fun q => q 0 = f p 0) =
          (V'.filter (fun q => q ∈ line[ℝ, v, p])).image f := by
        ext y
        simp only [T, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨q, hqV', rfl⟩, hq0⟩
          exact ⟨q, ⟨hqV', (chart_zero_eq_iff hΔ hpz (hV'_z q hqV')).mp hq0⟩, rfl⟩
        · rintro ⟨q, ⟨hqV', hqL⟩, rfl⟩
          exact ⟨⟨q, hqV', rfl⟩, (chart_zero_eq_iff hΔ hpz (hV'_z q hqV')).mpr hqL⟩
      rw [heq, Finset.card_image_of_injOn (hf_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      have herase : V'.filter (fun q => q ∈ line[ℝ, v, p]) =
          (V.filter (fun q => q ∈ line[ℝ, v, p])).erase v := by
        ext q
        simp only [V', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hqV, hqz⟩, hqL⟩
          refine ⟨?_, hqV, hqL⟩
          rintro rfl
          exact hqz (bary_v hΔ).2.2
        · rintro ⟨hqv, hqV, hqL⟩
          refine ⟨⟨hqV, fun hqz => ?_⟩, hqL⟩
          have hq_uv : q ∈ line[ℝ, u, v] := (bz_eq_zero_iff hΔ q).mp hqz
          have hline_eq : line[ℝ, v, p] = line[ℝ, u, v] := by
            have e1 : line[ℝ, v, q] = line[ℝ, v, p] :=
              affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hqL hqv.symm
            have e2 : line[ℝ, v, q] = line[ℝ, u, v] :=
              affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) hq_uv hqv.symm
            exact e1.symm.trans e2
          exact hpz ((bz_eq_zero_iff hΔ p).mpr (hline_eq ▸ right_mem_affineSpan_pair ℝ v p))
      rw [herase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv, left_mem_affineSpan_pair ..⟩),
        four_points hL_v]
    have hrow : (T.filter (fun q => q 1 = f p 1)).card = 3 := by
      have heq : T.filter (fun q => q 1 = f p 1) =
          (V'.filter (fun q => q ∈ line[ℝ, u, p])).image f := by
        ext y
        simp only [T, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨q, hqV', rfl⟩, hq1⟩
          exact ⟨q, ⟨hqV', (chart_one_eq_iff hΔ hpz (hV'_z q hqV')).mp hq1⟩, rfl⟩
        · rintro ⟨q, ⟨hqV', hqL⟩, rfl⟩
          exact ⟨⟨q, hqV', rfl⟩, (chart_one_eq_iff hΔ hpz (hV'_z q hqV')).mpr hqL⟩
      rw [heq, Finset.card_image_of_injOn (hf_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      have herase : V'.filter (fun q => q ∈ line[ℝ, u, p]) =
          (V.filter (fun q => q ∈ line[ℝ, u, p])).erase u := by
        ext q
        simp only [V', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hqV, hqz⟩, hqL⟩
          refine ⟨?_, hqV, hqL⟩
          rintro rfl
          exact hqz (bary_u hΔ).2.2
        · rintro ⟨hqu, hqV, hqL⟩
          refine ⟨⟨hqV, fun hqz => ?_⟩, hqL⟩
          have hq_uv : q ∈ line[ℝ, u, v] := (bz_eq_zero_iff hΔ q).mp hqz
          have hline_eq : line[ℝ, u, p] = line[ℝ, u, v] := by
            have e1 : line[ℝ, u, q] = line[ℝ, u, p] :=
              affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hqL hqu.symm
            have e2 : line[ℝ, u, q] = line[ℝ, u, v] :=
              affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hq_uv hqu.symm
            exact e1.symm.trans e2
          exact hpz ((bz_eq_zero_iff hΔ p).mpr (hline_eq ▸ right_mem_affineSpan_pair ℝ u p))
      rw [herase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, left_mem_affineSpan_pair ..⟩),
        four_points hL_u]
    have hrad : (T.filter (fun q => q 1 * f p 0 = q 0 * f p 1)).card = 4 := by
      have heq : T.filter (fun q => q 1 * f p 0 = q 0 * f p 1) =
          (V'.filter (fun q => q ∈ line[ℝ, r, p])).image f := by
        ext y
        simp only [T, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨q, hqV', rfl⟩, hqr⟩
          exact ⟨q, ⟨hqV', (chart_radial_eq_iff hΔ hpz (hV'_z q hqV') hrp).mp hqr⟩, rfl⟩
        · rintro ⟨q, ⟨hqV', hqL⟩, rfl⟩
          exact ⟨⟨q, hqV', rfl⟩, (chart_radial_eq_iff hΔ hpz (hV'_z q hqV') hrp).mpr hqL⟩
      rw [heq, Finset.card_image_of_injOn (hf_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      have hsame : V'.filter (fun q => q ∈ line[ℝ, r, p]) =
          V.filter (fun q => q ∈ line[ℝ, r, p]) := by
        ext q
        simp only [V', Finset.mem_filter]
        constructor
        · rintro ⟨⟨hqV, _⟩, hqL⟩; exact ⟨hqV, hqL⟩
        · rintro ⟨hqV, hqL⟩
          refine ⟨⟨hqV, fun hqz => ?_⟩, hqL⟩
          have hqD : q ∈ D := Finset.mem_filter.mpr ⟨hqV, hqz⟩
          have hrq : r ≠ q := by
            rintro rfl
            rw [(bary_r (u := u) (v := v) (r := r)).2.2] at hqz
            norm_num at hqz
          have hline_eq : line[ℝ, r, q] = line[ℝ, r, p] :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hqL hrq
          exact hWg_not_radial p hpWg q hqD (hline_eq ▸ right_mem_affineSpan_pair ℝ r p)
      rw [hsame, four_points hL_r]
    exact ⟨h0ne, h1ne, hcol, hrow, hrad⟩
  obtain ⟨P1, hP1_sub, hP1_inj, hP1_card⟩ :=
    fiber_section P0 (fun w : ℝ² => w 0) 3 (by
      intro t ht
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
      have hle := Finset.card_le_card (Finset.filter_subset_filter (fun q : ℝ² => q 0 = w 0) hP0_sub_T)
      have h3 := (hfib_props w hw).2.2.1
      omega)
  obtain ⟨P2, hP2_sub, hP2_inj, hP2_card⟩ :=
    fiber_section P1 (fun w : ℝ² => w 1) 3 (by
      intro t ht
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
      have hle := Finset.card_le_card
        (Finset.filter_subset_filter (fun q : ℝ² => q 1 = w 1) (hP1_sub.trans hP0_sub_T))
      have h3 := (hfib_props w (hP1_sub hw)).2.2.2.1
      omega)
  obtain ⟨P, hP_sub, hP_inj, hP_card⟩ :=
    fiber_section P2 (fun w : ℝ² => w 1 / w 0) 4 (by
      intro t ht
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
      have hw0 : w 0 ≠ 0 := (hfib_props w (hP1_sub (hP2_sub hw))).1
      have hsub : P2.filter (fun q => q 1 / q 0 = w 1 / w 0) ⊆
          T.filter (fun q => q 1 * w 0 = q 0 * w 1) := by
        intro q hq
        obtain ⟨hqP2, hqrat⟩ := Finset.mem_filter.mp hq
        have hq0 : q 0 ≠ 0 := (hfib_props q (hP1_sub (hP2_sub hqP2))).1
        refine Finset.mem_filter.mpr ⟨hP0_sub_T (hP1_sub (hP2_sub hqP2)), ?_⟩
        linarith [(div_eq_div_iff hq0 hw0).mp hqrat]
      have h4 := (hfib_props w (hP1_sub (hP2_sub hw))).2.2.2.2
      exact (Finset.card_le_card hsub).trans (le_of_eq h4))
  have hP_sub_P0 : P ⊆ P0 := (hP_sub.trans hP2_sub).trans hP1_sub
  have hP_sub_T : P ⊆ T := hP_sub_P0.trans hP0_sub_T
  have h40_le : (40 : ℝ) ≤ a * (V.card : ℝ) := by
    have hN' : Nat.ceil (40 / a) ≤ V.card := by omega
    have hceil : 40 / a ≤ (V.card : ℝ) := (Nat.le_ceil (40 / a)).trans (by exact_mod_cast hN')
    linarith [(div_le_iff₀ ha).mp hceil]
  have hP_bound : a / 72 * (T.card : ℝ) ≤ (P.card : ℝ) := by
    have hP0_le_36P : P0.card ≤ 36 * P.card := by omega
    have hW_le : W.card ≤ 36 * P.card + 20 := by omega
    have hW_le_r : (W.card : ℝ) ≤ 36 * (P.card : ℝ) + 20 := by exact_mod_cast hW_le
    have hTV_r : (T.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hT_card_le
    nlinarith
  refine ⟨T, P, hT_card_ge, hP_sub_T, h0T, hT5, hP_bound,
    hP1_inj.mono (Finset.coe_subset.mpr (hP_sub.trans hP2_sub)),
    hP2_inj.mono (Finset.coe_subset.mpr hP_sub),
    hP_inj, fun w hw => hfib_props w (hP_sub_P0 hw), ?_⟩
  intro w hw
  obtain ⟨p, hpWg, rfl⟩ := Finset.mem_image.mp (hP_sub_P0 hw)
  have hpW : p ∈ W := hWg_sub_W hpWg
  have hpV' : p ∈ V' := hWg_sub_V' hpWg
  have hpz : bz u v r p ≠ 0 := hV'_z p hpV'
  let Ap : Finset (AffineSubspace ℝ ℝ²) := A.filter (fun L => p ∈ L)
  let Ag : Finset (AffineSubspace ℝ ℝ²) := Ap.filter (fun L => ∀ d ∈ D, d ∉ L)
  have hAp_bad : (Ap \ Ag).card ≤ 4 := by
    have hsub : Ap \ Ag ⊆ D.image (fun d => line[ℝ, p, d]) := by
      intro L hL
      obtain ⟨hLAp, hLnotAg⟩ := Finset.mem_sdiff.mp hL
      have hLA : L ∈ A := (Finset.mem_filter.mp hLAp).1
      have hpL : p ∈ L := (Finset.mem_filter.mp hLAp).2
      have hex : ∃ d ∈ D, d ∈ L := by
        by_contra hno
        push Not at hno
        exact hLnotAg (Finset.mem_filter.mpr ⟨hLAp, hno⟩)
      obtain ⟨d, hdD, hdL⟩ := hex
      have hpd : p ≠ d := by
        rintro rfl
        exact hpz (Finset.mem_filter.mp hdD).2
      exact Finset.mem_image.mpr ⟨d, hdD, line_through (hA L hLA) hpL hdL hpd⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hD_card)
  have hAg_sub_Ap : Ag ⊆ Ap := Finset.filter_subset _ _
  have hAp_card : Ap.card ≤ Ag.card + 4 := by
    have := Finset.card_sdiff_add_card_eq_card hAg_sub_Ap
    omega
  have hother : ∀ L ∈ Ag, ∃ q ∈ V', q ∈ L ∧ q ≠ p := by
    intro L hL
    have hLAp : L ∈ Ap := hAg_sub_Ap hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hLAp).1
    have h4 : (V.filter (fun q => q ∈ L)).card = 4 := four_points (hA L hLA)
    have hpos : 0 < ((V.filter (fun q => q ∈ L)).erase p).card := by
      have hpL : p ∈ V.filter (fun q => q ∈ L) :=
        Finset.mem_filter.mpr ⟨hWV hpW, (Finset.mem_filter.mp hLAp).2⟩
      rw [Finset.card_erase_of_mem hpL, h4]
      decide
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    obtain ⟨hqp, hqf⟩ := Finset.mem_erase.mp hq
    obtain ⟨hqV, hqL⟩ := Finset.mem_filter.mp hqf
    have hqz : bz u v r q ≠ 0 := fun hz0 =>
      (Finset.mem_filter.mp hL).2 q (Finset.mem_filter.mpr ⟨hqV, hz0⟩) hqL
    exact ⟨q, Finset.mem_filter.mpr ⟨hqV, hqz⟩, hqL, hqp⟩
  let qOf (L : AffineSubspace ℝ ℝ²) : ℝ² :=
    if hL : L ∈ Ag then (hother L hL).choose else p
  have hqOf_spec : ∀ L (hL : L ∈ Ag), qOf L ∈ V' ∧ qOf L ∈ L ∧ qOf L ≠ p := by
    intro L hL
    dsimp only [qOf]
    rw [dif_pos hL]
    exact (hother L hL).choose_spec
  have hdx_ne : ∀ L (hL : L ∈ Ag), f (qOf L) 0 - f p 0 ≠ 0 := by
    intro L hL h0
    obtain ⟨hqV', hqL, hqp⟩ := hqOf_spec L hL
    have hq_vp : qOf L ∈ line[ℝ, v, p] :=
      (chart_zero_eq_iff hΔ hpz (hV'_z (qOf L) hqV')).mp (sub_eq_zero.mp h0)
    have hLA : L ∈ A := (Finset.mem_filter.mp (hAg_sub_Ap hL)).1
    have hpL : p ∈ L := (Finset.mem_filter.mp (hAg_sub_Ap hL)).2
    have hline_eq : L = line[ℝ, v, p] := by
      have e1 : line[ℝ, p, qOf L] = L := line_through (hA L hLA) hpL hqL hqp.symm
      have e2 : line[ℝ, p, qOf L] = line[ℝ, v, p] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) hq_vp hqp.symm
      exact e1.symm.trans e2
    exact (Finset.mem_filter.mp hL).2 v hvD (hline_eq ▸ left_mem_affineSpan_pair ℝ v p)
  let slopeOf (L : AffineSubspace ℝ ℝ²) : ℝ :=
    (f (qOf L) 1 - f p 1) / (f (qOf L) 0 - f p 0)
  have hslope_inj : Set.InjOn slopeOf (Ag : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    obtain ⟨hq1V', hq1L, hq1p⟩ := hqOf_spec L1 hL1
    obtain ⟨hq2V', hq2L, hq2p⟩ := hqOf_spec L2 hL2
    have hd1 : f (qOf L1) 0 - f p 0 ≠ 0 := hdx_ne L1 hL1
    have hd2 : f (qOf L2) 0 - f p 0 ≠ 0 := hdx_ne L2 hL2
    have hdet_f : det2 (f (qOf L1) - f p) (f (qOf L2) - f p) = 0 := by
      have hcross := (div_eq_div_iff hd1 hd2).mp heq
      simp only [det2, PiLp.sub_apply]
      linarith
    have hdet_orig : det2 (qOf L1 - p) (qOf L2 - p) = 0 := by
      rw [det2_chart hΔ hpz (hV'_z _ hq1V') (hV'_z _ hq2V'), hdet_f, mul_zero]
    have hLA1 : L1 ∈ A := (Finset.mem_filter.mp (hAg_sub_Ap hL1)).1
    have hpL1 : p ∈ L1 := (Finset.mem_filter.mp (hAg_sub_Ap hL1)).2
    have hLA2 : L2 ∈ A := (Finset.mem_filter.mp (hAg_sub_Ap hL2)).1
    have hpL2 : p ∈ L2 := (Finset.mem_filter.mp (hAg_sub_Ap hL2)).2
    have hq2_in_L1 : qOf L2 ∈ L1 := by
      rw [← line_through (hA L1 hLA1) hpL1 hq1L hq1p.symm]
      exact (mem_line_iff_det2 hq1p.symm).mpr hdet_orig
    exact (line_through (hA L1 hLA1) hpL1 hq2_in_L1 hq2p.symm).symm.trans
      (line_through (hA L2 hLA2) hpL2 hq2L hq2p.symm)
  refine ⟨Ag.image slopeOf, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hslope_inj]
    have hAp_ge : a * (V.card : ℝ) ≤ (Ap.card : ℝ) := (hpencils p hpW).2
    have hAp_le_r : (Ap.card : ℝ) ≤ (Ag.card : ℝ) + 4 := by exact_mod_cast hAp_card
    have hTV_r : (T.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hT_card_le
    nlinarith
  · intro m hm
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hm
    have hLA : L ∈ A := (Finset.mem_filter.mp (hAg_sub_Ap hL)).1
    have hpL : p ∈ L := (Finset.mem_filter.mp (hAg_sub_Ap hL)).2
    obtain ⟨hq0V', hq0L, hq0p⟩ := hqOf_spec L hL
    have hd0 : f (qOf L) 0 - f p 0 ≠ 0 := hdx_ne L hL
    let SL : Finset ℝ² := V.filter (fun q => q ∈ L)
    have hSL_sub_V' : SL ⊆ V' := by
      intro q hq
      obtain ⟨hqV, hqL⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨hqV, fun hz0 => ?_⟩
      exact (Finset.mem_filter.mp hL).2 q (Finset.mem_filter.mpr ⟨hqV, hz0⟩) hqL
    have hSL_img_sub : SL.image f ⊆
        T.filter (fun q => q 1 - f p 1 = slopeOf L * (q 0 - f p 0)) := by
      intro y hy
      obtain ⟨q, hqSL, rfl⟩ := Finset.mem_image.mp hy
      have hqV' : q ∈ V' := hSL_sub_V' hqSL
      have hqL : q ∈ L := (Finset.mem_filter.mp hqSL).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hqV', ?_⟩
      have hdet_orig : det2 (qOf L - p) (q - p) = 0 := by
        have hq_span : q ∈ line[ℝ, p, qOf L] := by
          rwa [line_through (hA L hLA) hpL hq0L hq0p.symm]
        exact (mem_line_iff_det2 hq0p.symm).mp hq_span
      have hdet_f : det2 (f (qOf L) - f p) (f q - f p) = 0 := by
        have hmul := det2_chart hΔ hpz (hV'_z _ hq0V') (hV'_z q hqV')
        rw [hdet_orig] at hmul
        have hnz : Δ u v r * bz u v r p * bz u v r (qOf L) * bz u v r q ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hΔ hpz) (hV'_z _ hq0V')) (hV'_z q hqV')
        exact (mul_eq_zero.mp hmul.symm).resolve_left hnz
      simp only [det2, PiLp.sub_apply] at hdet_f
      dsimp only [slopeOf]
      field_simp [hd0]
      linarith
    have hSL_card : (SL.image f).card = 4 := by
      rw [Finset.card_image_of_injOn (hf_inj.mono (Finset.coe_subset.mpr hSL_sub_V'))]
      exact four_points (hA L hLA)
    rw [← hSL_card]
    exact Finset.card_le_card hSL_img_sub

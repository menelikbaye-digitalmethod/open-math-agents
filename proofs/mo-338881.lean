import OMAStatements.S_mo_338881

namespace OMA.X_mo_338881

open OMA.S_mo_338881

/-- Length of the shorter of the two perimeter arcs between increasing parameters. -/
noncomputable def arc (w h s t : ℝ) : ℝ :=
  min (t - s) (2 * (w + h) - (t - s))

theorem arc_pos {w h s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t < 2 * (w + h)) : 0 < arc w h s t := by
  exact lt_min (by linarith) (by linarith)

/-- The chord is bounded by the length of either boundary path. -/
theorem chord_le_arc {w h s t : ℝ} (hw : 0 < w) (hh : 0 < h)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 2 * (w + h)) :
    ‖boundary w h s - boundary w h t‖ ≤ arc w h s t := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [arc, le_min_iff, Complex.sub_re, Complex.sub_im]
  unfold boundary
  split_ifs <;> simp only [abs_eq_max_neg, max_def] <;> split_ifs <;> constructor <;> linarith

/-- On the same or adjacent sides, a boundary path is at most twice the chord.
On opposite sides, the chord is at least the shorter side length. -/
theorem arc_le_two_chords_or_opposite {w h s t : ℝ} (hw : 0 < w) (hh : 0 < h)
    (_hs : 0 ≤ s) (hst : s ≤ t) (_ht : t ≤ 2 * (w + h)) :
    arc w h s t ≤ 2 * ‖boundary w h s - boundary w h t‖ ∨
      min w h ≤ ‖boundary w h s - boundary w h t‖ := by
  let z := boundary w h s - boundary w h t
  have hre₁ : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hre₂ : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have him₁ : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have him₂ : -z.im ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  change arc w h s t ≤ 2 * ‖z‖ ∨ min w h ≤ ‖z‖
  generalize ‖z‖ = d at hre₁ hre₂ him₁ him₂ ⊢
  have hshort₁ : arc w h s t ≤ t - s := min_le_left _ _
  have hshort₂ : arc w h s t ≤ 2 * (w + h) - (t - s) := min_le_right _ _
  have hminw : min w h ≤ w := min_le_left _ _
  have hminh : min w h ≤ h := min_le_right _ _
  simp only [z, Complex.sub_re, Complex.sub_im, boundary] at hre₁ hre₂ him₁ him₂
  split_ifs at hre₁ hre₂ him₁ him₂
  all_goals first | exfalso; linarith | left; linarith | right; linarith

theorem scaled_arc_le_chord {w h s t : ℝ} (hw : 0 < w) (hh : 0 < h)
    (hs : 0 ≤ s) (hst : s < t) (ht : t < 2 * (w + h)) :
    min w h / (w + h) * arc w h s t ≤ ‖boundary w h s - boundary w h t‖ := by
  have hscale : 0 < min w h / (w + h) := div_pos (lt_min hw hh) (by positivity)
  have hhalf : min w h / (w + h) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < w + h)).mpr
    linarith [min_le_left w h, min_le_right w h]
  rcases arc_le_two_chords_or_opposite hw hh hs hst.le ht.le with hArc | hOpposite
  · calc
      min w h / (w + h) * arc w h s t ≤ (1 / 2) * arc w h s t :=
        mul_le_mul_of_nonneg_right hhalf (arc_pos hs hst ht).le
      _ ≤ _ := by linarith
  · have hshort : arc w h s t ≤ w + h := by
      unfold arc
      rcases le_total (t - s) (w + h) with hle | hle
      · exact (min_le_left _ _).trans hle
      · exact (min_le_right _ _).trans (by linarith)
    calc
      min w h / (w + h) * arc w h s t ≤ min w h / (w + h) * (w + h) :=
        mul_le_mul_of_nonneg_left hshort hscale.le
      _ = min w h := div_mul_cancel₀ _ (by positivity)
      _ ≤ _ := hOpposite

/-- On a circle with consecutive arc lengths p, q, r, s, the product of one
pair of opposite side distances is bounded by the product of the diagonal distances. -/
theorem opposite_sides_le_diagonals (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    min p (q + r + s) * min r (s + p + q) ≤ min (p + q) (r + s) * min (q + r) (s + p) := by
  have hp' : 0 ≤ min p (q + r + s) := le_min hp (by positivity)
  have hr' : 0 ≤ min r (s + p + q) := le_min hr (by positivity)
  rcases le_total (p + q) (r + s) with h₁ | h₁ <;>
    rcases le_total (q + r) (s + p) with h₂ | h₂
  · rw [min_eq_left h₁, min_eq_left h₂]
    exact (mul_le_mul (min_le_left _ _) (min_le_left _ _) hr' hp).trans
      (mul_le_mul (by linarith) (by linarith) hr (by positivity))
  · rw [min_eq_left h₁, min_eq_right h₂]
    calc
      _ ≤ p * (s + p + q) :=
        mul_le_mul (min_le_left _ _) (min_le_right _ _) hr' hp
      _ ≤ _ := by nlinarith [mul_nonneg hq hs]
  · rw [min_eq_right h₁, min_eq_left h₂]
    calc
      _ ≤ (q + r + s) * r :=
        mul_le_mul (min_le_right _ _) (min_le_left _ _) hr' (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hq hs]
  · rw [min_eq_right h₁, min_eq_right h₂]
    calc
      _ ≤ p * r := mul_le_mul (min_le_left _ _) (min_le_left _ _) hr' hp
      _ = r * p := mul_comm p r
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) hp (by positivity)

theorem arcs_inequality {w h a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd : d < 2 * (w + h)) :
    arc w h a b * arc w h c d + arc w h a d * arc w h b c ≤
      2 * (arc w h a c * arc w h b d) := by
  let p := b - a
  let q := c - b
  let r := d - c
  let s := 2 * (w + h) - (d - a)
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have h₁ : arc w h a b = min p (q + r + s) := by
    unfold arc
    congr 1
    dsimp [p, q, r, s]
    ring
  have h₂ : arc w h c d = min r (s + p + q) := by
    unfold arc
    congr 1
    dsimp [p, q, r, s]
    ring
  have h₃ : arc w h a c = min (p + q) (r + s) := by
    unfold arc
    congr 1 <;> dsimp [p, q, r, s] <;> ring
  have h₄ : arc w h b d = min (q + r) (s + p) := by
    unfold arc
    congr 1 <;> dsimp [p, q, r, s] <;> ring
  have h₅ : arc w h b c = min q (r + s + p) := by
    unfold arc
    congr 1
    dsimp [p, q, r, s]
    ring
  have h₆ : arc w h a d = min s (p + q + r) := by
    unfold arc
    rw [min_comm]
    congr 1
    dsimp [p, q, r, s]
    ring
  have hfirst := opposite_sides_le_diagonals p q r s hp hq hr hs
  have hsecond := opposite_sides_le_diagonals q r s p hq hr hs hp
  rw [h₁, h₂, h₃, h₄, h₅, h₆]
  rw [min_comm (r + s) (p + q), mul_comm (min (q + r) (s + p)),
    mul_comm (min q (r + s + p))] at hsecond
  linarith

end OMA.X_mo_338881

open OMA.S_mo_338881 OMA.X_mo_338881 in
theorem OMA.solution : type_of% @OMA.S_mo_338881.main := by
  intro w h hw hh
  unfold rectangleConstant
  apply le_csInf
  · let P := 2 * (w + h)
    have hP : 0 < P := by dsimp [P]; positivity
    refine ⟨_, 0, P / 4, P / 2, 3 * P / 4, le_rfl, ?_, ?_, ?_, ?_, rfl⟩
    · linarith
    · linarith
    · linarith
    · change 3 * P / 4 < P
      linarith
  rintro _ ⟨a, b, c, d, ha, hab, hbc, hcd, hd, rfl⟩
  have hb : 0 ≤ b := by linarith
  have hc : 0 ≤ c := by linarith
  let e := min w h / (w + h)
  have he : 0 < e := div_pos (lt_min hw hh) (by positivity)
  let N (s t : ℝ) := ‖boundary w h s - boundary w h t‖
  have hpos (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ d) : 0 < N s t :=
    (mul_pos he (arc_pos hs hst (ht.trans_lt hd))).trans_le
      (scaled_arc_le_chord hw hh hs hst (ht.trans_lt hd))
  have hupper (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d) :
      N s t ≤ arc w h s t := chord_le_arc hw hh hs hst (ht.trans hd.le)
  have hdiag : e ^ 2 * (arc w h a c * arc w h b d) ≤ N a c * N b d := by
    calc
      _ = (e * arc w h a c) * (e * arc w h b d) := by ring
      _ ≤ _ := mul_le_mul (scaled_arc_le_chord hw hh ha (hab.trans hbc) (hcd.trans hd))
        (scaled_arc_le_chord hw hh hb (hbc.trans hcd) hd)
        (mul_nonneg he.le (arc_pos hb (hbc.trans hcd) hd).le) (norm_nonneg _)
  have hS : N a b * N c d + N a d * N b c ≤ 2 * (arc w h a c * arc w h b d) := by
    apply le_trans _ (arcs_inequality ha hab hbc hcd hd)
    apply add_le_add
    · exact mul_le_mul (hupper a b ha hab.le (hbc.trans hcd).le) (hupper c d hc hcd.le le_rfl)
        (norm_nonneg _) (arc_pos ha hab ((hbc.trans hcd).trans hd)).le
    · exact mul_le_mul (hupper a d ha (hab.trans (hbc.trans hcd)).le le_rfl)
        (hupper b c hb hbc.le hcd.le) (norm_nonneg _)
        (arc_pos ha (hab.trans (hbc.trans hcd)) hd).le
  change e ^ 2 / 2 ≤ (N a c * N b d) / (N a b * N c d + N a d * N b c)
  have hden : 0 < N a b * N c d + N a d * N b c :=
    add_pos_of_pos_of_nonneg
      (mul_pos (hpos a b ha hab (hbc.trans hcd).le) (hpos c d hc hcd le_rfl))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  apply (le_div_iff₀ hden).mpr
  calc
    _ ≤ (e ^ 2 / 2) * (2 * (arc w h a c * arc w h b d)) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ = e ^ 2 * (arc w h a c * arc w h b d) := by ring
    _ ≤ _ := hdiag

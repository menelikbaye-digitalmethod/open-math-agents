import OMAStatements.S_mo_167671
import Mathlib

open Set OMA.S_mo_167671

namespace OMA.Mo167671

lemma horizontal_span {p u x y : ℝ × ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hu : u.1 ^ 2 + u.2 ^ 2 = s ^ 2)
    (hx : x ∈ RotSquare p u) (hy : y ∈ RotSquare p u) :
    y.1 - x.1 ≤ 2 * s := by
  have hu₁ : |u.1| ≤ s := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u.2]) hs
  have hu₂ : |u.2| ≤ s := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u.1]) hs
  rcases hx with ⟨a, b, ha, ha', hb, hb', rfl⟩
  rcases hy with ⟨c, d, hc, hc', hd, hd', rfl⟩
  change (p.1 + c * u.1 - d * u.2) - (p.1 + a * u.1 - b * u.2) ≤ 2 * s
  have hca : |c - a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbd : |b - d| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₁ : (c - a) * u.1 ≤ s := calc
    _ ≤ |(c - a) * u.1| := le_abs_self _
    _ = |(c - a)| * |u.1| := abs_mul _ _
    _ ≤ s := by simpa using mul_le_mul hca hu₁ (abs_nonneg _) zero_le_one
  have h₂ : (b - d) * u.2 ≤ s := calc
    _ ≤ |(b - d) * u.2| := le_abs_self _
    _ = |(b - d)| * |u.2| := abs_mul _ _
    _ ≤ s := by simpa using mul_le_mul hbd hu₂ (abs_nonneg _) zero_le_one
  linarith

lemma outer_span {D : Set (ℝ × ℝ)} (hD : IsSquareBounded D) {x y : ℝ × ℝ}
    (hx : x ∈ D) (hy : y ∈ D) :
    (y.1 - x.1) / 2 ≤ minOutSide D := by
  unfold minOutSide
  apply le_csInf
  · obtain ⟨p, u, hpu⟩ := hD
    have hn : 0 ≤ u.1 ^ 2 + u.2 ^ 2 := by positivity
    exact ⟨Real.sqrt _, Real.sqrt_nonneg _, p, u, (Real.sq_sqrt hn).symm, hpu⟩
  · rintro s ⟨hs, p, u, hu, hpu⟩
    linarith [horizontal_span hs hu (hpu hx) (hpu hy)]

lemma side_le_of_vertical_bounds {p u : ℝ × ℝ} {s w : ℝ}
    (hs : 0 ≤ s) (hu : u.1 ^ 2 + u.2 ^ 2 = s ^ 2)
    (hw : ∀ q ∈ RotSquare p u, 0 ≤ q.2 ∧ q.2 ≤ w) :
    s ≤ 2 * w := by
  have h₀ := hw p ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  have h₁ := hw (p.1 + u.1, p.2 + u.2)
    ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  have h₂ := hw (p.1 - u.2, p.2 + u.1)
    ⟨0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  change 0 ≤ p.2 + u.2 ∧ p.2 + u.2 ≤ w at h₁
  change 0 ≤ p.2 + u.1 ∧ p.2 + u.1 ≤ w at h₂
  have hw₀ : 0 ≤ w := h₀.1.trans h₀.2
  have hu₁ : |u.1| ≤ w := abs_le.mpr ⟨by linarith [h₀.2, h₂.1], by linarith [h₀.1, h₂.2]⟩
  have hu₂ : |u.2| ≤ w := abs_le.mpr ⟨by linarith [h₀.2, h₁.1], by linarith [h₀.1, h₁.2]⟩
  have hsq₁ : u.1 ^ 2 ≤ w ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hw₀).mpr hu₁
  have hsq₂ : u.2 ^ 2 ≤ w ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hw₀).mpr hu₂
  apply (sq_le_sq₀ hs (by positivity)).mp
  nlinarith [sq_nonneg w]

lemma inner_side_upper {D : Set (ℝ × ℝ)} (hD : D.Nonempty) {w : ℝ}
    (hw : ∀ q ∈ D, 0 ≤ q.2 ∧ q.2 ≤ w) : maxInSide D ≤ 2 * w := by
  unfold maxInSide
  apply csSup_le
  · obtain ⟨p, hp⟩ := hD
    refine ⟨0, le_rfl, p, (0, 0), by norm_num, ?_⟩
    intro q hq
    obtain ⟨a, b, _, _, _, _, rfl⟩ := hq
    simpa using hp
  · rintro s ⟨hs, p, u, hu, hpu⟩
    exact side_le_of_vertical_bounds hs hu (fun q hq => hw q (hpu hq))

def triangle (t : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ t * q.1}

lemma axis_mem {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (x, 0) ∈ triangle t :=
  ⟨hx', le_rfl, mul_nonneg ht hx⟩

lemma triangle_convex (t : ℝ) : Convex ℝ (triangle t) := by
  intro p hp q hq a b ha hb hab
  change p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ t * p.1 at hp
  change q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ t * q.1 at hq
  change a * p.1 + b * q.1 ≤ 1 ∧
    0 ≤ a * p.2 + b * q.2 ∧ a * p.2 + b * q.2 ≤ t * (a * p.1 + b * q.1)
  refine ⟨?_, add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hp.1 ha, mul_le_mul_of_nonneg_left hq.1 hb]
  · linarith [mul_le_mul_of_nonneg_left hp.2.2 ha, mul_le_mul_of_nonneg_left hq.2.2 hb]

lemma triangle_box {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    IsSquareBounded (triangle t) := by
  refine ⟨(0, 0), (1, 0), ?_⟩
  intro q hq
  change q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ t * q.1 at hq
  have hx : 0 ≤ q.1 := nonneg_of_mul_nonneg_right (hq.2.1.trans hq.2.2) ht
  have hy : q.2 ≤ 1 :=
    hq.2.2.trans ((mul_le_of_le_one_right ht.le hq.1).trans ht₁)
  exact ⟨q.1, q.2, hx, hq.1, hq.2.1, hy, by simp⟩

lemma triangle_vertical {t : ℝ} (ht : 0 ≤ t) {q : ℝ × ℝ} (hq : q ∈ triangle t) :
    0 ≤ q.2 ∧ q.2 ≤ t :=
  ⟨hq.2.1, hq.2.2.trans (mul_le_of_le_one_right ht hq.1)⟩

lemma triangle_inner_pos {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    0 < maxInSide (triangle t) := by
  have hs : 0 < t / 2 := by positivity
  refine hs.trans_le ?_
  unfold maxInSide
  apply le_csSup
  · refine ⟨2 * t, ?_⟩
    rintro s ⟨hs₀, p, u, hu, hpu⟩
    exact side_le_of_vertical_bounds hs₀ hu (fun q hq => triangle_vertical ht.le (hpu hq))
  · refine ⟨hs.le, (1 / 2, 0), (t / 2, 0), by simp, ?_⟩
    rintro q ⟨a, b, ha, ha', hb, hb', rfl⟩
    change 1 / 2 + a * (t / 2) - b * 0 ≤ 1 ∧ 0 ≤ 0 + a * 0 + b * (t / 2) ∧
      0 + a * 0 + b * (t / 2) ≤ t * (1 / 2 + a * (t / 2) - b * 0)
    have ha₀ := mul_nonneg ha hs.le
    have hb₀ := mul_nonneg hb hs.le
    have ha₁ := mul_le_of_le_one_left hs.le ha'
    have hb₁ := mul_le_of_le_one_left hs.le hb'
    have hta := mul_nonneg ht.le ha₀
    constructor
    · linarith
    · constructor <;> nlinarith only [hb₀, hb₁, hta]

lemma fat_piece_lower_bound {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t)
    (hRt : 4 * R * t = 1 / 2) {D : Set (ℝ × ℝ)} (hD : D ⊆ triangle t)
    (hfat : IsRFat R D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ D, 0 < q.1 → ε ≤ q.1 := by
  by_cases h : ∃ p ∈ D, 0 < p.1
  · obtain ⟨p, hp, hp₀⟩ := h
    let X : Set ℝ := Prod.fst '' D
    have hX : X.Nonempty := ⟨p.1, p, hp, rfl⟩
    have hXb : BddAbove X := by
      refine ⟨1, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact (hD hq).1
    have hle (q : ℝ × ℝ) (hq : q ∈ D) : q.1 ≤ sSup X :=
      le_csSup hXb ⟨q, hq, rfl⟩
    have hin : maxInSide D ≤ 2 * (t * sSup X) :=
      inner_side_upper ⟨p, hp⟩ fun q hq =>
        ⟨(hD hq).2.1, (hD hq).2.2.trans (mul_le_mul_of_nonneg_left (hle q hq) ht)⟩
    refine ⟨p.1 / 2, by positivity, ?_⟩
    intro q hq _
    have hsize : minOutSide D ≤ sSup X / 4 := calc
      _ ≤ R * maxInSide D := hfat.2
      _ ≤ R * (2 * (t * sSup X)) := mul_le_mul_of_nonneg_left hin hR
      _ = (4 * R * t) * sSup X / 2 := by ring
      _ = sSup X / 4 := by rw [hRt]; ring
    have hwidth : sSup X ≤ q.1 + sSup X / 2 := by
      apply csSup_le hX
      rintro _ ⟨z, hz, rfl⟩
      have hspan : (z.1 - q.1) / 2 ≤ minOutSide D := outer_span hfat.1 hq hz
      linarith only [hspan, hsize]
    linarith only [hle p hp, hwidth]
  · exact ⟨1, zero_lt_one, fun q hq hq₀ => (h ⟨q, hq, hq₀⟩).elim⟩

end OMA.Mo167671

open OMA.Mo167671

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167671.main) := by
  classical
  rintro ⟨R, hR, cover⟩
  have hR₀ : 0 < R := by linarith
  let t : ℝ := 1 / (8 * R)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := by
    dsimp [t]
    rw [div_le_iff₀ (by positivity : 0 < 8 * R)]
    linarith
  have hRt : 4 * R * t = 1 / 2 := by
    dsimp [t]
    field_simp
    <;> ring
  let C := triangle t
  have hbox : IsSquareBounded C := triangle_box ht ht₁
  have hp0 : (0, 0) ∈ C := axis_mem ht.le le_rfl zero_le_one
  have hp1 : (1, 0) ∈ C := axis_mem ht.le zero_le_one le_rfl
  have hinner : 0 < maxInSide C := triangle_inner_pos ht ht₁
  have hlarge : R * maxInSide C ≤ minOutSide C := by
    have hmax := inner_side_upper ⟨(0, 0), hp0⟩ (fun _ hq => triangle_vertical ht.le hq)
    have hineq := mul_le_mul_of_nonneg_left hmax hR₀.le
    have hmin := outer_span hbox hp0 hp1
    change (1 - 0) / 2 ≤ minOutSide C at hmin
    linarith only [hineq, hmin, hRt]
  let k := minOutSide C / maxInSide C / R
  have hk : 1 ≤ k := by
    dsimp [k]
    rw [le_div_iff₀ hR₀, one_mul, le_div_iff₀ hinner]
    exact hlarge
  have heq : minOutSide C / maxInSide C = k * R :=
    (div_mul_cancel₀ _ hR₀.ne').symm
  obtain ⟨F, hF, hcover⟩ := cover k hk C (triangle_convex t) hbox hinner heq
  have hsub (i : Fin (Nat.ceil k)) : F i ⊆ C := hcover ▸ subset_iUnion F i
  have hcut (i : Fin (Nat.ceil k)) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ F i, 0 < q.1 → ε ≤ q.1 :=
    fat_piece_lower_bound hR₀.le ht.le hRt (hsub i) (hF i).2
  choose cutoff hpos hbound using hcut
  have hne : (Finset.univ : Finset (Fin (Nat.ceil k))).Nonempty := by
    have hmem : (1, 0) ∈ ⋃ i, F i := hcover.symm ▸ hp1
    obtain ⟨i, _⟩ := mem_iUnion.mp hmem
    exact ⟨i, Finset.mem_univ i⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ cutoff hne
  let x := min 1 (cutoff i / 2)
  have hx : 0 < x := lt_min zero_lt_one (div_pos (hpos i) (by norm_num))
  have hx₁ : x ≤ 1 := min_le_left _ _
  have hx' : x < cutoff i := (min_le_right _ _).trans_lt (by linarith [hpos i])
  have hmem : (x, 0) ∈ ⋃ j, F j := hcover.symm ▸ axis_mem ht.le hx.le hx₁
  obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
  have hj' : cutoff j ≤ x := hbound j (x, 0) hj hx
  exact (not_lt_of_ge ((hi j (Finset.mem_univ j)).trans hj')) hx'

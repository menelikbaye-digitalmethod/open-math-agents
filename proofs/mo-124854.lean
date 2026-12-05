import OMAStatements.S_mo_124854
import Mathlib

-- Disproof: on the 2 x 3 grid the chevron placement with columns at x = -12/13, 0, 12/13 has
-- unit edges and a hull containing two rectangles of total area 342/169 > 2, the canonical area.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_124854
open OMA.S_mo_124854 MeasureTheory

/-- The chevron placement of the `2 × 3` grid: columns at `x = -12/13, 0, 12/13`. -/
noncomputable def w : Fin 2 × Fin 3 → ℝ × ℝ := fun p =>
  ((12 / 13 : ℝ) * (((p.2 : ℕ) : ℝ) - 1), ((p.1 : ℕ) : ℝ) + 5 / 13 * (((p.2 : ℕ) : ℝ) - 1) ^ 2)

lemma w_unit : IsUnitEmbedding w := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [gridAdj] at h <;> simp [w] <;> norm_num

lemma mem2 {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {a b : ℝ × ℝ} (ha : a ∈ S) (hb : b ∈ S)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 - t) • a + t • b ∈ S :=
  hS ha hb (by linarith) h0 (by ring)

lemma mem3 {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {a b c : ℝ × ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x + y + z = 1) :
    x • a + y • b + z • c ∈ S := by
  have := hS.sum_mem (t := Finset.univ) (w := ![x, y, z]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, h])
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three, add_assoc] using this

/-- Upper rectangle inside the hull of the chevron. -/
def R1 : Set (ℝ × ℝ) := Set.Icc (-12 / 13 : ℝ) (12 / 13) ×ˢ Set.Icc (5 / 13 : ℝ) (18 / 13)

/-- Lower rectangle inside the hull of the chevron, disjoint from `R1`. -/
def R2 : Set (ℝ × ℝ) := Set.Icc (-6 / 13 : ℝ) (6 / 13) ×ˢ Set.Ico (5 / 26 : ℝ) (5 / 13)

lemma sub_hull : R1 ∪ R2 ⊆ convexHull ℝ (Set.range w) := by
  have hS := convex_convexHull ℝ (Set.range w)
  have pt : ∀ p, w p ∈ convexHull ℝ (Set.range w) :=
    fun p => subset_convexHull ℝ _ ⟨p, rfl⟩
  have hA : ((-12 / 13 : ℝ), (5 / 13 : ℝ)) ∈ convexHull ℝ (Set.range w) := by
    convert pt (0, 0) using 1; simp [w]; norm_num
  have hB : ((12 / 13 : ℝ), (5 / 13 : ℝ)) ∈ convexHull ℝ (Set.range w) := by
    convert pt (0, 2) using 1; simp [w]; norm_num
  have hC : ((-12 / 13 : ℝ), (18 / 13 : ℝ)) ∈ convexHull ℝ (Set.range w) := by
    convert pt (1, 0) using 1; simp [w]; norm_num
  have hD : ((12 / 13 : ℝ), (18 / 13 : ℝ)) ∈ convexHull ℝ (Set.range w) := by
    convert pt (1, 2) using 1; simp [w]; norm_num
  have hO : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ (Set.range w) := by
    convert pt (0, 1) using 1; simp [w]
  rintro ⟨x, y⟩ (⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩)
  · have hs0 : 0 ≤ (x + 12 / 13) / (24 / 13) := by
      apply div_nonneg <;> linarith
    have hs1 : (x + 12 / 13) / (24 / 13) ≤ 1 := by
      rw [div_le_one (by norm_num)]; linarith
    have q1 := mem2 hS hA hB hs0 hs1
    have q2 := mem2 hS hC hD hs0 hs1
    have hp := mem2 hS q1 q2 (t := y - 5 / 13) (by linarith) (by linarith)
    convert hp using 1
    ext <;> simp <;> field_simp <;> ring
  · have hp := mem3 hS hA hB hO (x := (13 * y / 5 - 13 * x / 12) / 2)
      (y := (13 * y / 5 + 13 * x / 12) / 2) (z := 1 - 13 * y / 5)
      (by linarith) (by linarith) (by linarith) (by ring)
    convert hp using 1
    ext <;> simp <;> ring

lemma vol_R1 : volume R1 = ENNReal.ofReal (24 / 13) := by
  rw [R1, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma vol_R2 : volume R2 = ENNReal.ofReal (30 / 169) := by
  rw [R2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ico,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma hull_big : ENNReal.ofReal 2 < volume (convexHull ℝ (Set.range w)) := by
  have hdisj : Disjoint R1 R2 := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨_, ⟨hy1, _⟩⟩ ⟨_, ⟨_, hy2⟩⟩
    simp only at hy1 hy2
    linarith
  have hmeas : MeasurableSet R2 := measurableSet_Icc.prod measurableSet_Ico
  calc ENNReal.ofReal 2 < ENNReal.ofReal (24 / 13) + ENNReal.ofReal (30 / 169) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
        norm_num
    _ = volume (R1 ∪ R2) := by rw [measure_union hdisj hmeas, vol_R1, vol_R2]
    _ ≤ volume (convexHull ℝ (Set.range w)) := measure_mono sub_hull

lemma canon_small : volume (convexHull ℝ (Set.range (canonical 2 3))) ≤ ENNReal.ofReal 2 := by
  have hsub : convexHull ℝ (Set.range (canonical 2 3)) ⊆
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2 := by
    apply convexHull_min _ ((convex_Icc 0 1).prod (convex_Icc 0 2))
    rintro _ ⟨⟨i, j⟩, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [canonical]
  calc volume (convexHull ℝ (Set.range (canonical 2 3)))
      ≤ volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2) := measure_mono hsub
    _ = ENNReal.ofReal 2 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

theorem solution : ¬ (∀ m n : ℕ, 2 ≤ m → 2 ≤ n → ∀ f : Fin m × Fin n → ℝ × ℝ,
    IsUnitEmbedding f →
    MeasureTheory.volume (convexHull ℝ (Set.range f)) ≤
      MeasureTheory.volume (convexHull ℝ (Set.range (canonical m n)))) := by
  intro h
  have h1 := h 2 3 le_rfl (by norm_num) w w_unit
  exact absurd (h1.trans canon_small) (not_le.mpr hull_big)

end OMA.P_mo_124854

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124854.main) := OMA.P_mo_124854.solution

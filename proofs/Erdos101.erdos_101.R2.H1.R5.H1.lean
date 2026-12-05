import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R5.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R5
-- Credit: @futurum-dev
-- four_lines_finite and four_points are copied from the merged reduction Erdos101.erdos_101.R5.

/-! Call a four-point line of S vertical if all its points of S have the same first coordinate. A vertical line is
determined by any one of its points of S, so there are at most |S| of them, and at least delta |S|^2 - |S| >=
(delta / 2) |S|^2 four-point lines are non-vertical once |S| >= 2 / delta. On a non-vertical line take the point x of
smallest and the point y of largest first coordinate and a third point z of S on it: z lies strictly between, because a
point of line[x, y] with the first coordinate of x (or y) is x (or y). The triple determines its line. -/

namespace OMA101Ord

open EuclideanGeometry
open scoped Classical

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma other_point {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (c : ℝ²) :
    ∃ d ∈ S, d ∈ L ∧ d ≠ c := by
  obtain ⟨⟨a, ha, b, hb, hne, rfl⟩, _⟩ := hL
  by_cases h : a = c
  · exact ⟨b, hb, right_mem_affineSpan_pair ℝ a b, fun hbc => hne (h.trans hbc.symm)⟩
  · exact ⟨a, ha, left_mem_affineSpan_pair ℝ a b, h⟩

/-- A point of `line[a, b]` is `a + t (b - a)` coordinatewise. -/
lemma coords {a b z : ℝ²} (hz : z ∈ line[ℝ, a, b]) :
    ∃ t : ℝ, z 0 = (1 - t) * a 0 + t * b 0 ∧ z 1 = (1 - t) * a 1 + t * b 1 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hz
  obtain ⟨t, rfl⟩ := hz
  refine ⟨t, ?_, ?_⟩ <;>
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

lemma eq_of_coords {a z : ℝ²} (h0 : z 0 = a 0) (h1 : z 1 = a 1) : z = a := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- A point with the same first coordinate as `c` lies on the vertical line through `c`. -/
lemma mem_vertical {c d e : ℝ²} (hd : d 0 = c 0) (he : e 0 = c 0) (hdc : d ≠ c) :
    e ∈ line[ℝ, c, d] := by
  have h1 : d 1 - c 1 ≠ 0 := by
    intro h
    exact hdc (eq_of_coords hd (by linarith))
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(e 1 - c 1) / (d 1 - c 1), ?_⟩
  apply eq_of_coords
  · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hd, he]
    ring
  · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- The triple chosen on a non-vertical four-point line. -/
lemma select {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hnv : ∃ a ∈ S, ∃ b ∈ S, a ∈ L ∧ b ∈ L ∧ a 0 < b 0) :
    ∃ e : S × S × S, line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = L ∧
      (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
  obtain ⟨a', ha'S, b', hb'S, ha'L, hb'L, hlt⟩ := hnv
  have hF := four_points hL
  have hne : (S.filter (fun p => p ∈ L)).Nonempty :=
    ⟨a', Finset.mem_filter.mpr ⟨ha'S, ha'L⟩⟩
  obtain ⟨a, haF, hamin⟩ := Finset.exists_min_image _ (fun p : ℝ² => p 0) hne
  obtain ⟨b, hbF, hbmax⟩ := Finset.exists_max_image _ (fun p : ℝ² => p 0) hne
  have ha := Finset.mem_filter.mp haF
  have hb := Finset.mem_filter.mp hbF
  have h1 : a 0 ≤ a' 0 := hamin a' (Finset.mem_filter.mpr ⟨ha'S, ha'L⟩)
  have h2 : b' 0 ≤ b 0 := hbmax b' (Finset.mem_filter.mpr ⟨hb'S, hb'L⟩)
  have hab0 : a 0 < b 0 := by linarith
  have hab : a ≠ b := by
    intro h
    rw [h] at hab0
    exact lt_irrefl _ hab0
  have hline := line_through hL ha.2 hb.2 hab
  obtain ⟨z, hzF, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, b} : Finset ℝ²)) (t := S.filter (fun p => p ∈ L))
    (by rw [hF]; exact lt_of_le_of_lt Finset.card_le_two (by norm_num))
  have hzm := Finset.mem_filter.mp hzF
  have hza : z ≠ a := fun h => hz (by rw [h]; exact Finset.mem_insert_self _ _)
  have hzb : z ≠ b := fun h => hz (by rw [h]; simp)
  have hzl : z ∈ line[ℝ, a, b] := by rw [hline]; exact hzm.2
  obtain ⟨t, ht0, ht1⟩ := coords hzl
  have hd : b 0 - a 0 ≠ 0 := by linarith
  refine ⟨(⟨a, ha.1⟩, ⟨b, hb.1⟩, ⟨z, hzm.1⟩), hline, ?_, ?_, hzl⟩
  · refine lt_of_le_of_ne (hamin z hzF) ?_
    intro h
    change a 0 = z 0 at h
    have ht : t * (b 0 - a 0) = 0 := by linarith
    have ht' : t = 0 := (mul_eq_zero.mp ht).resolve_right hd
    apply hza
    apply eq_of_coords h.symm
    rw [ht1, ht']
    ring
  · refine lt_of_le_of_ne (hbmax z hzF) ?_
    intro h
    change z 0 = b 0 at h
    have ht : (1 - t) * (b 0 - a 0) = 0 := by linarith
    have ht' : 1 - t = 0 := (mul_eq_zero.mp ht).resolve_right hd
    apply hzb
    apply eq_of_coords h
    rw [ht1]
    have : t = 1 := by linarith
    rw [this]
    ring

end OMA101Ord

open EuclideanGeometry OMA101Ord in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5.H1 := by
  intro δ hδ
  refine ⟨⌈2 / δ⌉₊ + 1, ?_⟩
  intro S hN hnc hdense
  have hfin := four_lines_finite S
  have hSpos : 0 < S.card := by omega
  obtain ⟨s0, hs0⟩ := Finset.card_pos.mp hSpos
  have hn : 2 / δ ≤ (S.card : ℝ) := by
    have h1 : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 / δ⌉₊ + 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hN
    push_cast at h2
    linarith
  have hn' : 2 ≤ δ * (S.card : ℝ) := by
    rw [div_le_iff₀ hδ] at hn
    linarith
  -- the selected triple of each line
  have sel : ∀ L : AffineSubspace ℝ ℝ², ∃ e : S × S × S,
      L ∈ linesWithPointsFor 4 (S : Set ℝ²) → (∃ a ∈ S, ∃ b ∈ S, a ∈ L ∧ b ∈ L ∧ a 0 < b 0) →
      (line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = L ∧
        (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0 ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) := by
    intro L
    by_cases h : L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (∃ a ∈ S, ∃ b ∈ S, a ∈ L ∧ b ∈ L ∧ a 0 < b 0)
    · obtain ⟨e, he⟩ := select h.1 h.2
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨(⟨s0, hs0⟩, ⟨s0, hs0⟩, ⟨s0, hs0⟩), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using sel
  -- a point of S on each line
  have pt : ∀ L : AffineSubspace ℝ ℝ², ∃ c : ℝ², L ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      (c ∈ S ∧ c ∈ L) := by
    intro L
    by_cases h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)
    · obtain ⟨d, hdS, hdL, -⟩ := other_point h 0
      exact ⟨d, fun _ => ⟨hdS, hdL⟩⟩
    · exact ⟨0, fun h1 => absurd h1 h⟩
  choose c hc using pt
  let NV := hfin.toFinset.filter (fun L => ∃ a ∈ S, ∃ b ∈ S, a ∈ L ∧ b ∈ L ∧ a 0 < b 0)
  let V := hfin.toFinset.filter (fun L => ¬ ∃ a ∈ S, ∃ b ∈ S, a ∈ L ∧ b ∈ L ∧ a 0 < b 0)
  have hsplit : NV.card + V.card = hfin.toFinset.card :=
    Finset.card_filter_add_card_filter_not _
  have hVS : V.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn c
    · intro L hL
      exact (hc L (hfin.mem_toFinset.mp (Finset.mem_filter.mp hL).1)).1
    · intro L1 h1 L2 h2 h12
      have m1 := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
      have m2 := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
      have hL1 := hfin.mem_toFinset.mp m1.1
      have hL2 := hfin.mem_toFinset.mp m2.1
      have c1 := hc L1 hL1
      have c2 := hc L2 hL2
      rw [← h12] at c2
      have same : ∀ L : AffineSubspace ℝ ℝ²,
          (¬ ∃ a ∈ S, ∃ b ∈ S, a ∈ L ∧ b ∈ L ∧ a 0 < b 0) → c L1 ∈ L →
          ∀ d ∈ S, d ∈ L → d 0 = c L1 0 := by
        intro L hv hcL d hdS hdL
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hv ⟨d, hdS, c L1, c1.1, hdL, hcL, hlt⟩
        · exact hv ⟨c L1, c1.1, d, hdS, hcL, hdL, hgt⟩
      obtain ⟨d1, hd1S, hd1L, hd1⟩ := other_point hL1 (c L1)
      obtain ⟨d2, hd2S, hd2L, hd2⟩ := other_point hL2 (c L1)
      have e1 := same L1 m1.2 c1.2 d1 hd1S hd1L
      have e2 := same L2 m2.2 c2.2 d2 hd2S hd2L
      have hd2L1 : d2 ∈ L1 := by
        rw [← line_through hL1 c1.2 hd1L (Ne.symm hd1)]
        exact mem_vertical e1 e2 hd1
      rw [← line_through hL1 c1.2 hd2L1 (Ne.symm hd2), ← line_through hL2 c2.2 hd2L (Ne.symm hd2)]
  have hNV : ∀ L ∈ NV, (line[ℝ, ((e L).1 : ℝ²), ((e L).2.1 : ℝ²)] = L ∧
        ((e L).1 : ℝ²) 0 < ((e L).2.2 : ℝ²) 0 ∧ ((e L).2.2 : ℝ²) 0 < ((e L).2.1 : ℝ²) 0 ∧
        ((e L).2.2 : ℝ²) ∈ line[ℝ, ((e L).1 : ℝ²), ((e L).2.1 : ℝ²)]) := by
    intro L hL
    have m := Finset.mem_filter.mp hL
    exact he L (hfin.mem_toFinset.mp m.1) m.2
  have hinj : Set.InjOn e (NV : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 h1 L2 h2 h12
    rw [← (hNV L1 (Finset.mem_coe.mp h1)).1, ← (hNV L2 (Finset.mem_coe.mp h2)).1, h12]
  refine ⟨NV.image e, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    rw [Set.ncard_eq_toFinset_card _ hfin, ← hsplit] at hdense
    push_cast at hdense
    have hV : (V.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hVS
    have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · intro x hx y hy hxy
    obtain ⟨L1, h1, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨L2, h2, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    simp only at hxy
    rw [(hNV L1 h1).1, (hNV L2 h2).1] at hxy
    rw [hxy]
  · intro x hx
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hx
    have h := hNV L hL
    refine ⟨h.2.1, h.2.2.1, h.2.2.2, ?_⟩
    rw [h.1]
    exact hfin.mem_toFinset.mp (Finset.mem_filter.mp hL).1

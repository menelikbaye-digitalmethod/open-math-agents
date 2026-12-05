import OMAStatements.S_mo_185856

open Set MeasureTheory Metric
open scoped ENNReal Pointwise

namespace OMA.S_mo_185856

private noncomputable def zig (x : ℝ) : ℝ :=
  infDist x (range fun j : ℤ => (2 : ℝ) * j)

private theorem zig_continuous : Continuous zig := continuous_infDist_pt _

private theorem zig_two (j : ℤ) {x : ℝ} (hl : 2 * (j : ℝ) ≤ x)
    (hr : x ≤ 2 * (j : ℝ) + 2) :
    zig x = min (x - 2 * (j : ℝ)) (2 * (j : ℝ) + 2 - x) := by
  have h₀ : zig x ≤ dist x (2 * (j : ℝ)) := infDist_le_dist_of_mem ⟨j, rfl⟩
  have h₁ : zig x ≤ dist x (2 * (j : ℝ) + 2) :=
    infDist_le_dist_of_mem ⟨j + 1, by push_cast; ring⟩
  rw [Real.dist_eq, abs_of_nonneg (by linarith)] at h₀
  rw [Real.dist_eq, abs_of_nonpos (by linarith)] at h₁
  refine le_antisymm (le_min h₀ (by linarith)) ?_
  have hne : (range fun j : ℤ => (2 : ℝ) * j).Nonempty := range_nonempty _
  exact (le_infDist hne).2 (by
    rintro _ ⟨k, rfl⟩
    by_cases hkj : k ≤ j
    · have hc : (k : ℝ) ≤ j := by exact_mod_cast hkj
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · have hc : (j : ℝ) + 1 ≤ k := by exact_mod_cast (show j + 1 ≤ k by omega)
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      exact (min_le_right _ _).trans (by linarith))

private theorem zig_even (j : ℤ) : zig (2 * (j : ℝ)) = 0 := by
  rw [zig_two j (le_refl _) (by linarith)]
  simp

private theorem zig_odd (j : ℤ) : zig (2 * (j : ℝ) + 1) = 1 := by
  rw [zig_two j (by linarith) (by linarith)]
  ring_nf
  simp

private theorem zig_bounds (x : ℝ) : 0 ≤ zig x ∧ zig x ≤ 1 := by
  have hl := Int.floor_le (x / 2)
  have hr := Int.lt_floor_add_one (x / 2)
  refine ⟨infDist_nonneg, ?_⟩
  rw [zig_two ⌊x / 2⌋ (by linarith) (by linarith), min_le_iff]
  by_contra! h
  linarith

private theorem zig_linear (j : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (zig (j : ℝ) = 0 ∧ zig ((j : ℝ) + 1) = 1 ∧ zig ((j : ℝ) + u) = u) ∨
    (zig (j : ℝ) = 1 ∧ zig ((j : ℝ) + 1) = 0 ∧ zig ((j : ℝ) + u) = 1 - u) := by
  have hu0 := hu.1
  have hu1 := hu.2
  by_cases h : j % 2 = 0
  · have hj : (j : ℝ) = 2 * ((j / 2 : ℤ) : ℝ) := by
      exact_mod_cast (show j = 2 * (j / 2) by omega)
    rw [hj, zig_even, zig_odd, zig_two (j / 2) (by linarith) (by linarith)]
    left
    refine ⟨rfl, rfl, ?_⟩
    rw [min_eq_left (by linarith)]
    ring
  · have hj : (j : ℝ) = 2 * ((j / 2 : ℤ) : ℝ) + 1 := by
      exact_mod_cast (show j = 2 * (j / 2) + 1 by omega)
    have hj' : (j : ℝ) + 1 = 2 * ((j / 2 + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hz := zig_two (j / 2) (x := (j : ℝ) + u) (by linarith) (by linarith)
    right
    refine ⟨by rw [hj, zig_odd], by rw [hj', zig_even], ?_⟩
    rw [hz, min_eq_right (by linarith)]
    linarith

private theorem zig_int (j : ℤ) : zig (j : ℝ) = 0 ∨ zig (j : ℝ) = 1 :=
  (zig_linear j (u := 0) (by simp)).imp (·.1) (·.1)

private theorem between_integers {A : Type*} [TopologicalSpace A] {S : Set A}
    (hc : IsPreconnected S) {f : A → ℝ} (hf : Continuous f)
    (ha : ∀ x ∈ S, ∀ j : ℤ, f x ≠ j) :
    ∃ j : ℤ, ∀ x ∈ S, (j : ℝ) < f x ∧ f x < (j : ℝ) + 1 := by
  by_cases hs : S.Nonempty
  · obtain ⟨p, hp⟩ := hs
    let j := ⌊f p⌋
    have hlow : (j : ℝ) < f p := lt_of_le_of_ne (Int.floor_le _) (ha p hp j).symm
    have hhigh : f p < (j : ℝ) + 1 := Int.lt_floor_add_one _
    refine ⟨j, fun x hx => ⟨?_, ?_⟩⟩
    · by_contra! hx'
      obtain ⟨z, hz, he⟩ := hc.intermediate_value hx hp hf.continuousOn ⟨hx', hlow.le⟩
      exact ha z hz j he
    · by_contra! hx'
      have hcast : ((j + 1 : ℤ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      obtain ⟨z, hz, he⟩ := hc.intermediate_value hp hx hf.continuousOn ⟨hhigh.le, hx'⟩
      exact ha z hz (j + 1) (he.trans hcast.symm)
  · refine ⟨0, fun x hx => (hs ⟨x, hx⟩).elim⟩

private def slice (C : Set (ℝ × ℝ)) (y : ℝ) : Set ℝ :=
  (fun x => (x, y)) ⁻¹' C

private theorem convex_slice {C : Set (ℝ × ℝ)} (hc : Convex ℝ C) (y : ℝ) :
    Convex ℝ (slice C y) := by
  intro x hx z hz a b ha hb hab
  change (a * x + b * z, y) ∈ C
  have h := hc hx hz ha hb hab
  have hy : a * y + b * y = y := by rw [← add_mul, hab, one_mul]
  change (a * x + b * z, a * y + b * y) ∈ C at h
  rwa [hy] at h

private theorem zig_dist_even (x : ℝ) (j : ℤ) :
    zig x ≤ |x - 2 * (j : ℝ)| := by
  simpa only [zig, Real.dist_eq] using
    (infDist_le_dist_of_mem (x := x) (s := range fun n : ℤ => (2 : ℝ) * n) ⟨j, rfl⟩)

private theorem zig_dist_odd (x : ℝ) (j : ℤ) :
    1 - zig x ≤ |x - (2 * (j : ℝ) + 1)| := by
  have h := (lipschitz_infDist_pt (range fun n : ℤ => (2 : ℝ) * n)).dist_le_mul
    x (2 * (j : ℝ) + 1)
  change dist (zig x) (zig (2 * (j : ℝ) + 1)) ≤ (1 : ℝ) * dist x (2 * (j : ℝ) + 1) at h
  rw [zig_odd, one_mul, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [(zig_bounds x).2])] at h
  linarith

private theorem lattice_slice {S : Set ℝ} (hS : Convex ℝ S) {t : ℝ} (ht : 0 ≤ t)
    (c : ℝ) (h : ∀ x ∈ S, ∀ j : ℤ, t < |x - (c + 2 * (j : ℝ))|) :
    ∃ a b : ℝ, S ⊆ Icc a b ∧ b - a = 2 * (1 - t) := by
  have hf : Continuous (fun x : ℝ => (x - c) / 2) := by fun_prop
  have hne : ∀ x ∈ S, ∀ j : ℤ, (x - c) / 2 ≠ j := by
    intro x hx j heq
    have he : x - (c + 2 * (j : ℝ)) = 0 := by linarith
    have hh := h x hx j
    rw [he, abs_zero] at hh
    linarith
  obtain ⟨j, hj⟩ := between_integers hS.isPreconnected hf hne
  refine ⟨c + 2 * (j : ℝ) + t, c + 2 * (j : ℝ) + 2 - t, ?_, by ring⟩
  intro x hx
  have hlow := (hj x hx).1
  have hhigh := (hj x hx).2
  have hleft := h x hx j
  have hright := h x hx (j+1)
  push_cast at hright
  rw [abs_of_nonneg (by linarith)] at hleft
  rw [abs_of_nonpos (by linarith)] at hright
  exact ⟨by linarith, by linarith⟩

private theorem slices_bounded {C : Set (ℝ × ℝ)} (hc : Convex ℝ C) {k : ℝ}
    (hband : ∀ p ∈ C, k < p.2 - zig p.1 ∧ p.2 - zig p.1 < k + 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (∃ a b, slice C (k + 1 + t) ⊆ Icc a b ∧ b - a = 2 * (1 - t)) ∧
    (∃ a b, slice C (k + 1 - t) ⊆ Icc a b ∧ b - a = 2 * (1 - t)) := by
  constructor
  · apply lattice_slice (convex_slice hc _) ht 0
    intro x hx j
    have hh := (hband (x, k + 1 + t) hx).2
    have hZ := zig_dist_even x j
    dsimp only at hh
    simp only [zero_add]
    linarith
  · apply lattice_slice (convex_slice hc _) ht 1
    intro x hx j
    have hh := (hband (x, k + 1 - t) hx).1
    have hZ := zig_dist_odd x j
    dsimp only at hh
    rw [add_comm (1 : ℝ)]
    linarith

private theorem center_bounded {C : Set (ℝ × ℝ)} (hc : Convex ℝ C) {k : ℝ}
    (hband : ∀ p ∈ C, k < p.2 - zig p.1 ∧ p.2 - zig p.1 < k + 1) :
    ∃ j : ℤ, slice C (k + 1) ⊆ Icc (j : ℝ) ((j : ℝ) + 1) := by
  obtain ⟨j, hj⟩ := between_integers (convex_slice hc (k + 1)).isPreconnected continuous_id (by
    intro x hx j he
    change x = (j : ℝ) at he
    subst x
    have h := hband ((j : ℝ), k + 1) hx
    dsimp only at h
    rcases zig_int j with hz | hz <;> rw [hz] at h <;>
      linarith [h.1, h.2])
  exact ⟨j, fun _ hx => ⟨(hj _ hx).1.le, (hj _ hx).2.le⟩⟩

private theorem width_bound {S : Set ℝ} {a b w : ℝ} (hS : S ⊆ Icc a b)
    (h : b - a ≤ w) : volume S ≤ ENNReal.ofReal w :=
  (measure_mono hS).trans (by rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal h)

private theorem has_slice_endpoints {C : Set (ℝ × ℝ)} (hC : IsClosed C) {y : ℝ}
    (hne : (slice C y).Nonempty) {a b : ℝ} (hb : slice C y ⊆ Icc a b) :
    ∃ l r : ℝ, l ∈ slice C y ∧ r ∈ slice C y ∧ slice C y ⊆ Icc l r := by
  have hclosed : IsClosed (slice C y) := hC.preimage (by fun_prop)
  have hcmp := isCompact_Icc.of_isClosed_subset hclosed hb
  obtain ⟨l, hl, hl'⟩ := hcmp.exists_isLeast hne
  obtain ⟨r, hr, hr'⟩ := hcmp.exists_isGreatest hne
  exact ⟨l, r, hl, hr, fun _ hx => ⟨hl' hx, hr' hx⟩⟩

-- Midpoints put the two slices into a single unit interval at the middle height.
-- The even and odd lattice points also bound each slice separately.
private theorem slice_sum_bound {C : Set (ℝ × ℝ)} (hc : Convex ℝ C) (hclosed : IsClosed C)
    {k : ℝ} (hband : ∀ p ∈ C, k < p.2 - zig p.1 ∧ p.2 - zig p.1 < k + 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    volume (slice C (k + 1 + t)) + volume (slice C (k + 1 - t)) ≤ 2 ∧
    volume (slice C (k + 1 + t)) + volume (slice C (k + 1 - t)) ≤
      ENNReal.ofReal (4 * (1 - t)) := by
  obtain ⟨⟨a, b, hab, hwidth⟩, ⟨c, d, hcd, hwidth'⟩⟩ := slices_bounded hc hband ht₀
  have hA := width_bound hab hwidth.le
  have hB := width_bound hcd hwidth'.le
  constructor
  · by_cases hne : (slice C (k + 1 + t)).Nonempty
    · by_cases hne' : (slice C (k + 1 - t)).Nonempty
      · obtain ⟨l, r, hl, hr, hsub⟩ := has_slice_endpoints hclosed hne hab
        obtain ⟨l', r', hl', hr', hsub'⟩ := has_slice_endpoints hclosed hne' hcd
        obtain ⟨j, hj⟩ := center_bounded hc hband
        have hmid (x z : ℝ) (hx : x ∈ slice C (k + 1 + t))
            (hz : z ∈ slice C (k + 1 - t)) : (x + z) / 2 ∈ slice C (k + 1) := by
          have hm := hc (show (x, k + 1 + t) ∈ C from hx)
            (show (z, k + 1 - t) ∈ C from hz) (a := 1/2) (b := 1/2)
            (by norm_num) (by norm_num) (by norm_num)
          change (1 / 2 * x + 1 / 2 * z, 1 / 2 * (k + 1 + t) + 1 / 2 * (k + 1 - t)) ∈ C at hm
          change ((x + z) / 2, k + 1) ∈ C
          convert hm using 2 <;> ring
        have hlow := (hj (hmid l l' hl hl')).1
        have hhigh := (hj (hmid r r' hr hr')).2
        have hw : (r - l) + (r' - l') ≤ 2 := by linarith
        have hr0 : 0 ≤ r - l := sub_nonneg.mpr (hsub hl).2
        have hr'0 : 0 ≤ r' - l' := sub_nonneg.mpr (hsub' hl').2
        calc
          _ ≤ ENNReal.ofReal (r - l) + ENNReal.ofReal (r' - l') :=
            add_le_add (width_bound hsub le_rfl) (width_bound hsub' le_rfl)
          _ = ENNReal.ofReal ((r - l) + (r' - l')) := (ENNReal.ofReal_add hr0 hr'0).symm
          _ ≤ 2 := by simpa using ENNReal.ofReal_le_ofReal hw
      · rw [Set.not_nonempty_iff_eq_empty.mp hne', measure_empty, add_zero]
        exact hA.trans (by simpa using ENNReal.ofReal_le_ofReal (show 2 * (1 - t) ≤ 2 by linarith))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, zero_add]
      exact hB.trans (by simpa using ENNReal.ofReal_le_ofReal (show 2 * (1 - t) ≤ 2 by linarith))
  · have hp : 0 ≤ 2 * (1 - t) := by linarith
    calc
      _ ≤ ENNReal.ofReal (2 * (1 - t)) + ENNReal.ofReal (2 * (1 - t)) := add_le_add hA hB
      _ = _ := by rw [← ENNReal.ofReal_add hp hp]; congr 1; ring


private theorem lintegral_const_bound (f : ℝ → ℝ≥0∞) {a b c : ℝ}
    (hc : 0 ≤ c) (h : ∀ t ∈ Icc a b, f t ≤ ENNReal.ofReal c) :
    (∫⁻ t in Icc a b, f t) ≤ ENNReal.ofReal (c * (b - a)) := by
  calc
    _ ≤ ∫⁻ _t in Icc a b, ENNReal.ofReal c := setLIntegral_mono measurable_const h
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_mul hc]

private theorem lintegral_split_bound (f : ℝ → ℝ≥0∞) {a b c A B : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : (∫⁻ t in Icc a b, f t) ≤ ENNReal.ofReal A)
    (h₂ : (∫⁻ t in Icc b c, f t) ≤ ENNReal.ofReal B) :
    (∫⁻ t in Icc a c, f t) ≤ ENNReal.ofReal (A + B) := by
  rw [← Icc_union_Icc_eq_Icc hab hbc, ENNReal.ofReal_add hA hB]
  exact (lintegral_union_le f _ _).trans (add_le_add h₁ h₂)

private theorem lintegral_fold {f : ℝ → ℝ≥0∞} (hf : Measurable f) (b : ℝ)
    (hsupp : ∀ y ∉ Icc (b - 1) (b + 1), f y = 0) :
    (∫⁻ y, f y) ≤ ∫⁻ t in Icc (0 : ℝ) 1, (f (b + t) + f (b - t)) := by
  have hi : (∫⁻ y, f y) = ∫⁻ y in Icc (b - 1) (b + 1), f y := by
    rw [← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ Icc (b - 1) (b + 1)
    · simp [hy]
    · simp [hy, hsupp y hy]
  have hplus : MeasurePreserving (fun t => b + t) (volume : Measure ℝ) volume :=
    measurePreserving_add_left volume b
  have hminus : MeasurePreserving (fun t => b - t) (volume : Measure ℝ) volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      hplus.comp (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hup : (fun t => b + t) ⁻¹' Icc b (b + 1) = Icc (0 : ℝ) 1 := by
    ext t
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  have hdown : (fun t => b - t) ⁻¹' Icc (b - 1) b = Icc (0 : ℝ) 1 := by
    ext t
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  have h₁ := hplus.setLIntegral_comp_preimage (s := Icc b (b + 1)) measurableSet_Icc hf
  have h₂ := hminus.setLIntegral_comp_preimage (s := Icc (b - 1) b) measurableSet_Icc hf
  rw [hup] at h₁
  rw [hdown] at h₂
  rw [hi, ← Icc_union_Icc_eq_Icc (show b - 1 ≤ b by linarith) (show b ≤ b + 1 by linarith)]
  have hmeas : Measurable (fun t : ℝ => f (b + t)) := hf.comp (by fun_prop)
  rw [lintegral_add_left hmeas, h₁, h₂]
  exact (lintegral_union_le f _ _).trans_eq (add_comm _ _)

-- Fold the area integral about the middle height and use four rational upper sums.
private theorem band_volume {C : Set (ℝ × ℝ)} (hc : Convex ℝ C) (hclosed : IsClosed C)
    {k : ℝ} (hband : ∀ p ∈ C, k < p.2 - zig p.1 ∧ p.2 - zig p.1 < k + 1) :
    volume C ≤ ENNReal.ofReal (5 / 3) := by
  let f : ℝ → ℝ≥0∞ := fun y => volume (slice C y)
  have hf : Measurable f := measurable_measure_prodMk_right hclosed.measurableSet
  let g : ℝ → ℝ≥0∞ := fun t => f (k + 1 + t) + f (k + 1 - t)
  have hsup : ∀ y ∉ Icc (k + 1 - 1) (k + 1 + 1), f y = 0 := by
    intro y hy
    suffices slice C y = ∅ by simp [f, this]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := hband (x,y) hx
    have hz := zig_bounds x
    dsimp only at h
    exact hy ⟨by linarith [h.1, hz.1], by linarith [h.2, hz.2]⟩
  have h₁ : (∫⁻ t in Icc (0 : ℝ) (1/2), g t) ≤ ENNReal.ofReal 1 := by
    convert lintegral_const_bound g (c := 2) (by norm_num) (fun t (ht : t ∈ Icc (0 : ℝ) (1/2)) => ?_) using 2
    · norm_num
    · simpa [g, f] using (slice_sum_bound hc hclosed hband ht.1 (by linarith [ht.2])).1
  have htail (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : b ≤ 1) :
      (∫⁻ t in Icc a b, g t) ≤ ENNReal.ofReal (4 * (1 - a) * (b - a)) := by
    apply lintegral_const_bound g (by linarith)
    intro t ht
    exact (slice_sum_bound hc hclosed hband (ha.trans ht.1) (ht.2.trans hb)).2.trans
      (ENNReal.ofReal_le_ofReal (by linarith [ht.1]))
  have h₂ : (∫⁻ t in Icc (1/2 : ℝ) (2/3), g t) ≤ ENNReal.ofReal (1/3) := by
    convert htail (1/2) (2/3) (by norm_num) (by norm_num) (by norm_num) using 2
    norm_num
  have h₃ : (∫⁻ t in Icc (2/3 : ℝ) (5/6), g t) ≤ ENNReal.ofReal (2/9) := by
    convert htail (2/3) (5/6) (by norm_num) (by norm_num) (by norm_num) using 2
    norm_num
  have h₄ : (∫⁻ t in Icc (5/6 : ℝ) 1, g t) ≤ ENNReal.ofReal (1/9) := by
    convert htail (5/6) 1 (by norm_num) (by norm_num) (by norm_num) using 2
    norm_num
  have h₁₂ := lintegral_split_bound g (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂
  have h₁₃ := lintegral_split_bound g (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁₂ h₃
  have h₁₄ := lintegral_split_bound g (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁₃ h₄
  calc
    volume C = ∫⁻ y, f y := Measure.prod_apply_symm hclosed.measurableSet
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, g t := lintegral_fold hf (k + 1) hsup
    _ ≤ ENNReal.ofReal (5 / 3) := by
      convert h₁₄ using 2
      norm_num

private noncomputable def step : ℝ := 10 / 13

private theorem step_pos : 0 < step := by norm_num [step]

private noncomputable def scaled (p : ℝ × ℝ) : Plane := WithLp.toLp 2 (step • p)

private theorem scaled_injective : Function.Injective scaled := by
  intro p q h
  have he : step • p = step • q := congrArg WithLp.ofLp h
  exact (smul_right_injective _ step_pos.ne') he

private theorem scaled_continuous : Continuous scaled := by
  have h : Continuous (fun p : ℝ × ℝ => step • p) := by fun_prop
  exact (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp h

private theorem scaled_lineMap (p q : ℝ × ℝ) (t : ℝ) :
    scaled (AffineMap.lineMap p q t) = AffineMap.lineMap (scaled p) (scaled q) t := by
  simp only [AffineMap.lineMap_apply_module]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change step * ((1 - t) * p.1 + t * q.1) = (1 - t) * (step * p.1) + t * (step * q.1)
    ring
  · change step * ((1 - t) * p.2 + t * q.2) = (1 - t) * (step * p.2) + t * (step * q.2)
    ring

private theorem scaled_volume {C : Set Plane} (hC : IsClosed C) :
    volume C = ENNReal.ofReal (step ^ 2) * volume (scaled ⁻¹' C) := by
  let Q : Set (ℝ × ℝ) := WithLp.toLp 2 ⁻¹' C
  have hm := (WithLp.volume_preserving_toLp (U := ℝ) (V := ℝ)).measure_preimage
    hC.measurableSet.nullMeasurableSet
  have he : Q = step • (scaled ⁻¹' C) := by
    ext p
    constructor
    · intro hp
      refine ⟨step⁻¹ • p, ?_, ?_⟩
      · change WithLp.toLp 2 (step • (step⁻¹ • p)) ∈ C
        rwa [smul_inv_smul₀ step_pos.ne']
      · exact smul_inv_smul₀ step_pos.ne' p
    · rintro ⟨q, hq, rfl⟩
      exact hq
  change volume Q = volume C at hm
  rw [← hm, he, Measure.addHaar_smul_of_nonneg volume step_pos.le]
  simp [Module.finrank_prod]

-- Each horizontal index labels a corner of a zigzag. The right summand of Edge
-- supplies a single vertical chain joining all the zigzags at the zeroth corners.
private abbrev Vtx := ℤ × ℤ
private abbrev Edge := Vtx ⊕ ℤ

private def src : Edge → Vtx
  | .inl v => v
  | .inr k => (0,k)

private def dst : Edge → Vtx
  | .inl (j,k) => (j+1,k)
  | .inr k => (0,k+1)

private noncomputable def rawPosition (v : Vtx) : ℝ × ℝ :=
  ((v.1 : ℝ), (v.2 : ℝ) + zig (v.1 : ℝ))

private noncomputable def position (v : Vtx) : Plane := scaled (rawPosition v)

private theorem position_injective : Function.Injective position := by
  intro a b hab
  have h := scaled_injective hab
  have h₁' : (a.1 : ℝ) = (b.1 : ℝ) := congrArg Prod.fst h
  have h₁ : a.1 = b.1 := by exact_mod_cast h₁'
  have h₂ := congrArg Prod.snd h
  change (a.2 : ℝ) + zig (a.1 : ℝ) = (b.2 : ℝ) + zig (b.1 : ℝ) at h₂
  rw [h₁] at h₂
  exact Prod.ext h₁ (by exact_mod_cast add_right_cancel h₂)

private noncomputable def arc (e : Edge) : ℝ → Plane :=
  AffineMap.lineMap (position (src e)) (position (dst e))

private theorem arc_zig (j k : ℤ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arc (.inl (j,k)) t = scaled ((j : ℝ) + t, (k : ℝ) + zig ((j : ℝ) + t)) := by
  rw [arc, position, position, ← scaled_lineMap, AffineMap.lineMap_apply_module]
  apply congrArg scaled
  have hc : ((j+1 : ℤ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  have hx : (1-t) * (j : ℝ) + t * ((j+1 : ℤ) : ℝ) = (j : ℝ) + t := by rw [hc]; ring
  have hy : (1-t) * ((k : ℝ) + zig (j : ℝ)) +
      t * ((k : ℝ) + zig (((j+1 : ℤ) : ℝ))) = (k : ℝ) + zig ((j : ℝ) + t) := by
    rw [hc]
    rcases zig_linear j ht with ⟨h₀,h₁,h⟩ | ⟨h₀,h₁,h⟩ <;> rw [h₀,h₁,h] <;> ring
  exact Prod.ext hx hy

private theorem arc_vertical (k : ℤ) (t : ℝ) :
    arc (.inr k) t = scaled (0, (k : ℝ) + t) := by
  rw [arc, position, position, ← scaled_lineMap, AffineMap.lineMap_apply_module]
  apply congrArg scaled
  simp only [src, dst, rawPosition, Int.cast_zero]
  have hZ : zig 0 = 0 := by simpa using zig_even 0
  have hc : ((k+1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  apply Prod.ext
  · change (1-t) * 0 + t*0 = 0
    ring
  · change (1-t) * ((k : ℝ)+zig 0) + t * (((k+1 : ℤ) : ℝ)+zig 0) = (k : ℝ) + t
    rw [hZ, hc]
    ring

private theorem open_int_interval_unique {j k : ℤ} {u t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (h : (j : ℝ) + t = (k : ℝ) + u) : j = k := by
  have h₁ : ⌊(j : ℝ) + t⌋ = j := Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h₂ : ⌊(k : ℝ) + u⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact h₁.symm.trans ((congrArg Int.floor h).trans h₂)

private theorem noninteger_inside (j : ℤ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (k : ℤ) : (j : ℝ) + t ≠ (k : ℝ) := by
  intro h
  have he : ⌊(j : ℝ) + t⌋ = j := Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [h, Int.floor_intCast] at he
  subst k
  linarith [ht.1]

private theorem arc_interiors_disjoint :
    Pairwise fun (e f : Edge) => Disjoint (arc e '' Ioo 0 1) (arc f '' Ioo 0 1) := by
  intro e f hef
  apply disjoint_left.mpr
  rintro p ⟨t, ht, rfl⟩ ⟨u, hu, h⟩
  cases e with
  | inl v =>
    obtain ⟨j,k⟩ := v
    rw [arc_zig j k (Ioo_subset_Icc_self ht)] at h
    cases f with
    | inl v' =>
      obtain ⟨l,m⟩ := v'
      rw [arc_zig l m (Ioo_subset_Icc_self hu)] at h
      have hp := scaled_injective h
      have hx := congrArg Prod.fst hp
      change (l : ℝ) + u = (j : ℝ) + t at hx
      have hy := congrArg Prod.snd hp
      change (m : ℝ) + zig ((l : ℝ) + u) = (k : ℝ) + zig ((j : ℝ) + t) at hy
      rw [hx] at hy
      have hm : m = k := by exact_mod_cast add_right_cancel hy
      exact hef (by rw [open_int_interval_unique hu ht hx, hm])
    | inr m =>
      rw [arc_vertical] at h
      have hx := congrArg Prod.fst (scaled_injective h)
      exact noninteger_inside j ht 0 (by simpa only [Int.cast_zero] using hx.symm)
  | inr k =>
    rw [arc_vertical] at h
    cases f with
    | inl v =>
      obtain ⟨j,m⟩ := v
      rw [arc_zig j m (Ioo_subset_Icc_self hu)] at h
      exact noninteger_inside j hu 0 (by simpa only [Int.cast_zero] using congrArg Prod.fst (scaled_injective h))
    | inr l =>
      rw [arc_vertical] at h
      have hy := congrArg Prod.snd (scaled_injective h)
      exact hef (by rw [open_int_interval_unique hu ht hy])

private theorem vertex_avoided (v : Vtx) (e : Edge) : position v ∉ arc e '' Ioo 0 1 := by
  rintro ⟨t, ht, h⟩
  change arc e t = scaled (rawPosition v) at h
  cases e with
  | inl w =>
    obtain ⟨j,k⟩ := w
    rw [arc_zig j k (Ioo_subset_Icc_self ht)] at h
    exact noninteger_inside j ht v.1 (congrArg Prod.fst (scaled_injective h))
  | inr k =>
    rw [arc_vertical] at h
    have hp := scaled_injective h
    have hx : (0 : ℝ) = (v.1 : ℝ) := congrArg Prod.fst hp
    have hy : (k : ℝ) + t = (v.2 : ℝ) + zig (v.1 : ℝ) := congrArg Prod.snd hp
    have hz : zig 0 = 0 := by simpa using zig_even 0
    rw [← hx, hz, add_zero] at hy
    exact noninteger_inside k ht v.2 hy

private theorem src_ne_dst (e : Edge) : src e ≠ dst e := by
  cases e with
  | inl v =>
    obtain ⟨j,k⟩ := v
    intro h
    have hj : j = j + 1 := congrArg Prod.fst h
    omega
  | inr k =>
    intro h
    have hk : k = k + 1 := congrArg Prod.snd h
    omega

private theorem edge_reachable (e : Edge) :
    (graphOfEnds src dst).Reachable (src e) (dst e) :=
  SimpleGraph.Adj.reachable ⟨⟨e, rfl⟩, src_ne_dst e⟩

private theorem vtx_connected : (graphOfEnds src dst).Preconnected := by
  have horizontal (k j : ℤ) : (graphOfEnds src dst).Reachable (0,k) (j,k) := by
    induction j using Int.induction_on with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ j hj => exact hj.trans (edge_reachable (.inl (j,k)))
    | pred j hj =>
      have he : (graphOfEnds src dst).Reachable (-(j : ℤ)-1,k) (-(j : ℤ),k) := by
        simpa only [src, dst, sub_add_cancel] using edge_reachable (.inl (-(j : ℤ)-1,k))
      exact hj.trans he.symm
  have vertical (k : ℤ) : (graphOfEnds src dst).Reachable (0,0) (0,k) := by
    induction k using Int.induction_on with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k hk => exact hk.trans (edge_reachable (.inr k))
    | pred k hk =>
      have he : (graphOfEnds src dst).Reachable (0,-(k : ℤ)-1) (0,-(k : ℤ)) := by
        simpa only [src, dst, sub_add_cancel] using edge_reachable (.inr (-(k : ℤ)-1))
      exact hk.trans he.symm
  rintro ⟨j,k⟩ ⟨l,m⟩
  exact ((vertical k).trans (horizontal k j)).symm.trans ((vertical m).trans (horizontal m l))

private theorem vtx_no_leaf (v : Vtx) :
    {q : Edge × Bool | (if q.2 then src q.1 else dst q.1) = v}.encard ≠ 1 := by
  obtain ⟨j,k⟩ := v
  apply ne_of_gt
  refine Set.one_lt_encard_iff.mpr ⟨(.inl (j,k), true), (.inl (j-1,k), false), ?_, ?_, ?_⟩
  · rfl
  · simp [dst]
  · simp

private noncomputable def indexMax (r : ℝ) : ℤ := ⌈r / step⌉ + 1

private noncomputable def indexBox (r : ℝ) : Finset ℤ := Finset.Icc (-indexMax r) (indexMax r)

private theorem index_mem {r : ℝ} {j : ℤ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : step * ((j : ℝ) + t) ∈ Icc (-r) r) : j ∈ indexBox r := by
  have hm : r / step ≤ (indexMax r : ℝ) - 1 := by
    unfold indexMax
    push_cast
    linarith [Int.le_ceil (r / step)]
  have hlow : - (r / step) ≤ (j : ℝ) + t := by
    rw [← neg_div]
    exact (div_le_iff₀ step_pos).2 (by linarith [h.1])
  have hhigh : (j : ℝ) + t ≤ r / step :=
    (le_div_iff₀ step_pos).2 (by linarith [h.2])
  have hl : -(indexMax r : ℝ) ≤ (j : ℝ) := by linarith [ht.2]
  have hh : (j : ℝ) ≤ (indexMax r : ℝ) := by linarith [ht.1]
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩

private theorem zig_index {r : ℝ} {j k : ℤ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : arc (.inl (j,k)) t ∈ window r) : j ∈ indexBox r ∧ k ∈ indexBox r := by
  rw [arc_zig j k ht] at h
  exact ⟨index_mem ht h.1, index_mem (zig_bounds _) h.2⟩

private theorem vertical_index {r : ℝ} {k : ℤ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : arc (.inr k) t ∈ window r) : k ∈ indexBox r := by
  rw [arc_vertical] at h
  exact index_mem ht h.2

private noncomputable def zigNet : PlaneNet where
  Vertex := Vtx
  Edge := Edge
  src := src
  dst := dst
  position := position
  position_injective := position_injective
  arc := arc
  arc_zero := fun e => AffineMap.lineMap_apply_zero _ _
  arc_one := fun e => AffineMap.lineMap_apply_one _ _
  arc_continuous := by
    intro e
    have hh : Continuous (fun t : ℝ => (1 - t) • position (src e) + t • position (dst e)) := by
      fun_prop
    have he : arc e = fun t : ℝ => (1-t) • position (src e) + t • position (dst e) :=
      funext fun t => AffineMap.lineMap_apply_module _ _ _
    rw [he]
    exact hh.continuousOn
  arc_injective := fun e =>
    (AffineMap.lineMap_injective ℝ (position_injective.ne (src_ne_dst e))).injOn
  arc_interiors_disjoint := arc_interiors_disjoint
  vertex_avoided := vertex_avoided
  connected := vtx_connected
  infinite := Infinite.of_injective (fun j : ℤ => (Sum.inl (j, 0) : Vtx ⊕ Edge))
    (fun _ _ h => congrArg Prod.fst (Sum.inl.inj h))
  no_leaf := vtx_no_leaf

private theorem on_zig (p : ℝ × ℝ) (k : ℤ) (h : p.2 - zig p.1 = k) :
    scaled p ∈ zigNet.carrier := by
  let j := ⌊p.1⌋
  let t := p.1 - (j : ℝ)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le _), by
      change p.1 - (⌊p.1⌋ : ℝ) ≤ 1
      linarith [Int.lt_floor_add_one p.1]⟩
  have he : arc (.inl (j,k)) t = scaled p := by
    rw [arc_zig j k ht]
    apply congrArg scaled
    have h₁ : (j : ℝ) + t = p.1 := by dsimp [t]; ring
    apply Prod.ext h₁
    change (k : ℝ) + zig ((j : ℝ) + t) = p.2
    rw [h₁]
    linarith
  exact mem_iUnion.mpr ⟨Sum.inl (j,k), t, ht, he⟩

private theorem zig_catches : zigNet.catches := by
  intro C hclosed hc harea
  by_contra hno
  let C' := scaled ⁻¹' C
  have hclosed' : IsClosed C' := hclosed.preimage scaled_continuous
  have hc' : Convex ℝ C' := by
    intro p hp q hq a b ha hb hab
    have he : scaled (a • p + b • q) = a • scaled p + b • scaled q := by
      apply WithLp.ofLp_injective
      apply Prod.ext
      · change step * (a * p.1 + b * q.1) = a * (step * p.1) + b * (step * q.1)
        ring
      · change step * (a * p.2 + b * q.2) = a * (step * p.2) + b * (step * q.2)
        ring
    change scaled (a • p + b • q) ∈ C
    rw [he]
    exact hc hp hq ha hb hab
  have hcont : Continuous (fun p : ℝ × ℝ => p.2 - zig p.1) :=
    continuous_snd.sub (zig_continuous.comp continuous_fst)
  obtain ⟨k, hk⟩ := between_integers hc'.isPreconnected hcont (fun p hp k he =>
    hno ⟨scaled p, hp, on_zig p k he⟩)
  have hbound := band_volume hc' hclosed' hk
  have hu : volume C ≤ ENNReal.ofReal ((step ^ 2) * (5 / 3)) := by
    rw [scaled_volume hclosed, ENNReal.ofReal_mul (sq_nonneg step)]
    gcongr
  have hlt : ENNReal.ofReal (step ^ 2 * (5 / 3)) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)]
    norm_num [step]
  exact hlt.not_ge (harea.trans hu)

private theorem edge_length_equality (p q : ℝ × ℝ) :
    dist (scaled p) (scaled q) = Real.sqrt (step^2 * ((p.1-q.1)^2 + (p.2-q.2)^2)) := by
  rw [WithLp.prod_dist_eq_of_L2]
  change Real.sqrt (dist (step * p.1) (step * q.1) ^ 2 +
      dist (step * p.2) (step * q.2) ^ 2) = _
  simp only [Real.dist_eq, sq_abs]
  congr 1
  ring

private theorem zig_length (j k : ℤ) :
    μH[1] (arc (.inl (j,k)) '' Icc 0 1) ≤ ENNReal.ofReal (109 / 100) := by
  rw [arc, ← segment_eq_image_lineMap, hausdorffMeasure_segment, edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [position, position, edge_length_equality]
  have hj : ((j+1 : ℤ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  have hpow :
      ((rawPosition (j,k)).1 - (rawPosition (j+1,k)).1)^2 +
        ((rawPosition (j,k)).2 - (rawPosition (j+1,k)).2)^2 = 2 := by
    change ((j : ℝ) - ((j+1 : ℤ) : ℝ))^2 +
      (((k : ℝ) + zig (j : ℝ)) - ((k : ℝ) + zig (((j+1 : ℤ) : ℝ))))^2 = 2
    rw [hj]
    rcases zig_linear j (u := 0) (by simp) with ⟨h₀,h₁,_⟩ | ⟨h₀,h₁,_⟩ <;> rw [h₀,h₁] <;> ring
  change Real.sqrt (step^2 * (((rawPosition (j,k)).1 - (rawPosition (j+1,k)).1)^2 +
        ((rawPosition (j,k)).2 - (rawPosition (j+1,k)).2)^2)) ≤ _
  rw [hpow]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [step]⟩

private theorem vertical_length (k : ℤ) :
    μH[1] (arc (.inr k) '' Icc 0 1) ≤ ENNReal.ofReal step := by
  rw [arc, ← segment_eq_image_lineMap, hausdorffMeasure_segment, edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [position, position, edge_length_equality]
  have he :
      ((rawPosition (0,k)).1 - (rawPosition (0,k+1)).1)^2 +
        ((rawPosition (0,k)).2 - (rawPosition (0,k+1)).2)^2 = 1 := by
    simp only [rawPosition, Int.cast_zero, Int.cast_add, Int.cast_one]
    ring
  change Real.sqrt (step^2 * (((rawPosition (0,k)).1 - (rawPosition (0,k+1)).1)^2 +
    ((rawPosition (0,k)).2 - (rawPosition (0,k+1)).2)^2)) ≤ _
  rw [he, mul_one, Real.sqrt_sq step_pos.le]

private theorem window_volume (r : ℝ) (hr : 0 ≤ r) :
    volume (window r) = ENNReal.ofReal (4 * r ^ 2) := by
  have hm := (WithLp.volume_preserving_ofLp (U := ℝ) (V := ℝ)).measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc : MeasurableSet (Icc (-r) r ×ˢ Icc (-r) r)).nullMeasurableSet
  rw [window, hm]
  change ((volume : Measure ℝ).prod volume) (Icc (-r) r ×ˢ Icc (-r) r) = _
  rw [Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

private theorem index_card {r : ℝ} (hr : 1000 ≤ r) :
    ((indexBox r).card : ℝ) ≤ (521/200) * r := by
  have hnr : 0 ≤ r := by linarith
  have hnonneg : 0 ≤ indexMax r := by
    have h := Int.le_ceil (r / step)
    have hh : 0 ≤ (⌈r / step⌉ : ℤ) := by exact_mod_cast (le_trans (div_nonneg hnr step_pos.le) h)
    unfold indexMax
    omega
  have hcard := Int.card_Icc_of_le (a := -indexMax r) (b := indexMax r) (by omega)
  have he : ((indexBox r).card : ℝ) = 2 * (indexMax r : ℝ) + 1 := by
    unfold indexBox
    have hcast : ((Finset.Icc (-indexMax r) (indexMax r)).card : ℝ) =
      (indexMax r : ℝ) + 1 - -(indexMax r : ℝ) := by exact_mod_cast hcard
    linarith
  have hz : (indexMax r : ℝ) < r / step + 2 := by
    unfold indexMax
    push_cast
    linarith [Int.ceil_lt_add_one (r / step)]
  rw [he]
  norm_num [step] at hz
  linarith

-- Bound the length in a window by accounting for every segment that can meet it.
private theorem length_cover (r : ℝ) :
    μH[1] (zigNet.carrier ∩ window r) ≤
      ENNReal.ofReal (((indexBox r).card : ℝ)^2 * (109/100) + ((indexBox r).card : ℝ) * step) := by
  let H : Vtx → Set Plane := fun v => arc (.inl v) '' Icc 0 1
  let V : ℤ → Set Plane := fun k => arc (.inr k) '' Icc 0 1
  let B := indexBox r
  have hsubset : zigNet.carrier ∩ window r ⊆
      (⋃ v ∈ B.product B, H v) ∪ ⋃ k ∈ B, V k := by
    rintro p ⟨h, hp⟩
    rcases mem_iUnion.mp h with ⟨e, t, ht, rfl⟩
    cases e with
    | inl v =>
      obtain ⟨j,k⟩ := v
      exact Or.inl (mem_iUnion.mpr ⟨(j,k), mem_iUnion.mpr
        ⟨Finset.mem_product.mpr (zig_index ht hp), t, ht, rfl⟩⟩)
    | inr k =>
      exact Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨vertical_index ht hp, t, ht, rfl⟩⟩)
  have hH : μH[1] (⋃ v ∈ B.product B, H v) ≤
      (B.product B).card • ENNReal.ofReal (109/100) :=
    (measure_biUnion_finset_le _ _).trans (by
      rw [← Finset.sum_const]
      exact Finset.sum_le_sum (fun v _ => zig_length v.1 v.2))
  have hV : μH[1] (⋃ k ∈ B, V k) ≤ B.card • ENNReal.ofReal step :=
    (measure_biUnion_finset_le _ _).trans (by
      rw [← Finset.sum_const]
      exact Finset.sum_le_sum (fun k _ => vertical_length k))
  have h := (measure_mono hsubset).trans ((measure_union_le _ _).trans (add_le_add hH hV))
  refine h.trans_eq ?_
  change ((indexBox r).product (indexBox r)).card • ENNReal.ofReal (109/100) +
    (indexBox r).card • ENNReal.ofReal step = _
  have hc := Finset.card_product (indexBox r) (indexBox r)
  change ((indexBox r).product (indexBox r)).card = _ at hc
  rw [hc, ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_nsmul,
    ← ENNReal.ofReal_add (by positivity) (by exact nsmul_nonneg step_pos.le _)]
  congr 1
  ring

private theorem length_bound {r : ℝ} (hr : 1000 ≤ r) :
    μH[1] (zigNet.carrier ∩ window r) ≤ ENNReal.ofReal (37/20) * volume (window r) := by
  rw [window_volume r (by linarith), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 37/20)]
  refine (length_cover r).trans (ENNReal.ofReal_le_ofReal ?_)
  let c : ℝ := (indexBox r).card
  have hc : c ≤ (521/200) * r := index_card hr
  have hc₀ : 0 ≤ c := Nat.cast_nonneg _
  have hr₀ : 0 ≤ r := by linarith
  have hc₂ : c^2 ≤ ((521/200)*r)^2 := by gcongr
  have hlin : r ≤ r^2 / 1000 := by nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr hr)]
  change c^2 * (109/100) + c * step ≤ (37/20) * (4*r^2)
  calc
    _ ≤ ((521/200)*r)^2 * (109/100) + ((521/200)*r) * step := by
      exact add_le_add (mul_le_mul_of_nonneg_right hc₂ (by norm_num))
        (mul_le_mul_of_nonneg_right hc step_pos.le)
    _ ≤ _ := by
      norm_num [step] at *
      nlinarith [sq_nonneg r]

private theorem hex_bound : (37/20 : ℝ) < Real.sqrt (2 * Real.sqrt 3) := by
  have h₃ := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have ht : (343/200 : ℝ) < Real.sqrt 3 := by
    by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ (343/200 : ℝ) + Real.sqrt 3 by positivity)
    nlinarith
  have h := Real.sq_sqrt (show 0 ≤ 2 * Real.sqrt 3 by positivity)
  by_contra! hn
  have hh := mul_nonneg (sub_nonneg.mpr hn)
    (show 0 ≤ (37/20 : ℝ) + Real.sqrt (2 * Real.sqrt 3) by positivity)
  nlinarith

private theorem zig_better : zigNet.betterThan (Real.sqrt (2 * Real.sqrt 3)) := by
  refine ⟨37/20, by norm_num, hex_bound, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1000 : ℝ)] with r hr
  exact length_bound hr

end OMA.S_mo_185856

theorem OMA.solution : type_of% @OMA.S_mo_185856.main := by
  exact ⟨OMA.S_mo_185856.zigNet, OMA.S_mo_185856.zig_catches, OMA.S_mo_185856.zig_better⟩

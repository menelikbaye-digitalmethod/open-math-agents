import OMAStatements.S_mo_270358
import Mathlib

namespace OMA.S_mo_270358.W250

open Set MeasureTheory

def W (w : Window) : Set ℝ := Icc w.left w.right

theorem W_meet (c u : Window) : W (meet c u) = W c ∩ W u := by
  simp [W, meet, Set.Icc_inter_Icc]

theorem fin_vol (c : Window) (s : Set ℝ) : volume (W c ∩ s) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (b := volume (W c))
  · simp [W, Real.volume_Icc]
  · exact measure_mono inter_subset_left

theorem meas_U (L : List Window) : MeasurableSet (⋃ w ∈ L, W w) := by
  apply MeasurableSet.biUnion (L.finite_toSet.countable)
  intro w _
  exact measurableSet_Icc

theorem ul (L : List Window) : ∀ c, unionLength L c = volume.real (W c ∩ ⋃ w ∈ L, W w) := by
  induction L with
  | nil => intro c; simp [unionLength]
  | cons u rest ih =>
    intro c
    simp only [unionLength]
    rw [ih c, ih (meet c u)]
    have hset : W c ∩ ⋃ w ∈ u :: rest, W w = (W c ∩ W u) ∪ (W c ∩ ⋃ w ∈ rest, W w) := by
      ext x; simp
      tauto
    have hint : (W c ∩ W u) ∩ (W c ∩ ⋃ w ∈ rest, W w) = W (meet c u) ∩ ⋃ w ∈ rest, W w := by
      rw [W_meet]; ext x; simp; tauto
    have key := measureReal_union_add_inter (μ := volume) (s := W c ∩ W u)
      (t := W c ∩ ⋃ w ∈ rest, W w) ((measurableSet_Icc).inter (meas_U rest))
      (fin_vol c _) (fin_vol c _)
    rw [hint] at key
    rw [hset]
    have h2 : volume.real (W c ∩ W u) = max ((meet c u).right - (meet c u).left) 0 := by
      rw [← W_meet]; simp [W, Real.volume_real_Icc]
    linarith

theorem pulse_full (p z : ℝ) (hp : 0 < p) : pulse p p z := by
  refine ⟨⌊z / p⌋, ?_, ?_⟩
  · have := Int.floor_le (z / p)
    have h := (le_div_iff₀ hp).mp this
    linarith
  · have := Int.lt_floor_add_one (z / p)
    have h := (div_lt_iff₀ hp).mp this
    nlinarith

theorem window_bounds (w p R : ℝ) (hp : 0 < p) (hR : 0 ≤ R) (v : Window)
    (hv : v ∈ windows w p R) : 0 ≤ v.left ∧ v.right ≤ R := by
  unfold windows at hv
  split_ifs at hv with h
  · simp at hv; subst hv; simp [hR]
  · simp at hv
    obtain ⟨i, _, rfl⟩ := hv
    refine ⟨by positivity, min_le_left _ _⟩

theorem window_pulse (w p R : ℝ) (hp : 0 < p) (v : Window)
    (hv : v ∈ windows w p R) (z : ℝ) (hz : z ∈ W v) : pulse w p z := by
  unfold windows at hv
  split_ifs at hv with h
  · subst h; exact pulse_full w z hp
  · simp at hv
    obtain ⟨i, _, rfl⟩ := hv
    simp [W] at hz
    exact ⟨i, by exact_mod_cast hz.1, by exact_mod_cast hz.2.2⟩

theorem cover (w p R s t : ℝ) (hw : 0 ≤ w) (hwp : w ≤ p) (hp : 0 < p) (hs : 0 ≤ s)
    (hst : s ≤ t) (htR : t ≤ R) (h : ∀ z ∈ Icc s t, pulse w p z) :
    ∃ u ∈ windows w p R, u.left ≤ s ∧ t ≤ u.right := by
  by_cases hE : w = p
  · refine ⟨⟨0, R⟩, ?_, hs, htR⟩
    simp [windows, hE]
  have hlt : w < p := lt_of_le_of_ne hwp hE
  obtain ⟨j, hj1, hj2⟩ := h s ⟨le_rfl, hst⟩
  have ht : t ≤ (j : ℝ) * p + w := by
    by_contra hc
    push_neg at hc
    set q := min t (((j : ℝ) * p + w + ((j : ℝ) + 1) * p) / 2) with hq
    have hq1 : (j : ℝ) * p + w < q := by
      rw [hq]; apply lt_min hc; linarith
    have hq2 : q < ((j : ℝ) + 1) * p := by
      rw [hq]; apply lt_of_le_of_lt (min_le_right _ _); linarith
    have hqs : s ≤ q := by linarith
    have hqt : q ≤ t := min_le_left _ _
    obtain ⟨i, hi1, hi2⟩ := h q ⟨hqs, hqt⟩
    have : (i : ℝ) < (j : ℝ) + 1 := by
      by_contra hc2; push_neg at hc2
      nlinarith
    have hij : i ≤ j := by
      have : (i : ℝ) < ((j + 1 : ℤ) : ℝ) := by push_cast; exact this
      have := Int.cast_lt.mp this
      omega
    rcases lt_or_eq_of_le hij with hl | he
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
      nlinarith
    · subst he; linarith
  have hj0 : 0 ≤ j := by
    have : (-1 : ℝ) < j := by
      by_contra hc; push_neg at hc
      nlinarith
    have : (-1 : ℤ) < j := by exact_mod_cast this
    omega
  have hjR : (j.toNat : ℝ) ≤ R / p := by
    rw [le_div_iff₀ hp]
    have : ((j.toNat : ℤ) : ℝ) = (j : ℝ) := by rw [Int.toNat_of_nonneg hj0]
    push_cast at this
    rw [this]; linarith
  refine ⟨⟨(j.toNat : ℝ) * p, min R ((j.toNat : ℝ) * p + w)⟩, ?_, ?_, ?_⟩
  · simp only [windows, hE, if_false, List.mem_map, List.mem_range]
    refine ⟨j.toNat, ?_, rfl⟩
    have := Nat.le_floor hjR
    omega
  · have : ((j.toNat : ℤ) : ℝ) = (j : ℝ) := by rw [Int.toNat_of_nonneg hj0]
    push_cast at this
    simp only [this]; exact hj1
  · have : ((j.toNat : ℤ) : ℝ) = (j : ℝ) := by rw [Int.toNat_of_nonneg hj0]
    push_cast at this
    simp only [this]; exact le_min htR ht

theorem mem_phases (K r : ℝ) (u v : Window) : r ∈ W (phases K u v) ↔
    (u.left + K ≤ u.right ∧ v.left + K ≤ v.right ∧ u.left - v.right + K ≤ r ∧
      r ≤ u.right - v.left - K) := by
  unfold phases
  split_ifs with h
  · simp [W, h]
  · simp only [W, mem_Icc]
    constructor
    · intro h'; linarith [h'.1, h'.2]
    · intro h'; exact absurd ⟨h'.1, h'.2.1⟩ h

theorem fav_eq (k a b T S : ℝ) (hT : 0 < T) (hS : 0 < S) (ha : 0 ≤ a) (haT : a ≤ T)
    (hb : 0 ≤ b) (hbS : b ≤ S) :
    favourable k a b T S = W ⟨0, T⟩ ∩ ⋃ w ∈ ((windows a T (2 * T)).flatMap fun u =>
      (windows b S T).map fun v => phases (max k 0) u v), W w := by
  ext r
  simp only [favourable, mem_setOf_eq, mem_inter_iff, mem_iUnion, List.mem_flatMap,
    List.mem_map, exists_prop]
  constructor
  · rintro ⟨hr, x, y, hx, hxy, hyT, hk, h⟩
    refine ⟨by simpa [W] using hr, ?_⟩
    obtain ⟨u, hu, hu1, hu2⟩ := cover a T (2 * T) (x + r) (y + r) ha haT hT
      (by linarith [hr.1]) (by linarith) (by linarith [hr.2])
      (fun z hz => by
        have := (h (z - r) ⟨by linarith [hz.1], by linarith [hz.2]⟩).1
        simpa using this)
    obtain ⟨v, hv, hv1, hv2⟩ := cover b S T x y hb hbS hS hx hxy hyT
      (fun z hz => (h z hz).2)
    refine ⟨phases (max k 0) u v, ⟨u, hu, v, hv, rfl⟩, ?_⟩
    rw [mem_phases]
    have hK : max k 0 ≤ y - x := max_le hk (by linarith)
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hr, w, ⟨u, hu, v, hv, rfl⟩, hw⟩
    simp only [W, mem_Icc] at hr
    rw [mem_phases] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    have hK0 : 0 ≤ max k 0 := le_max_right _ _
    have hKk : k ≤ max k 0 := le_max_left _ _
    obtain ⟨hv0, hvT⟩ := window_bounds b S T hS hT.le v hv
    refine ⟨hr, max (u.left - r) v.left, min (u.right - r) v.right, ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans hv0 (le_max_right _ _)
    · apply max_le <;> apply le_min <;> linarith
    · exact le_trans (min_le_right _ _) hvT
    · have : max k 0 ≤ min (u.right - r) v.right - max (u.left - r) v.left := by
        rcases le_total (u.right - r) v.right with h5 | h5 <;>
        rcases le_total (u.left - r) v.left with h6 | h6 <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h5, h6] <;> linarith
      linarith
    · intro z hz
      obtain ⟨hz1, hz2⟩ := hz
      refine ⟨window_pulse a T (2 * T) hT u hu (z + r) ?_, window_pulse b S T hS v hv z ?_⟩
      · simp only [W, mem_Icc]
        constructor
        · linarith [le_max_left (u.left - r) v.left]
        · linarith [min_le_left (u.right - r) v.right]
      · simp only [W, mem_Icc]
        exact ⟨le_trans (le_max_right _ _) hz1, le_trans hz2 (min_le_right _ _)⟩

theorem lit (w p : ℝ) (hp : 0 < p) (hw : 0 ≤ w) (hwp : w ≤ p) :
    (∃ f : ℝ → Prop, literalPulse w p f) ↔ w = p := by
  constructor
  · rintro ⟨f, hper, hf⟩
    have h0 := (hf 0 ⟨le_rfl, hp.le⟩).mpr ⟨le_rfl, hw⟩
    have hp' : f p := by
      have := hper 0
      simp only [zero_add] at this
      rw [this]; exact h0
    have := ((hf p ⟨hp.le, le_rfl⟩).mp hp').2
    linarith
  · rintro rfl
    refine ⟨fun _ => True, ?_, ?_⟩
    · intro x; rfl
    · intro x hx; simp [hx]

end OMA.S_mo_270358.W250

open OMA.S_mo_270358 OMA.S_mo_270358.W250 in
theorem OMA.solution : type_of% @OMA.S_mo_270358.main := by
  intro k a b T S hT hS ha haT hb hbS
  refine ⟨?_, lit a T hT ha haT, lit b S hS hb hbS⟩
  rw [fav_eq k a b T S hT hS ha haT hb hbS, overlapProbability, ul]

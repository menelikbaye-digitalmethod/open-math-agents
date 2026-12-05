import OMAStatements.S_mo_463090
import Mathlib

-- Metric: K = {x} with the balls of radius 1/(n+1). Locally compact Hausdorff: K = f^-1 {1} for an
-- Urysohn function f with compact support, outer base f > 1 - 1/(n+1). Weight: with disjoint open
-- U a y, V a y for each pair, the sets W a n ∩ ⋂ y ∈ t, U a y form a basis of size |X|.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_463090
open OMA.S_mo_463090
open TopologicalSpace Topology Set

theorem finite_case (X : Type) [TopologicalSpace X] [T1Space X] [Finite X] :
    WeightLeCard X := by
  refine ⟨Set.range (fun x : X => ({x} : Set X)), ?_, Cardinal.mk_range_le⟩
  convert isTopologicalBasis_singletons X using 1
  ext s
  simp [eq_comm]

theorem weight_le (X : Type) [TopologicalSpace X] [T2Space X] (hP : PointCountableType X) :
    WeightLeCard X := by
  rcases finite_or_infinite X with hX | hX
  · exact finite_case X
  have key : ∀ x y : X, ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧
      (x ≠ y → x ∈ u ∧ y ∈ v ∧ Disjoint u v) := by
    intro x y
    by_cases h : x = y
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, fun h1 => absurd h h1⟩
    · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation h
      exact ⟨u, v, hu, hv, fun _ => ⟨hxu, hyv, huv⟩⟩
  choose U V hU hV hUV using key
  choose K hKc hxK W hW hWb using hP
  refine ⟨Set.range (fun q : Finset X × X × ℕ => W q.2.1 q.2.2 ∩ ⋂ y ∈ q.1, U q.2.1 y),
    ?_, ?_⟩
  · apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨q, rfl⟩
      exact (hW q.2.1 q.2.2).1.inter (isOpen_biInter_finset fun y _ => hU q.2.1 y)
    · intro a O ha hO
      have hC : IsCompact (K a \ O) := (hKc a).diff hO
      have hne : ∀ y ∈ K a \ O, a ≠ y := by
        rintro y ⟨-, hyO⟩ rfl
        exact hyO ha
      obtain ⟨t, htC, hcover⟩ := hC.elim_nhds_subcover (fun y => V a y)
        (fun y hy => (hV a y).mem_nhds ((hUV a y (hne y hy)).2.1))
      have hopen : IsOpen (O ∪ ⋃ y ∈ t, V a y) :=
        hO.union (isOpen_biUnion fun y _ => hV a y)
      have hsub : K a ⊆ O ∪ ⋃ y ∈ t, V a y := by
        intro z hz
        by_cases hzO : z ∈ O
        · exact Or.inl hzO
        · exact Or.inr (hcover ⟨hz, hzO⟩)
      obtain ⟨n, hn⟩ := hWb a _ hopen hsub
      refine ⟨_, ⟨(t, a, n), rfl⟩, ⟨(hW a n).2 (hxK a), ?_⟩, ?_⟩
      · simp only [mem_iInter]
        intro y hy
        exact (hUV a y (hne y (htC y hy))).1
      · rintro z ⟨hzW, hzU⟩
        rcases hn hzW with hzO | hzV
        · exact hzO
        · obtain ⟨y, hy, hzV⟩ := mem_iUnion₂.mp hzV
          have hzU' : z ∈ U a y := by
            simp only [mem_iInter] at hzU
            exact hzU y hy
          exact absurd ⟨hzU', hzV⟩ (Set.disjoint_iff.mp (hUV a y (hne y (htC y hy))).2.2 ·)
  · calc Cardinal.mk _ ≤ Cardinal.mk (Finset X × X × ℕ) := Cardinal.mk_range_le
      _ = Cardinal.mk X := by
        rw [Cardinal.mk_prod, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
          Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_finset_of_infinite, Cardinal.mk_nat,
          Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk X),
          Cardinal.mul_eq_self (Cardinal.aleph0_le_mk X)]

theorem metric_pct (X : Type) [MetricSpace X] : PointCountableType X := by
  intro x
  refine ⟨{x}, isCompact_singleton, rfl, fun n => Metric.ball x (1 / ((n : ℝ) + 1)),
    fun n => ⟨Metric.isOpen_ball, ?_⟩, ?_⟩
  · rw [singleton_subset_iff]
    exact Metric.mem_ball_self (by positivity)
  · intro O hO hxO
    obtain ⟨e, epos, he⟩ := Metric.isOpen_iff.mp hO x (hxO rfl)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt epos
    exact ⟨n, (Metric.ball_subset_ball hn.le).trans he⟩

theorem locallyCompact_pct (X : Type) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] : PointCountableType X := by
  intro x
  obtain ⟨f, hf1, -, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x)) isClosed_empty (disjoint_empty _)
  have hfx : f x = 1 := hf1 rfl
  have hpos : ∀ n : ℕ, (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hlt : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) < 1 := by
    intro n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hsupp : ∀ z, 0 < f z → z ∈ tsupport f := fun z hz =>
    subset_tsupport f (Function.mem_support.mpr hz.ne')
  refine ⟨f ⁻¹' {1}, hfc.of_isClosed_subset (isClosed_singleton.preimage f.continuous)
    (fun z hz => hsupp z (by have h1 : f z = 1 := hz; rw [h1]; exact one_pos)),
    hfx, fun n => f ⁻¹' Ioi (1 - 1 / ((n : ℝ) + 1)), fun n => ⟨isOpen_Ioi.preimage f.continuous,
    fun z hz => by
      rw [mem_preimage, mem_singleton_iff] at hz
      rw [mem_preimage, mem_Ioi, hz]
      exact hlt n⟩, ?_⟩
  intro O hO hKO
  have hD : IsCompact (tsupport f \ O) := hfc.diff hO
  rcases (tsupport f \ O).eq_empty_or_nonempty with hDe | hDn
  · refine ⟨0, fun z hz => ?_⟩
    have hz0 : 0 < f z := lt_of_le_of_lt (hpos 0) hz
    by_contra hzO
    have : z ∈ tsupport f \ O := ⟨hsupp z hz0, hzO⟩
    rw [hDe] at this
    exact this
  · obtain ⟨w, hwD, hwmax⟩ := hD.exists_isMaxOn hDn f.continuous.continuousOn
    have hfw : f w < 1 := by
      rcases lt_or_eq_of_le (hf01 w).2 with h | h
      · exact h
      · exact absurd (hKO (by rw [mem_preimage, h]; rfl)) hwD.2
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hfw)
    refine ⟨n, fun z hz => ?_⟩
    rw [mem_preimage, mem_Ioi] at hz
    by_contra hzO
    have hz0 : 0 < f z := lt_of_le_of_lt (hpos n) hz
    have hzD : z ∈ tsupport f \ O := ⟨hsupp z hz0, hzO⟩
    have hle : f z ≤ f w := hwmax hzD
    linarith

theorem solution :
    (∀ (X : Type) [MetricSpace X], PointCountableType X) ∧
    (∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
      PointCountableType X) ∧
    (∀ (X : Type) [TopologicalSpace X] [T2Space X], PointCountableType X → WeightLeCard X) :=
  ⟨fun X _ => metric_pct X, fun X _ _ _ => locallyCompact_pct X, fun X _ _ h => weight_le X h⟩

end OMA.P_mo_463090

theorem OMA.solution : type_of% @OMA.S_mo_463090.main := OMA.P_mo_463090.solution

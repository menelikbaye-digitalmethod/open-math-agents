import OMAStatements.S_mo_165154
import Mathlib

open OMA.S_mo_165154 in
theorem OMA.solution : type_of% @OMA.S_mo_165154.main := by
  intro n m K selfDual A c b hne hbdd
  have h0 : (0 : Coord n) ∈ K := (selfDual 0).2 (by intro z _; simp)
  have hmem : ∀ y, (costs K A c y).Nonempty ↔ y ∈ A '' (K : Set (Coord n)) := by
    intro y
    constructor
    · rintro ⟨v, x, hx, hAx, _⟩
      exact ⟨x, hx, hAx⟩
    · rintro ⟨x, hx, hAx⟩
      exact ⟨c x, x, hx, hAx, rfl⟩
  constructor
  · intro hb
    have hUo : IsOpen (interior (A '' (K : Set (Coord n)))) := isOpen_interior
    have hUS : interior (A '' (K : Set (Coord n))) ⊆ A '' (K : Set (Coord n)) := interior_subset
    have hUconv : Convex ℝ (interior (A '' (K : Set (Coord n)))) :=
      (K.convex.linear_image A).interior
    have comb : ∀ (a a' : ℝ), 0 ≤ a → 0 ≤ a' → ∀ x x' : Coord n, x ∈ K → x' ∈ K →
        (a • x + a' • x') ∈ K := by
      intro a a' ha ha' x x' hx hx'
      rcases ha.eq_or_lt with rfl | ha
      · rcases ha'.eq_or_lt with rfl | ha'
        · simpa using h0
        · simpa using K.smul_mem ha' hx'
      · rcases ha'.eq_or_lt with rfl | ha'
        · simpa using K.smul_mem ha hx
        · exact K.add_mem (K.smul_mem ha hx) (K.smul_mem ha' hx')
    have hD : ∀ y ∈ interior (A '' (K : Set (Coord n))),
        (costs K A c y).Nonempty ∧ BddBelow (costs K A c y) := by
      intro y hy
      refine ⟨(hmem y).2 (hUS hy), ?_⟩
      have hcont : Continuous (fun s : ℝ => b + s • (b - y)) := by fun_prop
      have hpre := hUo.preimage hcont
      have h0m : (0:ℝ) ∈ (fun s : ℝ => b + s • (b - y)) ⁻¹' interior (A '' (K : Set (Coord n))) := by
        simpa using hb
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre 0 h0m
      have hex : ∃ s : ℝ, 0 < s ∧ b + s • (b - y) ∈ interior (A '' (K : Set (Coord n))) := by
        refine ⟨ε/2, by positivity, hball ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        linarith
      obtain ⟨s, hspos, hsmem⟩ := hex
      obtain ⟨x', hx', hAx'⟩ := hUS hsmem
      obtain ⟨L, hL⟩ := hbdd
      have hne1 : (1 + s) ≠ 0 := by positivity
      refine ⟨((1+s)*L - c x')/s, ?_⟩
      rintro v ⟨x, hx, hAx, rfl⟩
      have hxx : ((1+s)⁻¹ • x' + (s/(1+s)) • x) ∈ K :=
        comb _ _ (by positivity) (by positivity) _ _ hx' hx
      have hA : A ((1+s)⁻¹ • x' + (s/(1+s)) • x) = b := by
        rw [map_add, map_smul, map_smul, hAx', hAx]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp
        ring
      have this := hL (show c ((1+s)⁻¹ • x' + (s/(1+s)) • x) ∈ costs K A c b from ⟨_, hxx, hA, rfl⟩)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
      have e : (1+s) * ((1+s)⁻¹ * c x' + s/(1+s) * c x) = c x' + s * c x := by
        field_simp
      have h2 : (1+s) * L ≤ (1+s) * ((1+s)⁻¹ * c x' + s/(1+s) * c x) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      rw [e] at h2
      rw [div_le_iff₀ hspos]
      linarith
    have hconv : ConvexOn ℝ (interior (A '' (K : Set (Coord n)))) (fun y => sInf (costs K A c y)) := by
      refine ⟨hUconv, ?_⟩
      intro y1 hy1 y2 hy2 a a' ha ha' haa
      obtain ⟨ne1, bd1⟩ := hD y1 hy1
      obtain ⟨ne2, bd2⟩ := hD y2 hy2
      have hy : a • y1 + a' • y2 ∈ interior (A '' (K : Set (Coord n))) := hUconv hy1 hy2 ha ha' haa
      obtain ⟨ne3, bd3⟩ := hD _ hy
      simp only [smul_eq_mul]
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨v1, ⟨x1, hx1, hAx1, rfl⟩, hv1⟩ :=
        exists_lt_of_csInf_lt ne1 (lt_add_of_pos_right (sInf (costs K A c y1)) hε)
      obtain ⟨v2, ⟨x2, hx2, hAx2, rfl⟩, hv2⟩ :=
        exists_lt_of_csInf_lt ne2 (lt_add_of_pos_right (sInf (costs K A c y2)) hε)
      have hxK := comb a a' ha ha' x1 x2 hx1 hx2
      have hmemc : c (a • x1 + a' • x2) ∈ costs K A c (a • y1 + a' • y2) :=
        ⟨_, hxK, by rw [map_add, map_smul, map_smul, hAx1, hAx2], rfl⟩
      have h1 := csInf_le bd3 hmemc
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left hv1.le ha
      have h3 := mul_le_mul_of_nonneg_left hv2.le ha'
      have h4 : a * ε + a' * ε = ε := by rw [← add_mul, haa, one_mul]
      linarith
    have hc := hconv.continuousOn hUo
    refine ⟨?_, hc.continuousAt (hUo.mem_nhds hb)⟩
    filter_upwards [hUo.mem_nhds hb] with y hy using hD y hy
  · rintro ⟨hev, _⟩
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hev] with y hy
    exact (hmem y).1 hy.1

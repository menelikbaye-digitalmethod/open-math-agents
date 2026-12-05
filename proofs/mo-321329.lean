import OMAStatements.S_mo_321329
import Mathlib

namespace MO321329

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma ball_sub {Ω : Set E} (hΩ : IsOpen Ω) {y : E} (hy : y ∈ Ω) :
    ball y (infDist y (frontier Ω)) ⊆ Ω := by
  rcases (ball y (infDist y (frontier Ω))).eq_empty_or_nonempty with h | h
  · rw [h]; exact empty_subset _
  have hr : 0 < infDist y (frontier Ω) := by
    obtain ⟨z, hz⟩ := h
    exact lt_of_le_of_lt dist_nonneg hz
  refine (convex_ball y _).isPreconnected.subset_of_closure_inter_subset hΩ
    ⟨y, mem_ball_self hr, hy⟩ ?_
  rintro z ⟨hzc, hzb⟩
  by_contra hz
  have hzf : z ∈ frontier Ω := by
    rw [frontier, hΩ.interior_eq]; exact ⟨hzc, hz⟩
  have := infDist_le_dist_of_mem (x := y) hzf
  rw [mem_ball, dist_comm] at hzb
  linarith

lemma add_mem {Ω : Set E} (hΩ : IsOpen Ω) {y u : E} (hy : y ∈ Ω)
    (hu : ‖u‖ < infDist y (frontier Ω) ∨ u = 0) : y + u ∈ Ω := by
  rcases hu with hu | rfl
  · apply ball_sub hΩ hy
    rw [mem_ball, dist_eq_norm]; simpa using hu
  · simpa using hy

lemma concave {Ω : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) (hne : (frontier Ω).Nonempty)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * infDist x (frontier Ω) + b * infDist y (frontier Ω) ≤
      infDist (a • x + b • y) (frontier Ω) := by
  set dx := infDist x (frontier Ω)
  set dy := infDist y (frontier Ω)
  set R := a * dx + b * dy
  have hdx : 0 ≤ dx := infDist_nonneg
  have hdy : 0 ≤ dy := infDist_nonneg
  rw [le_infDist hne]
  intro f hf
  by_contra hlt
  rw [not_le] at hlt
  have hR : 0 < R := lt_of_le_of_lt dist_nonneg hlt
  set w := f - (a • x + b • y)
  have hw : ‖w‖ < R := by rw [← dist_eq_norm, dist_comm]; exact hlt
  set u := (dx / R) • w
  set v := (dy / R) • w
  have hu : ‖u‖ < dx ∨ u = 0 := by
    rcases hdx.lt_or_eq with h | h
    · left
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hdx hR.le)]
      calc dx / R * ‖w‖ < dx / R * R := by
            exact mul_lt_mul_of_pos_left hw (div_pos h hR)
        _ = dx := by field_simp
    · right; simp [u, ← h]
  have hv : ‖v‖ < dy ∨ v = 0 := by
    rcases hdy.lt_or_eq with h | h
    · left
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hdy hR.le)]
      calc dy / R * ‖w‖ < dy / R * R := by
            exact mul_lt_mul_of_pos_left hw (div_pos h hR)
        _ = dy := by field_simp
    · right; simp [v, ← h]
  have h1 := add_mem hΩ hx hu
  have h2 := add_mem hΩ hy hv
  have hmem := hc h1 h2 ha hb hab
  have heq : a • (x + u) + b • (y + v) = f := by
    have hsum : a * (dx / R) + b * (dy / R) = 1 := by
      calc a * (dx / R) + b * (dy / R) = R / R := by simp only [R]; ring
        _ = 1 := div_self hR.ne'
    simp only [u, v, smul_add, smul_smul]
    have : a • x + (a * (dx / R)) • w + (b • y + (b * (dy / R)) • w) =
        (a • x + b • y) + (a * (dx / R) + b * (dy / R)) • w := by
      rw [add_smul]; abel
    rw [this, hsum, one_smul]
    simp [w]
  rw [heq] at hmem
  have := hΩ.inter_frontier_eq
  exact (Set.eq_empty_iff_forall_notMem.mp this) f ⟨hmem, hf⟩

end MO321329

theorem OMA.solution : type_of% @OMA.S_mo_321329.main := by
  intro n Ω hΩ _ hc _
  by_cases hx0 : ∃ x0 ∈ Ω, 0 < Metric.infDist x0 (frontier Ω)
  · obtain ⟨x0, hx0Ω, hx0d⟩ := hx0
    have hne : (frontier Ω).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, Metric.infDist_empty] at hx0d
      exact lt_irrefl _ hx0d
    refine ⟨Metric.infDist x0 (frontier Ω), hx0d, fun α hα hαε => ?_⟩
    have hcont : Continuous fun x => Metric.infDist x (frontier Ω) := Metric.continuous_infDist_pt _
    have hEo : IsOpen {x | x ∈ Ω ∧ α < Metric.infDist x (frontier Ω)} :=
      hΩ.inter (isOpen_lt continuous_const hcont)
    rw [frontier, hEo.interior_eq]
    ext x
    constructor
    · rintro ⟨hxc, hxE⟩
      have hcl : closure {x | x ∈ Ω ∧ α < Metric.infDist x (frontier Ω)} ⊆
          closure Ω ∩ {x | α ≤ Metric.infDist x (frontier Ω)} := by
        apply closure_minimal
        · rintro z ⟨hz1, hz2⟩
          exact ⟨subset_closure hz1, hz2.le⟩
        · exact isClosed_closure.inter (isClosed_le continuous_const hcont)
      obtain ⟨h1, h2⟩ := hcl hxc
      have hxΩ : x ∈ Ω := by
        by_contra hxn
        have hxf : x ∈ frontier Ω := by
          rw [frontier, hΩ.interior_eq]; exact ⟨h1, hxn⟩
        simp only [Set.mem_ofPred_eq] at h2
        rw [Metric.infDist_zero_of_mem hxf] at h2
        linarith
      refine ⟨hxΩ, ?_⟩
      simp only [Set.mem_ofPred_eq, not_and, not_lt] at hxE h2
      exact le_antisymm (hxE hxΩ) h2
    · rintro ⟨hxΩ, hxd⟩
      refine ⟨?_, fun h => by have h2 := h.2; rw [hxd] at h2; exact lt_irrefl _ h2⟩
      have hseg : openSegment ℝ x x0 ⊆ {x | x ∈ Ω ∧ α < Metric.infDist x (frontier Ω)} := by
        rintro z ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨hc hxΩ hx0Ω ha.le hb.le hab, ?_⟩
        have := MO321329.concave hΩ hc hne hxΩ hx0Ω ha.le hb.le hab
        rw [hxd] at this
        have : α = a * α + b * α := by rw [← add_mul, hab, one_mul]
        nlinarith
      exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ x x0))
  · refine ⟨1, one_pos, fun α hα _ => ?_⟩
    simp only [not_exists, not_and, not_lt] at hx0
    have h1 : {x | x ∈ Ω ∧ α < Metric.infDist x (frontier Ω)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hx; linarith [hx0 x hx]
    have h2 : {x | x ∈ Ω ∧ Metric.infDist x (frontier Ω) = α} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx h; linarith [hx0 x hx]
    rw [h1, h2, frontier_empty]

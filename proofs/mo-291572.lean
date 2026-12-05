import OMAStatements.S_mo_291572
import Mathlib

namespace OMA.P_mo_291572

open MeasureTheory Filter Metric Set
open scoped Topology

noncomputable def par {E : Type*} [PseudoMetricSpace E] (S : Set E) (r : ℝ) : Set E :=
  ⋃ x ∈ S, Metric.closedBall x r

lemma par_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (x : E) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    par (closedBall x r) t = closedBall x (t + r) := by
  rw [par, ← (isCompact_closedBall x r).cthickening_eq_biUnion_closedBall ht]
  exact cthickening_closedBall ht hr x

lemma par_union {E : Type*} [PseudoMetricSpace E] (s t : Set E) (r : ℝ) :
    par (s ∪ t) r = par s r ∪ par t r := by
  simp only [par, mem_union, iUnion_or, iUnion_union_distrib]

lemma disk_volume (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    (volume (closedBall x r)).toReal = Real.pi * r ^ 2 := by
  rw [InnerProductSpace.volume_closedBall_of_dim_even (k := 1) (by simp) x r]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal, hr,
    Real.pi_pos.le, mul_comm]

lemma disks_volume (x y : EuclideanSpace ℝ (Fin 2)) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r + s < dist x y) :
    (volume (closedBall x r ∪ closedBall y s)).toReal = Real.pi * (r ^ 2 + s ^ 2) := by
  have hd : Disjoint (closedBall x r) (closedBall y s) := Metric.closedBall_disjoint_closedBall h
  rw [measure_union hd measurableSet_closedBall]
  rw [ENNReal.toReal_add measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne]
  rw [disk_volume x hr, disk_volume y hs]
  ring

noncomputable def vol2 (s : Set (EuclideanSpace ℝ (Fin 2))) : ℝ := (volume s).toReal
noncomputable def cont2 (s : Set (EuclideanSpace ℝ (Fin 2))) : EReal :=
  Filter.liminf (fun ε : ℝ => (((vol2 (par s ε) - vol2 s) / ε : ℝ) : EReal)) (𝓝[>] 0)

lemma disks_content (x y : EuclideanSpace ℝ (Fin 2)) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r + s < dist x y) :
    cont2 (closedBall x r ∪ closedBall y s) = ((2 * Real.pi * (r+s) : ℝ) : EReal) := by
  let f : ℝ → ℝ := fun ε => (vol2 (par (closedBall x r ∪ closedBall y s) ε) -
    vol2 (closedBall x r ∪ closedBall y s)) / ε
  have he : f =ᶠ[𝓝[>] 0] fun ε => 2 * Real.pi * (r+s) + 2 * Real.pi * ε := by
    have h₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    have h₂ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < (dist x y - (r+s))/2 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
    filter_upwards [h₁, h₂] with ε hε hε'
    have hd : (ε+r) + (ε+s) < dist x y := by linarith
    have hv := disks_volume x y (show 0 ≤ ε+r by linarith) (show 0 ≤ ε+s by linarith) hd
    have hv0 := disks_volume x y hr hs h
    simp only [f, par_union, par_ball x hr hε.le, par_ball y hs hε.le, vol2]
    rw [hv, hv0]
    field_simp
   
    ring
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (2 * Real.pi * (r+s))) := by
    apply Filter.Tendsto.congr' he.symm
    have hc : Continuous (fun ε : ℝ => 2 * Real.pi * (r+s) + 2 * Real.pi * ε) := by fun_prop
    simpa using ((hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
  exact (EReal.tendsto_coe.mpr ht).liminf_eq

noncomputable def p : EuclideanSpace ℝ (Fin 2) := 0
noncomputable def q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 10
lemma pq : dist p q = 10 := by
  simp [p, q, dist_zero_left]

open OMA.S_mo_291572
noncomputable def exampleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall p 1 ∪ closedBall q 2

lemma example_par {t : ℝ} (ht : 0 ≤ t) :
    parallel exampleSet t = closedBall p (t+1) ∪ closedBall q (t+2) := by
  change par (closedBall p 1 ∪ closedBall q 2) t = _
  rw [par_union, par_ball p (by norm_num) ht, par_ball q (by norm_num) ht]

lemma example_compact : IsCompact exampleSet :=
  (isCompact_closedBall p 1).union (isCompact_closedBall q 2)

lemma example_nonempty : exampleSet.Nonempty := by
  exact ⟨p, Or.inl (mem_closedBall_self (by norm_num))⟩

lemma example_area_one : vol (parallel exampleSet 1) = 13 * Real.pi := by
  rw [example_par (by norm_num)]
  change vol2 (closedBall p (1+1) ∪ closedBall q (1+2)) = _
  rw [vol2, disks_volume p q (by norm_num) (by norm_num) (by rw [pq]; norm_num)]
  ring

lemma example_area_two : vol (parallel exampleSet 2) = 25 * Real.pi := by
  rw [example_par (by norm_num)]
  change vol2 (closedBall p (2+1) ∪ closedBall q (2+2)) = _
  rw [vol2, disks_volume p q (by norm_num) (by norm_num) (by rw [pq]; norm_num)]
  ring

lemma example_content_one : content (parallel exampleSet 1) = ((10 * Real.pi : ℝ) : EReal) := by
  rw [example_par (by norm_num)]
  change cont2 (closedBall p (1+1) ∪ closedBall q (1+2)) = _
  rw [disks_content p q (by norm_num) (by norm_num) (by rw [pq]; norm_num)]
  congr 1
  ring

lemma example_content_two : content (parallel exampleSet 2) = ((14 * Real.pi : ℝ) : EReal) := by
  rw [example_par (by norm_num)]
  change cont2 (closedBall p (2+1) ∪ closedBall q (2+2)) = _
  rw [disks_content p q (by norm_num) (by norm_num) (by rw [pq]; norm_num)]
  congr 1
  ring

lemma ratio_contradiction : ratio exampleSet 1 < ratio exampleSet 2 := by
  simp only [ratio, example_area_one, example_area_two, example_content_one,
    example_content_two, Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat]
  rw [← EReal.coe_div, ← EReal.coe_div]
  exact_mod_cast (show 10 * Real.pi / ((13 * Real.pi) ^ ((1 : ℝ) / 2)) < 14 * Real.pi / ((25 * Real.pi) ^ ((1 : ℝ) / 2)) by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hp := Real.pi_pos
    have hs1 : 0 < Real.sqrt (13 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hs2 : 0 < Real.sqrt (25 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have h1 : (Real.sqrt (13 * Real.pi)) ^ 2 = 13 * Real.pi := Real.sq_sqrt (by positivity)
    have h2 : (Real.sqrt (25 * Real.pi)) ^ 2 = 25 * Real.pi := Real.sq_sqrt (by positivity)
    apply (div_lt_div_iff₀ hs1 hs2).2
    have hsq : (10 * Real.pi * Real.sqrt (25 * Real.pi)) ^ 2 <
        (14 * Real.pi * Real.sqrt (13 * Real.pi)) ^ 2 := by nlinarith [sq_nonneg Real.pi, mul_pos hp hp]
    nlinarith [mul_pos hp hs1, mul_pos hp hs2])


end OMA.P_mo_291572

open OMA.P_mo_291572

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291572.main) := by
  intro h
  have := h 2 (by norm_num) exampleSet example_compact example_nonempty 1 2 (by norm_num) (by norm_num) (by rw [example_area_one]; positivity) (by rw [example_area_two]; positivity)
  exact (not_le_of_gt ratio_contradiction) this

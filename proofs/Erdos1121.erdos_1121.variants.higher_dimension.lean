import FormalConjectures.ErdosProblems.«1121»

/-!
Original formalization by @vkascheev. This shortening simplifies the projection
bound and the normalized-vector and weighted-center calculations.

A nonseparable family of balls is covered by the ball of total radius about its
radius-weighted center. We first bound the right endpoints of its projections.
-/

-- Problem: Erdős Problem 1121 — higher dimension
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1121.lean:64 (declaration Erdos1121.erdos_1121.variants.higher_dimension)
-- Credit: @vkascheev (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Finset
open scoped BigOperators

namespace Erdos1121Cover

lemma eg {n : ℕ} (t r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hcut : ∀ x : ℝ, (∀ k, x ∉ Set.Icc (t k - r k) (t k + r k)) →
      (∀ k, t k < x) ∨ (∀ k, x < t k)) (i j : Fin n) :
    (t j + r j) - (t i + r i) ≤
      ∑ k ∈ univ.filter (fun k => t i + r i < t k + r k), 2 * r k := by
  classical
  set s := univ.filter (fun k => t i + r i < t k + r k)
  have hn (k) (_ : k ∈ s) : 0 ≤ 2 * r k := by linarith [hr k]
  apply (ENNReal.ofReal_le_ofReal_iff (sum_nonneg hn)).mp
  rw [ENNReal.ofReal_sum_of_nonneg hn]
  calc ENNReal.ofReal (t j + r j - (t i + r i)) = volume (Set.Ioc (t i + r i) (t j + r j)) :=
        Real.volume_Ioc.symm
    _ ≤ volume (⋃ k ∈ s, Set.Icc (t k - r k) (t k + r k)) := measure_mono fun x hx => by
      by_cases h : ∃ k, x ∈ Set.Icc (t k - r k) (t k + r k)
      · obtain ⟨k, hk⟩ := h
        exact Set.mem_iUnion₂.2 ⟨k, by simpa [s] using hx.1.trans_le hk.2, hk⟩
      · push Not at h
        rcases hcut x h with hl | hr'
        · exact (h j ⟨by linarith [hr j, hl j], hx.2⟩).elim
        · linarith [hr i, hr' i, hx.1]
    _ ≤ ∑ k ∈ s, volume (Set.Icc (t k - r k) (t k + r k)) := measure_biUnion_finset_le s _
    _ = _ := sum_congr rfl fun k _ => by rw [Real.volume_Icc]; congr 1; ring

lemma we {n : ℕ} (t r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hcut : ∀ x : ℝ, (∀ k, x ∉ Set.Icc (t k - r k) (t k + r k)) →
      (∀ k, t k < x) ∨ (∀ k, x < t k)) (j : Fin n) :
    (∑ i, r i) * (t j + r j) ≤ (∑ i, r i * t i) + (∑ i, r i) ^ 2 := by
  classical
  let A (i k : Fin n) := (if k = i then r i * r k else 0) +
    (if t i + r i < t k + r k then r i * (2 * r k) else 0)
  have row (i : Fin n) : r i * (t j + r j - t i) ≤ ∑ k, A i k := by
    have := eg t r hr hcut i j
    calc _ ≤ r i * (r i + ∑ k ∈ univ.filter (fun k => t i + r i < t k + r k), 2 * r k) :=
        mul_le_mul_of_nonneg_left (by linarith) (hr i)
      _ = _ := by simp [A, sum_add_distrib, mul_add, mul_sum, sum_filter, mul_ite]
  have hpair (i k : Fin n) : A i k + A k i ≤ 2 * (r i * r k) := by
    have := mul_nonneg (hr i) (hr k)
    unfold A
    split_ifs <;> subst_vars <;> nlinarith
  have h := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun k (_ : k ∈ univ) => hpair i k
  simp only [sum_add_distrib, sum_comm (f := fun i k => A k i), ← mul_sum, ← sum_mul] at h
  have hh := (sum_le_sum fun i (_ : i ∈ univ) => row i)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, mul_add, sum_add_distrib] at hh
  nlinarith [h, hh]

lemma pb {d : ℕ} {v c p : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hv : ‖v‖ = 1) (hp : p ∈ Metric.closedBall c r) :
    inner ℝ v p ∈ Set.Icc (inner ℝ v c - r) (inner ℝ v c + r) := by
  have h := abs_real_inner_le_norm v (p - c)
  obtain ⟨hl, hu⟩ := abs_le.mp (h.trans
    (by simpa [hv, Metric.mem_closedBall, dist_eq_norm] using hp))
  rw [inner_sub_right] at hl hu
  constructor <;> linarith

end Erdos1121Cover

theorem OMA.solution : type_of% @Erdos1121.erdos_1121.variants.higher_dimension := by
  classical
  intro d n c r hr hsep
  let R := ∑ i, r i
  let z := R⁻¹ • ∑ i, r i • c i
  refine ⟨z, fun p hp => ?_⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
  have hR := (hr j).trans_le (single_le_sum (fun i _ => (hr i).le) (mem_univ j))
  rw [Metric.mem_closedBall, dist_eq_norm]
  change ‖p - z‖ ≤ R
  by_cases heq : p - z = 0
  · simpa only [heq, norm_zero] using hR.le
  let v := (‖p - z‖⁻¹ : ℝ) • (p - z)
  have hv : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) heq
  have hv0 : v ≠ 0 := by
    intro h
    simp [h] at hv
  let t (i : Fin n) := inner ℝ v (c i)
  have hend := Erdos1121Cover.we t r (fun i => (hr i).le) (fun x hx => hsep v x hv0 fun i q hq he =>
    hx i (he ▸ Erdos1121Cover.pb hv hq)) j
  have hbound := (mul_le_mul_of_nonneg_left (Erdos1121Cover.pb hv hj).2 hR.le).trans hend
  have hz : R * inner ℝ v z = ∑ i, r i * t i := by
    simp [z, R, inner_sum, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, t]
  have hdir : inner ℝ v (p - z) = ‖p - z‖ := by
    simp only [v, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  rw [← hdir, inner_sub_right]
  apply (mul_le_mul_iff_right₀ hR).mp
  linarith only [hbound, hz]

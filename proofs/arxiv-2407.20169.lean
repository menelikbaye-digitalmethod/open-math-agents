import OMAStatements.S_arxiv_2407_20169
import Mathlib

/-!
Proof of the Goodman–Goodman theorem (Theorem 2.1 of the survey arXiv:2407.20169).

The covering disk is centred at the weighted centre `z = (∑ τᵢ xᵢ) / τ`. Projecting onto the
direction `u = xᵢ - z`, the projected intervals `[mⱼ - ρⱼ, mⱼ + ρⱼ]` have no gap (a gap would give
a separating line). In one dimension, if `R` is the largest right end `eⱼ = mⱼ + ρⱼ`, then
`R - eᵢ ≤ ∑_{eⱼ > eᵢ} 2ρⱼ` (the later intervals cover `(eᵢ, R]`), so
`∑ᵢ ρᵢ (R - mᵢ) ≤ (∑ ρ)²`, which is `eᵢ ≤ (∑ ρⱼ mⱼ)/(∑ ρ) + ∑ ρ`.
-/

open OMA.S_arxiv_2407_20169 Metric Finset MeasureTheory

namespace OMA.P_arxiv_2407_20169

theorem gap_bound {n : ℕ} (m r : Fin n → ℝ) (hr : ∀ j, 0 < r j)
    (NG : ∀ t : ℝ, (∃ j, m j + r j < t) → (∃ j, t < m j - r j) →
      ∃ j, m j - r j ≤ t ∧ t ≤ m j + r j)
    (R : ℝ) (jR : Fin n) (hjR : m jR + r jR = R) (i : Fin n) :
    R - (m i + r i) ≤ ∑ j ∈ univ.filter (fun j => m i + r i < m j + r j), 2 * r j := by
  set s := univ.filter (fun j => m i + r i < m j + r j)
  have hcov : Set.Ioc (m i + r i) R ⊆ ⋃ j ∈ s, Set.Icc (m j - r j) (m j + r j) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop, s, mem_filter, mem_univ, true_and]
    by_cases h : t < m jR - r jR
    · obtain ⟨j, hj1, hj2⟩ := NG t ⟨i, ht1⟩ ⟨jR, h⟩
      exact ⟨j, lt_of_lt_of_le ht1 hj2, hj1, hj2⟩
    · push Not at h
      exact ⟨jR, by linarith, h, by linarith⟩
  have hmeas := (measure_mono (μ := (volume : Measure ℝ)) hcov).trans (measure_biUnion_finset_le s _)
  rw [Real.volume_Ioc] at hmeas
  simp only [Real.volume_Icc] at hmeas
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by linarith [hr j])] at hmeas
  have := (ENNReal.ofReal_le_ofReal_iff
    (sum_nonneg (fun j _ => by linarith [hr j]))).1 hmeas
  calc R - (m i + r i) ≤ ∑ j ∈ s, (m j + r j - (m j - r j)) := this
    _ = ∑ j ∈ s, 2 * r j := sum_congr rfl (fun j _ => by ring)

theorem one_dim {n : ℕ} (m r : Fin n → ℝ) (hr : ∀ j, 0 < r j)
    (NG : ∀ t : ℝ, (∃ j, m j + r j < t) → (∃ j, t < m j - r j) →
      ∃ j, m j - r j ≤ t ∧ t ≤ m j + r j)
    (k : Fin n) : (∑ j, r j) * (m k + r k) ≤ ∑ j, r j * m j + (∑ j, r j) ^ 2 := by
  set e : Fin n → ℝ := fun j => m j + r j with he
  obtain ⟨jR, -, hjR⟩ := exists_max_image univ e ⟨k, mem_univ _⟩
  set R := e jR
  have hA := fun i => gap_bound m r hr NG R jR rfl i
  -- the double sum
  have hsym : ∑ i, ∑ j, (if e i < e j then r i * r j else 0) =
      ∑ i, ∑ j, (if e j < e i then r i * r j else 0) := by
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    rw [mul_comm]
  have hpt : ∀ i j, (if e i < e j then r i * r j else 0) + (if e j < e i then r i * r j else 0)
      + (if i = j then r i * r j else 0) ≤ r i * r j := by
    intro i j
    have hp : 0 < r i * r j := mul_pos (hr i) (hr j)
    by_cases hij : i = j
    · subst hij; simp
    · by_cases h1 : e i < e j
      · have h2 : ¬ e j < e i := not_lt.2 h1.le
        simp [h1, h2, hij]
      · by_cases h2 : e j < e i
        · simp [h1, h2, hij]
        · simp [h1, h2, hij, hp.le]
  have hsq : (∑ j, r j) ^ 2 = ∑ i, ∑ j, r i * r j := by
    rw [sq, sum_mul_sum]
  have hdiag : ∑ i, ∑ j, (if i = j then r i * r j else 0) = ∑ i, r i * r i := by
    refine sum_congr rfl (fun i _ => ?_)
    rw [sum_ite_eq]
    simp
  have hmain : ∑ i, r i * (R - m i) ≤ (∑ j, r j) ^ 2 := by
    calc ∑ i, r i * (R - m i) = ∑ i, r i * (R - e i) + ∑ i, r i * r i := by
          rw [← sum_add_distrib]
          refine sum_congr rfl (fun i _ => ?_)
          simp only [he]
          ring
      _ ≤ ∑ i, r i * ∑ j ∈ univ.filter (fun j => e i < e j), 2 * r j + ∑ i, r i * r i := by
          gcongr with i
          · exact (hr i).le
          · exact hA i
      _ = 2 * ∑ i, ∑ j, (if e i < e j then r i * r j else 0) + ∑ i, r i * r i := by
          congr 1
          rw [mul_sum]
          refine sum_congr rfl (fun i _ => ?_)
          rw [sum_filter, mul_sum, mul_sum]
          refine sum_congr rfl (fun j _ => ?_)
          split_ifs <;> ring
      _ = ∑ i, ∑ j, ((if e i < e j then r i * r j else 0) +
            (if e j < e i then r i * r j else 0) + (if i = j then r i * r j else 0)) := by
          rw [← hdiag, two_mul]
          nth_rewrite 2 [hsym]
          simp only [sum_add_distrib]
      _ ≤ ∑ i, ∑ j, r i * r j := sum_le_sum (fun i _ => sum_le_sum (fun j _ => hpt i j))
      _ = (∑ j, r j) ^ 2 := hsq.symm
  have hkR : m k + r k ≤ R := hjR k (mem_univ _)
  have hτ : 0 ≤ ∑ j, r j := sum_nonneg (fun j _ => (hr j).le)
  have h1 : (∑ j, r j) * (m k + r k) ≤ (∑ j, r j) * R := mul_le_mul_of_nonneg_left hkR hτ
  have h2 : ∑ i, r i * (R - m i) = (∑ j, r j) * R - ∑ j, r j * m j := by
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    ring
  linarith

theorem final : ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin 2)) (τ : Fin n → ℝ), (∀ i, 0 < τ i) →
    (¬ ∃ (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ), u ≠ 0 ∧
      (∀ i, (∀ p ∈ closedBall (x i) (τ i), inner ℝ u p < c) ∨
            (∀ p ∈ closedBall (x i) (τ i), c < inner ℝ u p)) ∧
      (∃ i, ∀ p ∈ closedBall (x i) (τ i), inner ℝ u p < c) ∧
      (∃ i, ∀ p ∈ closedBall (x i) (τ i), c < inner ℝ u p)) →
    ∃ z : EuclideanSpace ℝ (Fin 2), ∀ i, closedBall (x i) (τ i) ⊆ closedBall z (∑ j, τ j) := by
  intro n x τ hτ hNS
  set T := ∑ j, τ j with hT
  set z : EuclideanSpace ℝ (Fin 2) := T⁻¹ • ∑ j, τ j • x j with hz
  refine ⟨z, fun i => ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le (hτ i) (single_le_sum (fun j _ => (hτ j).le) (mem_univ i))
  suffices key : ‖x i - z‖ + τ i ≤ T by
    intro p hp
    rw [mem_closedBall] at hp ⊢
    calc dist p z ≤ dist p (x i) + dist (x i) z := dist_triangle _ _ _
      _ ≤ τ i + ‖x i - z‖ := by rw [dist_eq_norm (x i)]; linarith
      _ ≤ T := by linarith
  by_cases hxz : x i = z
  · rw [hxz, sub_self, norm_zero, zero_add]
    exact single_le_sum (fun j _ => (hτ j).le) (mem_univ i)
  set u := x i - z with hu
  have hu0 : u ≠ 0 := sub_ne_zero.2 hxz
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set m : Fin n → ℝ := fun j => inner ℝ u (x j) with hm
  set ρ : Fin n → ℝ := fun j => τ j * ‖u‖ with hρ
  have hρpos : ∀ j, 0 < ρ j := fun j => mul_pos (hτ j) hun
  have hproj : ∀ j, ∀ p ∈ closedBall (x j) (τ j),
      m j - ρ j ≤ inner ℝ u p ∧ inner ℝ u p ≤ m j + ρ j := by
    intro j p hp
    rw [mem_closedBall, dist_eq_norm] at hp
    have h1 := abs_real_inner_le_norm u (p - x j)
    rw [inner_sub_right] at h1
    have h2 : ‖u‖ * ‖p - x j‖ ≤ ‖u‖ * τ j := mul_le_mul_of_nonneg_left hp hun.le
    rw [abs_le] at h1
    simp only [hm, hρ]
    constructor <;> nlinarith
  have NG : ∀ t : ℝ, (∃ j, m j + ρ j < t) → (∃ j, t < m j - ρ j) →
      ∃ j, m j - ρ j ≤ t ∧ t ≤ m j + ρ j := by
    intro t ⟨j1, hj1⟩ ⟨j2, hj2⟩
    by_contra hcon
    push Not at hcon
    apply hNS
    refine ⟨u, t, hu0, fun j => ?_, ⟨j1, fun p hp => ?_⟩, ⟨j2, fun p hp => ?_⟩⟩
    · by_cases hj : m j - ρ j ≤ t
      · have := hcon j hj
        left
        intro p hp
        linarith [(hproj j p hp).2]
      · push Not at hj
        right
        intro p hp
        linarith [(hproj j p hp).1]
    · linarith [(hproj j1 p hp).2]
    · linarith [(hproj j2 p hp).1]
  have h1 := one_dim m ρ hρpos NG i
  have hsumρ : ∑ j, ρ j = T * ‖u‖ := by
    simp only [hρ, hT, sum_mul]
  have hsumm : ∑ j, ρ j * m j = ‖u‖ * (T * inner ℝ u z) := by
    have : inner ℝ u (∑ j, τ j • x j) = ∑ j, τ j * m j := by
      rw [inner_sum]
      refine sum_congr rfl (fun j _ => ?_)
      rw [inner_smul_right]
    have hzT : T • z = ∑ j, τ j • x j := by
      rw [hz, smul_smul, mul_inv_cancel₀ hTpos.ne', one_smul]
    have : T * inner ℝ u z = ∑ j, τ j * m j := by
      rw [← inner_smul_right, hzT]
      exact this
    rw [this, mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    simp only [hρ]
    ring
  rw [hsumρ, hsumm] at h1
  have huu : inner ℝ u u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  have hmi : m i - inner ℝ u z = ‖u‖ ^ 2 := by
    simp only [hm]
    rw [← inner_sub_right, ← hu, huu]
  have h3 : T * ‖u‖ * (‖u‖ ^ 2 + ρ i) ≤ (T * ‖u‖) ^ 2 := by
    have : T * ‖u‖ * (m i + ρ i) = T * ‖u‖ * (‖u‖ ^ 2 + ρ i) + ‖u‖ * (T * inner ℝ u z) := by
      rw [← hmi]; ring
    linarith
  have h4 : ‖u‖ ^ 2 + τ i * ‖u‖ ≤ T * ‖u‖ := by
    have hpos : 0 < T * ‖u‖ := mul_pos hTpos hun
    have : T * ‖u‖ * (‖u‖ ^ 2 + τ i * ‖u‖) ≤ T * ‖u‖ * (T * ‖u‖) := by
      simp only [hρ] at h3; nlinarith
    exact le_of_mul_le_mul_left this hpos
  have h5 : ‖u‖ * (‖u‖ + τ i) ≤ ‖u‖ * T := by nlinarith
  exact le_of_mul_le_mul_left h5 hun

end OMA.P_arxiv_2407_20169

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_20169.main :=
  OMA.P_arxiv_2407_20169.final

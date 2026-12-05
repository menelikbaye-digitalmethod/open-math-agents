import OMAStatements.S_mo_128072

namespace PolynomialSublevel

open MvPolynomial Metric Bornology Set

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def value {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Space n) : ℝ :=
  eval (fun i => x i) p

lemma value_continuous {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Continuous (value p) :=
  p.continuous_eval.comp (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i)

lemma scale_value {n k : ℕ} {p : MvPolynomial (Fin n) ℝ} (h : p.IsHomogeneous k)
    (r : ℝ) (u : Space n) : value p (r • u) = r ^ k * value p u := by
  simp only [value, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← h.degree_eq_sum_deg_support ha]
  ring

theorem solve : type_of% @OMA.S_mo_128072.main := by
  classical
  intro n p hp
  let d := p.totalDegree
  let q (i : ℕ) := homogeneousComponent i p
  let S := sphere (0 : Space n) 1
  have hS : IsCompact S := isCompact_sphere _ _
  obtain ⟨δ, hδ, htop⟩ :=
    hS.exists_forall_le' (value_continuous (q d)).continuousOn
      (a := (0 : ℝ)) (fun u hu => hp u (by simpa [S, mem_sphere, dist_zero_right] using hu))
  let tail (u : Space n) := ∑ i ∈ Finset.range d, |value (q i) u|
  have htailc : Continuous tail := continuous_finsetSum _ fun i _ => (value_continuous (q i)).abs
  obtain ⟨M, hM⟩ := (hS.image htailc).bddAbove
  refine (isBounded_iff_subset_closedBall (0 : Space n)).2 ⟨max 1 (M / δ), ?_⟩
  intro x hx
  change value p x ≤ 0 at hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! hr
  let r := ‖x‖
  have hr₁ : 1 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hr₀ : 0 < r := zero_lt_one.trans hr₁
  have hrM : M < r * δ := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hr)
  let u := r⁻¹ • x
  have hu : u ∈ S := by
    rw [show S = sphere (0 : Space n) 1 from rfl, mem_sphere, dist_zero_right]
    change ‖r⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀)]
    exact inv_mul_cancel₀ hr₀.ne'
  have hxu : r • u = x := by
    change r • (r⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul]
  have hscale (i : ℕ) : value (q i) x = r ^ i * value (q i) u :=
    hxu ▸ scale_value (homogeneousComponent_isHomogeneous i p) r u
  have heval : r * value p x =
      r ^ (d + 1) * value (q d) u + ∑ i ∈ Finset.range d, r ^ (i + 1) * value (q i) u := by
    calc
      r * value p x = r * (∑ i ∈ Finset.range (d + 1), value (q i) x) := by
        congr 1
        simpa only [value, map_sum] using
          congrArg (eval fun i => x i) (sum_homogeneousComponent p).symm
      _ = r ^ (d + 1) * value (q d) u + ∑ i ∈ Finset.range d, r ^ (i + 1) * value (q i) u := by
        simp only [Finset.sum_range_succ, hscale, mul_add, Finset.mul_sum, pow_succ']
        simp only [← mul_assoc]
        rw [add_comm]
  have hlower : -(r ^ d * tail u) ≤ ∑ i ∈ Finset.range d, r ^ (i + 1) * value (q i) u := by
    rw [show tail u = ∑ i ∈ Finset.range d, |value (q i) u| from rfl,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hd : i + 1 ≤ d := Finset.mem_range.mp hi
    calc
      -(r ^ d * |value (q i) u|) ≤ -(r ^ (i + 1) * |value (q i) u|) :=
        neg_le_neg (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr₁.le hd) (abs_nonneg _))
      _ = r ^ (i + 1) * (-|value (q i) u|) := neg_mul_eq_mul_neg _ _
      _ ≤ r ^ (i + 1) * value (q i) u :=
        mul_le_mul_of_nonneg_left (neg_abs_le _) (pow_nonneg hr₀.le _)
  have hbound : r ^ d * (r * δ - M) ≤ r * value p x := by
    rw [heval]
    calc
      r ^ d * (r * δ - M) = r ^ (d + 1) * δ - r ^ d * M := by rw [pow_succ]; ring
      _ ≤ r ^ (d + 1) * value (q d) u + ∑ i ∈ Finset.range d, r ^ (i + 1) * value (q i) u := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (htop u hu) (pow_nonneg hr₀.le _)
        · exact (neg_le_neg (mul_le_mul_of_nonneg_left
              (hM (mem_image_of_mem tail hu)) (pow_nonneg hr₀.le _))).trans hlower
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hr₀.le hx))
    ((mul_pos (pow_pos hr₀ _) (sub_pos.mpr hrM)).trans_le hbound)

end PolynomialSublevel

theorem OMA.solution : type_of% @OMA.S_mo_128072.main := by
  exact PolynomialSublevel.solve

import OMAStatements.S_mo_426416

/-!
# A column deletion preserving a nonnegative least-squares solution

Source: Ke. Fel, MathOverflow question 426416 (2022).
https://mathoverflow.net/q/426416
-/

namespace MO426416

/- A closest fitted vector exists on the image of each coordinate hyperplane. -/
set_option maxHeartbeats 800000 in
theorem facet_exists {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    ∃ y : Fin n → ℝ, y i = 0 ∧ ∀ z : Fin n → ℝ, z i = 0 →
      (∑ r, ((A.mulVec y) r - (A.mulVec x) r)^2) ≤
        (∑ r, ((A.mulVec z) r - (A.mulVec x) r)^2) := by
  classical
  let T : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp A.mulVecLin
  let H : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (LinearMap.proj i)
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := H.map T
  obtain ⟨w, hw, hmin⟩ := K.exists_norm_eq_iInf_of_complete_subspace
    K.complete_of_finiteDimensional (T x)
  obtain ⟨y, hy, rfl⟩ := hw
  refine ⟨y, hy, ?_⟩
  intro z hz
  have hzK : T z ∈ K := ⟨z, hz, rfl⟩
  have hle : ‖T x - T y‖ ≤ ‖T x - T z‖ := by
    rw [hmin]
    exact ciInf_le (f := fun w : K => ‖T x - (w : EuclideanSpace ℝ (Fin m))‖)
      ⟨0, Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩ ⟨T z, hzK⟩
  rw [norm_sub_rev (T x) (T y), norm_sub_rev (T x) (T z)] at hle
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq
  exact hsq

/-- The segment reaches the boundary before leaving the nonnegative orthant. -/
theorem hit_boundary {n : ℕ} (x y : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hy : ∃ i, y i = 0) :
    ∃ (t : ℝ) (j : Fin n), 0 ≤ t ∧ t ≤ 1 ∧
      (∀ k, 0 ≤ (1 - t) * x k + t * y k) ∧ (1 - t) * x j + t * y j = 0 := by
  obtain ⟨i, hi⟩ := hy
  let crossing (k : Fin n) : ℝ := if y k < 0 then x k / (x k - y k) else 1
  have crossing_bounds (k : Fin n) : 0 ≤ crossing k ∧ crossing k ≤ 1 := by
    by_cases hn : y k < 0
    · have hd : 0 < x k - y k := by linarith [hx k]
      simp only [crossing, if_pos hn]
      exact ⟨div_nonneg (hx k) hd.le, (div_le_one hd).2 (by linarith)⟩
    · simp [crossing, hn]
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ crossing
    (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
  have hnonneg (k : Fin n) : 0 ≤ (1 - crossing j) * x k + crossing j * y k := by
    by_cases hn : y k < 0
    · have hd : 0 < x k - y k := by linarith [hx k]
      have hle := hmin k (Finset.mem_univ k)
      rw [show crossing k = x k / (x k - y k) by simp [crossing, hn]] at hle
      have hmul := (le_div_iff₀ hd).mp hle
      linarith only [hmul]
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr (crossing_bounds j).2) (hx k))
        (mul_nonneg (crossing_bounds j).1 (le_of_not_gt hn))
  use crossing j
  by_cases hn : y j < 0
  · refine ⟨j, (crossing_bounds j).1, (crossing_bounds j).2, hnonneg, ?_⟩
    have hd : 0 < x j - y j := by linarith [hx j]
    have hmul : crossing j * (x j - y j) = x j := by
      simp [crossing, hn, ne_of_gt hd]
    linarith only [hmul]
  · refine ⟨i, (crossing_bounds j).1, (crossing_bounds j).2, hnonneg, ?_⟩
    simp [crossing, hn, hi]

/- At a minimum, every retained coordinate has zero first variation. -/
theorem normal_on_facet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x y : Fin n → ℝ) (j : Fin n) (hy : y j = 0)
    (hmin : ∀ z : Fin n → ℝ, z j = 0 →
      (∑ r, ((A.mulVec y) r - (A.mulVec x) r)^2) ≤
      (∑ r, ((A.mulVec z) r - (A.mulVec x) r)^2)) :
    ∀ k, k ≠ j → (A.transpose.mulVec (A.mulVec y)) k = (A.transpose.mulVec (A.mulVec x)) k := by
  intro k hk
  let d : Fin m → ℝ := fun r => (A.mulVec y) r - (A.mulVec x) r
  let b : ℝ := ∑ r, A r k * d r
  let a : ℝ := ∑ r, (A r k)^2
  have all_t (t : ℝ) : 0 ≤ a * (t * t) + (2 * b) * t + 0 := by
    have feas : ((y + Pi.single k t : Fin n → ℝ) j) = 0 := by simp [hy, Ne.symm hk]
    have minimal := hmin (y + Pi.single k t) feas
    have col (r : Fin m) : (A.mulVec (y + Pi.single k t)) r = (A.mulVec y) r + A r k * t := by
      rw [Matrix.mulVec_add, Matrix.mulVec_single]
      rfl
    have expand : (∑ r, ((A.mulVec (y + Pi.single k t)) r - (A.mulVec x) r)^2) =
        (∑ r, (d r)^2) + a * (t * t) + (2 * b) * t := by
      dsimp [a, b]
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [col]
      dsimp [d]
      ring
    rw [expand] at minimal
    change (∑ r, (d r)^2) ≤ _ at minimal
    linarith
  have hdisc := discrim_le_zero all_t
  have hb : b = 0 := by
    simp only [discrim, mul_zero, sub_zero] at hdisc
    nlinarith [sq_nonneg b]
  change (∑ r, A r k * (A.mulVec y) r) = ∑ r, A r k * (A.mulVec x) r
  dsimp [b, d] at hb
  simpa only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hb

/-- Every point of the segment has squared error at most that of its far endpoint. -/
theorem interpolation_energy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x y : Fin n → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ r, ((A.mulVec ((1 - t) • x + t • y)) r - (A.mulVec x) r)^2) ≤
    (∑ r, ((A.mulVec y) r - (A.mulVec x) r)^2) := by
  apply Finset.sum_le_sum
  intro r _
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  change ((1 - t) * (A.mulVec x) r + t * (A.mulVec y) r - (A.mulVec x) r)^2 ≤ _
  have hscale : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht0 ht1 2
  calc
    _ = t^2 * ((A.mulVec y) r - (A.mulVec x) r)^2 := by ring
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hscale

end MO426416

open MO426416

theorem OMA.solution : type_of% @OMA.S_mo_426416.main := by
  intro m n A b x hx hnormal
  classical
  choose y hy using (fun i : Fin (n + 1) => facet_exists A x i)
  let energy (z : Fin (n + 1) → ℝ) : ℝ := ∑ r, ((A.mulVec z) r - (A.mulVec x) r)^2
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i => energy (y i))
    (⟨0, Finset.mem_univ 0⟩ : (Finset.univ : Finset (Fin (n + 1))).Nonempty)
  obtain ⟨t, j, ht0, ht1, hw, hwj⟩ := hit_boundary x (y i) hx ⟨i, (hy i).1⟩
  let w : Fin (n + 1) → ℝ := (1 - t) • x + t • y i
  have hmove : energy w ≤ energy (y i) := interpolation_energy A x (y i) ht0 ht1
  have hmin (z : Fin (n + 1) → ℝ) (hz : z j = 0) : energy w ≤ energy z :=
    hmove.trans ((hi j (Finset.mem_univ j)).trans ((hy j).2 z hz))
  refine ⟨j, w, hwj, hw, ?_⟩
  intro k hk
  exact (normal_on_facet A x w j hwj hmin k hk).trans (congrFun hnormal k)

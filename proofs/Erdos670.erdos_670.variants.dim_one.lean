import FormalConjectures.ErdosProblems.«670»

/-!
Erdős Problem 670, dimension one; a shortening of the earlier proof by @Genbox.

Reused from the earlier proof by @Genbox: order the points as `y 0, y 1, …` with `orderEmbOfFin` on
their coordinates; compare only index pairs at distance at most `K`, for a fixed `K` of size about `1 / ε`;
these distances are pairwise `1`-separated, so for `c` of them their sum is at least `c (c - 1) / 2`;
bound the sum for each index gap `k` by `k` times the diameter (window sum); sum the `k` by Gauss,
and compare for large `n`; reduce the distance in dimension one to a coordinate difference.

New here: the points are ordered directly by an order lifted from the coordinate (no image in `ℝ`);
with `n = K + m + 1` all gaps `1, …, K` use the same starting points `0, …, m`, so the pairs form a plain
product with `K (m + 1)` elements; the separated-sum bound comes from injectivity of the integer floor and
Mathlib's `Finset.sum_range_le_sum`; the window bound is a short induction on the gap with a telescoping
sum; `K` and the threshold come from `1 ≤ K ε` and `2 K² + 1 ≤ n ε`, with no case split on `ε`.
-/

open Finset in
set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @Erdos670.erdos_670.variants.dim_one := by
  intro ε h
  obtain ⟨K, u⟩ := Archimedean.arch 1 h
  filter_upwards [Filter.eventually_gt_atTop K, (tendsto_natCast_atTop_atTop.atTop_mul_const h).eventually_ge_atTop (2 * K ^ 2 + 1)] with n v w A a H
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt v
  let := LinearOrder.lift' (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) fun _ _ h ↦ PiLp.ext (Fin.forall_fin_one.2 h)
  let f := A.orderEmbOfFin a
  let y (i : ℕ) := f (.ofNat _ i)
  have e i : y i ∈ A := A.orderEmbOfFin_mem a _
  have J : Set.InjOn y (Set.Iic (K + m)) := StrictMonoOn.injOn fun i _ j q s ↦ f.strictMono (Fin.natCast_strictMono q s)
  have d i j (s : i + j ≤ K + m) : dist (y (i + j)) (y i) = y (i + j) 0 - y i 0 := by
    have : y i 0 ≤ y (i + j) 0 := f.monotone (Fin.natCast_mono s (by omega))
    simp [EuclideanSpace.dist_eq, Real.dist_eq, this]
  clear_value y
  have b k : k ≤ K → ∑ i ∈ range (m + 1), (y (i + k) 0 - y i 0) ≤ k * Metric.diam (SetLike.coe A) := by
    induction k with
    | zero => simp
    | succ k s =>
      intro t
      have := sum_range_sub (fun i ↦ y (k + i) 0) (m + 1)
      have := d k (m + 1) (by omega)
      have := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (e (k + (m + 1))) (e k)
      simp [sum_sub_distrib, add_comm, add_left_comm] at *
      linarith [s (by omega)]
  let g (p : ℕ × ℕ) := dist (y (p.1 + (p.2 + 1))) (y p.1)
  let P := range (m + 1) ×ˢ range K
  have I : Set.InjOn (⌊g ·⌋) P := by
    rintro ⟨i, k⟩ p ⟨j, l⟩ q t
    simp [P] at p q
    by_contra
    refine (Int.abs_sub_lt_one_of_floor_eq_floor t).not_ge (H _ (e _) _ (e _) _ (e _) _ (e _) ?_ ?_ ?_) <;> grind [Set.InjOn]
  have G (s : ℕ) : ∑ i ∈ range s, (i : ℝ) = s * (s - 1) / 2 := by
    induction s <;> simp_all [sum_range_succ]
    ring
  have S := sum_range_le_sum (c := 0) (forall_mem_image.2 fun i (_ : i ∈ P) ↦ Int.floor_nonneg.2 (dist_nonneg : 0 ≤ g i))
  rw [card_image_of_injOn I, sum_image I] at S
  have S := (Int.cast_le (R := ℝ).2 S).trans ((Int.cast_sum ..).trans_le ((sum_le_sum fun i _ ↦ Int.floor_le (g i)).trans_eq (sum_product_right ..))) |>.trans (sum_le_sum fun k s ↦ (sum_le_sum fun i t ↦ (d i (k + 1) (by grind)).le).trans (b (k + 1) (by grind)))
  simp [P, G, ← sum_mul, sum_add_distrib] at S u w ⊢
  have : 0 < (K : ℝ) := by
    by_contra
    nlinarith
  refine le_of_mul_le_mul_left (a := K * (K + 1 : ℝ)) ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ K * (K + m + 1 : ℝ)), mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ K * (K + m + 1 : ℝ) ^ 2), pow_pos this 4, pow_pos this 2]

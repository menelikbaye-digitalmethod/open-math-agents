import OMAStatements.S_mo_200221

namespace OMA.MO200221

open Filter Metric Set Topology

lemma part1 {R : Type} [NormedRing R] [NormOneClass R] :
    closure {x : R | ‖x‖ < 1} = {x : R | ‖x‖ ≤ 1} ↔ (1 : R) ∈ closure {x : R | ‖x‖ < 1} := by
  let U : Set R := {x | ‖x‖ < 1}
  constructor
  · intro h
    rw [h]
    simp
  · intro h1
    have hsub : closure U ⊆ {x : R | ‖x‖ ≤ 1} :=
      closure_minimal (fun _ (hx : ‖_‖ < 1) => hx.le)
        (isClosed_le continuous_norm continuous_const)
    refine Subset.antisymm hsub ?_
    intro b hb
    rcases eq_or_ne b 0 with rfl | hb0
    · exact subset_closure (by simp)
    · rw [Metric.mem_closure_iff] at h1 ⊢
      intro ε hε
      obtain ⟨u, huU, hdu⟩ := h1 ε hε
      refine ⟨b * u, ?_, ?_⟩
      · change ‖b * u‖ < 1
        have hbu : ‖b * u‖ ≤ ‖b‖ * ‖u‖ := norm_mul_le b u
        have hle : ‖b‖ * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg u)
        linarith [show ‖u‖ < 1 from huU]
      · rw [dist_eq_norm, show b - b * u = b * (1 - u) by rw [mul_sub, mul_one]]
        calc ‖b * (1 - u)‖ ≤ ‖b‖ * ‖1 - u‖ := norm_mul_le _ _
          _ ≤ 1 * ‖1 - u‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
          _ = dist 1 u := by rw [one_mul, dist_eq_norm]
          _ < ε := hdu

lemma part2 {R : Type} [NormedRing R] [NormOneClass R] [IsUltrametricDist R] :
    IsClopen {x : R | ‖x‖ < 1} ∧ closure {x : R | ‖x‖ < 1} ≠ {x : R | ‖x‖ ≤ 1} := by
  let U : Set R := {x | ‖x‖ < 1}
  have hU_eq : U = Metric.ball (0 : R) 1 := by
    ext x
    simp [U, Metric.mem_ball, dist_zero_right]
  have hU_open : IsOpen U := hU_eq ▸ Metric.isOpen_ball
  have hU_closed : IsClosed U := by
    rw [← closure_eq_iff_isClosed]
    refine Subset.antisymm (fun x hx => ?_) subset_closure
    obtain ⟨u, huU, hxu⟩ := Metric.mem_closure_iff.mp hx 1 zero_lt_one
    change ‖x‖ < 1
    rw [← dist_zero_right x]
    exact (IsUltrametricDist.dist_triangle_max x u 0).trans_lt
      (max_lt hxu (by simpa [U, dist_zero_right] using huU))
  refine ⟨⟨hU_closed, hU_open⟩, ?_⟩
  intro hEq
  rw [hU_closed.closure_eq] at hEq
  have h1 : (1 : R) ∈ {x : R | ‖x‖ ≤ 1} := by simp
  rw [← hEq] at h1
  simp [U] at h1

lemma isUltrametric_of_nat_norm_le_one {R : Type} [NormedCommRing R] [NormMulClass R]
    [NormOneClass R] (hbdd : ∀ n : ℕ, ‖(n : R)‖ ≤ 1) (a b : R) :
    ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  have hpow : ∀ m : ℕ, ‖(a + b) ^ m‖ ≤ ((m + 1 : ℕ) : ℝ) * (max ‖a‖ ‖b‖) ^ m := by
    intro m
    rw [add_pow]
    calc ‖∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m - i) * (m.choose i : R)‖
        ≤ ∑ i ∈ Finset.range (m + 1), ‖a ^ i * b ^ (m - i) * (m.choose i : R)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (m + 1), (max ‖a‖ ‖b‖) ^ m := by
          refine Finset.sum_le_sum fun i hi => ?_
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
          have h1 : ‖a‖ ^ i * ‖b‖ ^ (m - i) * ‖(m.choose i : R)‖ ≤
              ‖a‖ ^ i * ‖b‖ ^ (m - i) * 1 :=
            mul_le_mul_of_nonneg_left (hbdd _) (by positivity)
          refine h1.trans ?_
          rw [mul_one, show (max ‖a‖ ‖b‖) ^ m = (max ‖a‖ ‖b‖) ^ i * (max ‖a‖ ‖b‖) ^ (m - i) by
            rw [← pow_add, Nat.add_sub_of_le him]]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _) (by positivity) (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) * (max ‖a‖ ‖b‖) ^ m := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrpow : ∀ m : ℕ, 1 ≤ m →
      ‖a + b‖ ≤ ((m + 1 : ℕ) : ℝ) ^ ((m : ℝ)⁻¹) * max ‖a‖ ‖b‖ := by
    intro m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hle := hpow m
    rw [norm_pow] at hle
    have h1 := Real.rpow_le_rpow (by positivity) hle (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
    rw [← Real.rpow_natCast ‖a + b‖ m, ← Real.rpow_mul (norm_nonneg _),
      mul_inv_cancel₀ hmpos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (max ‖a‖ ‖b‖) m,
      ← Real.rpow_mul (le_trans (norm_nonneg _) (le_max_left _ _)),
      mul_inv_cancel₀ hmpos.ne', Real.rpow_one] at h1
    exact h1
  have htend : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ ((m : ℝ)⁻¹) * max ‖a‖ ‖b‖)
      atTop (𝓝 (1 * max ‖a‖ ‖b‖)) := by
    refine Filter.Tendsto.mul_const _ ?_
    have ht1 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ => (k : ℝ) ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
        have h := tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
        simpa only [Function.comp_def, one_div] using h
      exact h0.comp (tendsto_add_atTop_nat 1)
    have hle_up : ∀ m : ℕ, 1 ≤ m →
        ((m + 1 : ℕ) : ℝ) ^ ((m : ℝ)⁻¹) ≤
          (((m + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) ^ (2 : ℝ) := by
      intro m hm
      rw [← Real.rpow_mul (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m + 1)) ?_
      rw [← one_div, ← one_div, div_mul_eq_mul_div, one_mul,
        div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < m))
          (by exact_mod_cast (by omega : 0 < m + 1))]
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      push_cast
      linarith
    have hle_lo : ∀ m : ℕ, 1 ≤ m → (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ ((m : ℝ)⁻¹) := by
      intro m _
      exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m + 1)) (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ht1.rpow_const (p := (2 : ℝ)) (Or.inl (by norm_num)))
      (eventually_atTop.mpr ⟨1, hle_lo⟩) (eventually_atTop.mpr ⟨1, hle_up⟩)
  rw [one_mul] at htend
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hrpow⟩)

lemma exists_pow_near_one_of_compact {F : Type} [NormedDivisionRing F] [ProperSpace F]
    {z : F} (hz : ‖z‖ = 1) :
    ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 1 ≤ m ∧ ‖z ^ m - 1‖ < δ := by
  intro δ hδ
  have hcomp : IsCompact (Metric.closedBall (0 : F) 1) := isCompact_closedBall 0 1
  have hmem : ∀ n : ℕ, z ^ n ∈ Metric.closedBall (0 : F) 1 := by
    intro n
    simp [Metric.mem_closedBall, dist_zero_right, norm_pow, hz]
  obtain ⟨w, _, φ, hφ, hlim⟩ := hcomp.isSeqCompact hmem
  have hcauchy := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy δ hδ
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  refine ⟨φ (N + 1) - φ N, Nat.sub_pos_of_lt hlt, ?_⟩
  have hdist := hN (N + 1) (Nat.le_succ N) N le_rfl
  rw [dist_eq_norm] at hdist
  have hpow_eq : z ^ (φ (N + 1) - φ N) - 1 = (z ^ φ (N + 1) - z ^ φ N) * (z ^ φ N)⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hz]; norm_num)))]
    congr 1
    rw [← pow_sub_mul_pow z hlt.le, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hz]; norm_num))), mul_one]
  rw [hpow_eq, norm_mul, norm_inv, norm_pow, hz, one_pow, inv_one, mul_one]
  exact hdist

lemma norm_algEquiv_eq_one {K F : Type} [NormedField K] [NormedAlgebra ℝ K]
    [NormedDivisionRing F] [NormedAlgebra ℝ F] [ProperSpace F]
    (e : K ≃ₐ[ℝ] F) (hcont : Continuous e.symm) {y : K} (hy : ‖y‖ = 1) :
    ‖e y‖ = 1 := by
  have hne : e y ≠ 0 := by
    intro h0
    have hy0 : y = 0 := e.injective (by simp [h0])
    simp [hy0] at hy
  by_contra hneq
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · have htend : Tendsto (fun n : ℕ => (e y) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt
    have htend2 : Tendsto (fun n : ℕ => y ^ n) atTop (𝓝 0) := by
      have hcomp := (hcont.tendsto 0).comp htend
      simp_rw [Function.comp_def, map_zero, ← map_pow, AlgEquiv.symm_apply_apply] at hcomp
      exact hcomp
    have hnorm : Tendsto (fun n : ℕ => ‖y ^ n‖) atTop (𝓝 0) := by
      simpa using htend2.norm
    have hconst : (fun n : ℕ => ‖y ^ n‖) = fun _ => (1 : ℝ) := by
      ext n
      simp [norm_pow, hy]
    rw [hconst] at hnorm
    exact zero_ne_one (tendsto_nhds_unique hnorm (tendsto_const_nhds (x := (1 : ℝ))))
  · have hinv_lt : ‖(e y)⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hgt
    have htend : Tendsto (fun n : ℕ => (e y)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hinv_lt
    have htend2 : Tendsto (fun n : ℕ => y⁻¹ ^ n) atTop (𝓝 0) := by
      have hcomp := (hcont.tendsto 0).comp htend
      simp_rw [Function.comp_def, map_zero, map_pow, map_inv₀, AlgEquiv.symm_apply_apply] at hcomp
      exact hcomp
    have hnorm : Tendsto (fun n : ℕ => ‖y⁻¹ ^ n‖) atTop (𝓝 0) := by
      simpa using htend2.norm
    have hconst : (fun n : ℕ => ‖y⁻¹ ^ n‖) = fun _ => (1 : ℝ) := by
      ext n
      simp [norm_pow, norm_inv, hy]
    rw [hconst] at hnorm
    exact zero_ne_one (tendsto_nhds_unique hnorm (tendsto_const_nhds (x := (1 : ℝ))))

lemma artin_triangle {K : Type} [Field K] (v : AbsoluteValue K ℝ) {c : ℝ} (hc : 0 < c)
    (hnat : ∀ n : ℕ, (v (n : K)) ^ c = (n : ℝ)) :
    ∀ a b : K, (v (a + b)) ^ c ≤ (v a) ^ c + (v b) ^ c := by
  intro a b
  have h2 : ∀ x y : K, (v (x + y)) ^ c ≤ (2 : ℝ) ^ c * max ((v x) ^ c) ((v y) ^ c) := by
    intro x y
    have hle : v (x + y) ≤ 2 * max (v x) (v y) :=
      (v.add_le x y).trans (by linarith [le_max_left (v x) (v y), le_max_right (v x) (v y)])
    have h1 := Real.rpow_le_rpow (v.nonneg _) hle hc.le
    rw [Real.mul_rpow (by positivity) (le_trans (v.nonneg _) (le_max_left _ _))] at h1
    refine h1.trans_eq ?_
    congr 1
    rcases le_total (v x) (v y) with hxy | hyx
    · rw [max_eq_right hxy, max_eq_right (Real.rpow_le_rpow (v.nonneg _) hxy hc.le)]
    · rw [max_eq_left hyx, max_eq_left (Real.rpow_le_rpow (v.nonneg _) hyx hc.le)]
  have hpow2 : ∀ k : ℕ, ∀ f : ℕ → K,
      (v (∑ i ∈ Finset.range (2 ^ k), f i)) ^ c ≤
        ((2 : ℝ) ^ c) ^ k * ∑ i ∈ Finset.range (2 ^ k), (v (f i)) ^ c := by
    intro k
    induction k with
    | zero =>
      intro f
      simp
    | succ k ih =>
      intro f
      rw [pow_succ', two_mul, Finset.sum_range_add]
      refine (h2 _ _).trans ?_
      have hleft := ih f
      have hright := ih (fun i => f (2 ^ k + i))
      have hmax : max ((v (∑ i ∈ Finset.range (2 ^ k), f i)) ^ c)
          ((v (∑ i ∈ Finset.range (2 ^ k), f (2 ^ k + i))) ^ c) ≤
          ((2 : ℝ) ^ c) ^ k * (∑ i ∈ Finset.range (2 ^ k), (v (f i)) ^ c +
            ∑ i ∈ Finset.range (2 ^ k), (v (f (2 ^ k + i))) ^ c) := by
        refine max_le ?_ ?_
        · exact hleft.trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (v.nonneg _) c))
            (by positivity))
        · exact hright.trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (v.nonneg _) c))
            (by positivity))
      refine (mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq ?_
      have hsum_eq : ∑ i ∈ Finset.range (2 ^ k), (v (f i)) ^ c +
          ∑ i ∈ Finset.range (2 ^ k), (v (f (2 ^ k + i))) ^ c =
          ∑ i ∈ Finset.range (2 ^ (k + 1)), (v (f i)) ^ c := by
        rw [pow_succ', two_mul, Finset.sum_range_add]
      rw [hsum_eq, pow_succ' ((2 : ℝ) ^ c) k]
      ring
  have hsum_bound : ∀ n : ℕ, 1 ≤ n → ∀ f : ℕ → K,
      (v (∑ i ∈ Finset.range n, f i)) ^ c ≤
        (2 * (n : ℝ)) ^ c * ∑ i ∈ Finset.range n, (v (f i)) ^ c := by
    intro n hn f
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, n ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * n := by
      refine ⟨Nat.log 2 n + 1, (Nat.lt_pow_succ_log_self (by norm_num) n).le, ?_⟩
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    let g : ℕ → K := fun i => if i < n then f i else 0
    have hsum_eq1 : ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range (2 ^ k), g i := by
      have hsub : Finset.range n = (Finset.range (2 ^ k)).filter (fun i => i < n) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_filter]
        omega
      rw [hsub, Finset.sum_filter]
    have hsum_eq2 : ∑ i ∈ Finset.range (2 ^ k), (v (g i)) ^ c =
        ∑ i ∈ Finset.range n, (v (f i)) ^ c := by
      have hsub : Finset.range n = (Finset.range (2 ^ k)).filter (fun i => i < n) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_filter]
        omega
      rw [hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i < n
      · simp [g, hi]
      · simp [g, hi, Real.zero_rpow hc.ne']
    rw [hsum_eq1]
    refine (hpow2 k g).trans ?_
    rw [hsum_eq2]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (v.nonneg _) c)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ c) k, ← Real.rpow_mul (by positivity), mul_comm c k,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk2) hc.le
  have hpow_m : ∀ m : ℕ, 1 ≤ m →
      ((v (a + b)) ^ c) ^ m ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ c * ((v a) ^ c + (v b) ^ c) ^ m := by
    intro m _
    rw [← Real.rpow_natCast ((v (a + b)) ^ c) m, ← Real.rpow_mul (v.nonneg _), mul_comm c m,
      Real.rpow_mul (v.nonneg _), Real.rpow_natCast, ← map_pow, add_pow]
    refine (hsum_bound (m + 1) (by omega) fun i => a ^ i * b ^ (m - i) * (m.choose i : K)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [add_pow]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_mul, map_mul, map_pow, map_pow, Real.mul_rpow (by positivity) (v.nonneg _),
      Real.mul_rpow (by positivity) (by positivity), hnat (m.choose i),
      ← Real.rpow_natCast (v a) i, ← Real.rpow_mul (v.nonneg _), mul_comm (i : ℝ) c,
      Real.rpow_mul (v.nonneg _), Real.rpow_natCast,
      ← Real.rpow_natCast (v b) (m - i), ← Real.rpow_mul (v.nonneg _), mul_comm ((m - i : ℕ) : ℝ) c,
      Real.rpow_mul (v.nonneg _), Real.rpow_natCast]
  have hroot : ∀ m : ℕ, 1 ≤ m →
      (v (a + b)) ^ c ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ (c * (m : ℝ)⁻¹) * ((v a) ^ c + (v b) ^ c) := by
    intro m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 := Real.rpow_le_rpow (by positivity) (hpow_m m hm) (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
    rw [← Real.rpow_natCast ((v (a + b)) ^ c) m, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ hmpos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((v a) ^ c + (v b) ^ c) m, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ hmpos.ne', Real.rpow_one] at h1
    exact h1
  have htend : Tendsto (fun m : ℕ =>
      (2 * ((m + 1 : ℕ) : ℝ)) ^ (c * (m : ℝ)⁻¹) * ((v a) ^ c + (v b) ^ c))
      atTop (𝓝 (1 * ((v a) ^ c + (v b) ^ c))) := by
    refine Filter.Tendsto.mul_const _ ?_
    have hpow_eq : (fun m : ℕ => (2 * ((m + 1 : ℕ) : ℝ)) ^ (c * (m : ℝ)⁻¹)) =
        fun m : ℕ => (2 ^ ((m : ℝ)⁻¹) * ((m + 1 : ℕ) : ℝ) ^ ((m : ℝ)⁻¹)) ^ c := by
      ext m
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm ((m : ℝ)⁻¹) c]
    rw [hpow_eq]
    have ht2 : Tendsto (fun m : ℕ => (2 : ℝ) ^ ((m : ℝ)⁻¹)) atTop (𝓝 1) :=
      ((continuous_iff_continuousAt.mpr fun _ => Real.continuousAt_const_rpow (by norm_num)).tendsto'
        0 1 (Real.rpow_zero 2)).comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have ht1 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ ((m : ℝ)⁻¹)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ => (k : ℝ) ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
        have h := tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
        simpa only [Function.comp_def, one_div] using h
      have h1 := h0.comp (tendsto_add_atTop_nat 1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using h1.rpow_const (p := (2 : ℝ)) (Or.inl (by norm_num)))
        (eventually_atTop.mpr ⟨1, fun (k : ℕ) _ =>
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k + 1)) (by positivity)⟩)
        (eventually_atTop.mpr ⟨1, fun (k : ℕ) hk => by
          push_cast
          rw [← Real.rpow_natCast (((k : ℝ) + 1) ^ (((k : ℝ) + 1)⁻¹)) 2,
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
          refine Real.rpow_le_rpow_of_exponent_le
            (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k] : (1 : ℝ) ≤ (k : ℝ) + 1) ?_
          rw [← one_div, ← one_div, div_mul_eq_mul_div, one_mul,
            div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < k))
              (by exact_mod_cast (by omega : 0 < k + 1))]
          have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk
          push_cast
          linarith⟩)
    simpa using (ht2.mul ht1).rpow_const (p := c) (Or.inl (by norm_num))
  rw [one_mul] at htend
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hroot⟩)

lemma exists_pow_near_one_of_completion {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hwq : ∀ q : ℚ, w (q : K) = |(q : ℝ)|) {y : K} (hy : w y = 1) :
    ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 1 ≤ m ∧ w (y ^ m - 1) < δ := by
  let : NormedField K := w.toNormedField
  let Khat := UniformSpace.Completion K
  let g : ℚ →+* Khat := (UniformSpace.Completion.coeRingHom).comp (Rat.castHom K)
  have hg_norm : ∀ q : ℚ, ‖g q‖ = |(q : ℝ)| := by
    intro q
    change ‖((Rat.castHom K q : K) : Khat)‖ = |(q : ℝ)|
    rw [UniformSpace.Completion.norm_coe]
    exact hwq q
  have hg_dist : Isometry g := by
    refine Isometry.of_dist_eq fun q₁ q₂ => ?_
    rw [dist_eq_norm, ← map_sub, hg_norm, Rat.dist_eq]
    norm_cast
  let fFun : ℝ → Khat := Rat.isDenseEmbedding_coe_real.isDenseInducing.extend g
  have hf_cont : Continuous fFun :=
    (uniformContinuous_uniformly_extend Rat.isUniformEmbedding_coe_real.isUniformInducing
      Rat.denseRange_cast hg_dist.uniformContinuous).continuous
  have hf_coe : ∀ q : ℚ, fFun q = g q := fun q =>
    Rat.isDenseEmbedding_coe_real.isDenseInducing.extend_eq hg_dist.uniformContinuous.continuous q
  have hf_add : ∀ x y : ℝ, fFun (x + y) = fFun x + fFun y := by
    have hdense : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have hfun : ∀ p : ℝ × ℝ, fFun (p.1 + p.2) = fFun p.1 + fFun p.2 := by
      intro p
      refine hdense.induction_on p (isClosed_eq
        (hf_cont.comp continuous_add)
        ((hf_cont.comp continuous_fst).add (hf_cont.comp continuous_snd))) ?_
      rintro ⟨q₁, q₂⟩
      simp only [Prod.map_apply, ← Rat.cast_add, hf_coe, map_add]
    exact fun x y => hfun (x, y)
  have hf_mul : ∀ x y : ℝ, fFun (x * y) = fFun x * fFun y := by
    have hdense : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have hfun : ∀ p : ℝ × ℝ, fFun (p.1 * p.2) = fFun p.1 * fFun p.2 := by
      intro p
      refine hdense.induction_on p (isClosed_eq
        (hf_cont.comp continuous_mul)
        ((hf_cont.comp continuous_fst).mul (hf_cont.comp continuous_snd))) ?_
      rintro ⟨q₁, q₂⟩
      simp only [Prod.map_apply, ← Rat.cast_mul, hf_coe, map_mul]
    exact fun x y => hfun (x, y)
  have hf_one : fFun 1 = 1 := by
    have h := hf_coe 1
    simpa using h
  let f : ℝ →+* Khat :=
    { toFun := fFun
      map_one' := hf_one
      map_mul' := hf_mul
      map_zero' := by simpa using hf_coe 0
      map_add' := hf_add }
  have hf_norm : ∀ r : ℝ, ‖f r‖ = ‖r‖ := by
    intro r
    refine Rat.denseRange_cast.induction_on r (isClosed_eq hf_cont.norm continuous_norm) ?_
    intro q
    change ‖fFun q‖ = ‖(q : ℝ)‖
    rw [hf_coe, hg_norm, Real.norm_eq_abs]
  let : Algebra ℝ Khat := RingHom.toAlgebra f
  let : NormedAlgebra ℝ Khat :=
    { norm_smul_le := fun r x => by
        rw [Algebra.smul_def]
        change ‖f r * x‖ ≤ ‖r‖ * ‖x‖
        rw [norm_mul, hf_norm] }
  have hsub : ∀ {F : Type} [NormedDivisionRing F] [NormedAlgebra ℝ F] [ProperSpace F]
      [FiniteDimensional ℝ F]
      (e : Khat ≃ₐ[ℝ] F), ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 1 ≤ m ∧ w (y ^ m - 1) < δ := by
    intro F _ _ _ _ e δ hδ
    have he_symm_cont : Continuous e.symm :=
      LinearMap.continuous_of_finiteDimensional (e.symm.toLinearMap)
    let yK : Khat := (y : Khat)
    have hyK : ‖yK‖ = 1 := by
      change ‖(y : Khat)‖ = 1
      rw [UniformSpace.Completion.norm_coe]
      exact hy
    have he_y : ‖e yK‖ = 1 := norm_algEquiv_eq_one e he_symm_cont hyK
    have htend0 : Tendsto e.symm (𝓝 (1 : F)) (𝓝 (1 : Khat)) := by
      simpa using he_symm_cont.tendsto (1 : F)
    rw [Metric.tendsto_nhds_nhds] at htend0
    obtain ⟨η, hη, hη_ball⟩ := htend0 δ hδ
    obtain ⟨m, hm1, hmη⟩ := exists_pow_near_one_of_compact he_y η hη
    refine ⟨m, hm1, ?_⟩
    have hdist : dist (e yK ^ m) 1 < η := by
      rwa [dist_eq_norm]
    have h1 : dist (yK ^ m) 1 < δ := by
      have hmap : e.symm (e yK ^ m) = yK ^ m := by simp
      simpa [hmap] using hη_ball hdist
    have h2 : w (y ^ m - 1) = dist (yK ^ m) 1 := by
      rw [dist_eq_norm]
      have heq : (yK ^ m - 1 : Khat) = ((y ^ m - 1 : K) : Khat) := by
        change (UniformSpace.Completion.coeRingHom (α := K)) y ^ m -
            (UniformSpace.Completion.coeRingHom (α := K)) 1 =
            (UniformSpace.Completion.coeRingHom (α := K)) (y ^ m - 1)
        rw [← map_pow, ← map_sub]
      rw [heq, UniformSpace.Completion.norm_coe]
      rfl
    rwa [h2]
  rcases NormedAlgebra.Real.nonempty_algEquiv_or Khat with hR | hC
  · obtain ⟨e⟩ := hR
    exact hsub e
  · obtain ⟨e⟩ := hC
    exact hsub e

lemma part3 {R : Type} [NormedCommRing R] [NormMulClass R] [NormOneClass R]
    (hnot : ¬ IsClosed {x : R | ‖x‖ < 1}) :
    closure {x : R | ‖x‖ < 1} = {x : R | ‖x‖ ≤ 1} := by
  rw [part1]
  let U : Set R := {x | ‖x‖ < 1}
  have hnbdd : ¬ ∀ n : ℕ, ‖(n : R)‖ ≤ 1 := by
    intro hbdd
    apply hnot
    rw [← closure_eq_iff_isClosed]
    refine Subset.antisymm (fun x hx => ?_) subset_closure
    obtain ⟨u, huU, hxu⟩ := Metric.mem_closure_iff.mp hx 1 zero_lt_one
    change ‖x‖ < 1
    rw [show x = u + (x - u) by ring]
    refine (isUltrametric_of_nat_norm_le_one hbdd u (x - u)).trans_lt ?_
    exact max_lt huU (by simpa [dist_eq_norm, norm_sub_rev] using hxu)
  push Not at hnbdd
  obtain ⟨n₀, hn₀⟩ := hnbdd
  obtain ⟨y, hy_cl, hy_not⟩ : ∃ y : R, y ∈ closure U ∧ y ∉ U := by
    by_contra hnone
    push Not at hnone
    apply hnot
    rw [← closure_eq_iff_isClosed]
    exact Subset.antisymm hnone subset_closure
  have hy_le : ‖y‖ ≤ 1 :=
    closure_minimal (fun (x : R) (hx : x ∈ U) => le_of_lt hx)
      (isClosed_le continuous_norm continuous_const) hy_cl
  have hy_ge : 1 ≤ ‖y‖ := not_lt.mp hy_not
  have hy_norm : ‖y‖ = 1 := le_antisymm hy_le hy_ge
  have : NoZeroDivisors R :=
    ⟨fun {a b} hab => by
      have h0 : ‖a‖ * ‖b‖ = 0 := by rw [← norm_mul, hab, norm_zero]
      rcases mul_eq_zero.mp h0 with ha | hb
      · exact Or.inl (norm_eq_zero.mp ha)
      · exact Or.inr (norm_eq_zero.mp hb)⟩
  have : Nontrivial R := ⟨⟨1, 0, fun h => by
    have := congrArg norm h
    simp at this⟩⟩
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let K := FractionRing R
  have hnorm_nzd : ∀ b : nonZeroDivisors R, ‖(b : R)‖ ≠ 0 := fun b hb =>
    nonZeroDivisors.ne_zero b.2 (norm_eq_zero.mp hb)
  have hv_wd : ∀ {a c : R} {b d : nonZeroDivisors R},
      Localization.r (nonZeroDivisors R) (a, b) (c, d) →
        ‖a‖ / ‖(b : R)‖ = ‖c‖ / ‖(d : R)‖ := by
    intro a c b d hr
    rw [Localization.r_iff_exists] at hr
    obtain ⟨t, ht⟩ := hr
    have h1 := congrArg norm ht
    simp only [norm_mul] at h1
    have ht0 : ‖(t : R)‖ ≠ 0 := hnorm_nzd t
    have h2 : ‖(d : R)‖ * ‖a‖ = ‖(b : R)‖ * ‖c‖ := mul_left_cancel₀ ht0 h1
    rw [div_eq_div_iff (hnorm_nzd b) (hnorm_nzd d)]
    linarith
  let vFun : K → ℝ := fun x => Localization.liftOn x (fun a b => ‖a‖ / ‖(b : R)‖) (fun hr => hv_wd hr)
  have hv_mk : ∀ (a : R) (b : nonZeroDivisors R),
      vFun (Localization.mk a b) = ‖a‖ / ‖(b : R)‖ := fun _ _ => rfl
  have hv_mul : ∀ x y : K, vFun (x * y) = vFun x * vFun y := by
    intro x y
    induction x using Localization.induction_on with | H x =>
    induction y using Localization.induction_on with | H y =>
    rcases x with ⟨a₁, b₁⟩
    rcases y with ⟨a₂, b₂⟩
    rw [Localization.mk_mul, hv_mk, hv_mk, hv_mk, norm_mul]
    simp only [Submonoid.coe_mul, norm_mul]
    ring
  have hv_nonneg : ∀ x : K, 0 ≤ vFun x := by
    intro x
    induction x using Localization.induction_on with | H x =>
    rcases x with ⟨a, b⟩
    rw [hv_mk]
    positivity
  have hv_eq_zero : ∀ x : K, vFun x = 0 ↔ x = 0 := by
    intro x
    induction x using Localization.induction_on with | H x =>
    rcases x with ⟨a, b⟩
    rw [hv_mk, div_eq_zero_iff]
    constructor
    · rintro (ha | hb)
      · rw [norm_eq_zero] at ha
        subst ha
        exact Localization.mk_zero b
      · exact False.elim (hnorm_nzd b hb)
    · intro h0
      left
      rw [← Localization.mk_zero b, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h0
      obtain ⟨t, ht⟩ := h0
      simp only [mul_zero] at ht
      have hmul := eq_zero_or_eq_zero_of_mul_eq_zero ht
      rcases hmul with ht0 | hda
      · exact False.elim (nonZeroDivisors.ne_zero t.2 ht0)
      · rcases eq_zero_or_eq_zero_of_mul_eq_zero hda with hb0 | ha0
        · exact False.elim (nonZeroDivisors.ne_zero b.2 hb0)
        · simp [ha0]
  have hv_add : ∀ x y : K, vFun (x + y) ≤ vFun x + vFun y := by
    intro x y
    induction x using Localization.induction_on with | H x =>
    induction y using Localization.induction_on with | H y =>
    rcases x with ⟨a₁, b₁⟩
    rcases y with ⟨a₂, b₂⟩
    rw [Localization.add_mk, hv_mk, hv_mk, hv_mk]
    simp only [Submonoid.coe_mul, norm_mul]
    have hb1 : 0 < ‖(b₁ : R)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hnorm_nzd b₁))
    have hb2 : 0 < ‖(b₂ : R)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hnorm_nzd b₂))
    rw [div_le_iff₀ (mul_pos hb1 hb2)]
    calc ‖(b₁ : R) * a₂ + (b₂ : R) * a₁‖
        ≤ ‖(b₁ : R) * a₂‖ + ‖(b₂ : R) * a₁‖ := norm_add_le _ _
      _ = ‖(b₁ : R)‖ * ‖a₂‖ + ‖(b₂ : R)‖ * ‖a₁‖ := by rw [norm_mul, norm_mul]
      _ = (‖a₁‖ / ‖(b₁ : R)‖ + ‖a₂‖ / ‖(b₂ : R)‖) * (‖(b₁ : R)‖ * ‖(b₂ : R)‖) := by
          field_simp
          ring
  let v : AbsoluteValue K ℝ :=
    { toFun := vFun
      map_mul' := hv_mul
      nonneg' := hv_nonneg
      eq_zero' := hv_eq_zero
      add_le' := hv_add }
  have hv_alg : ∀ r : R, v (algebraMap R K r) = ‖r‖ := by
    intro r
    change vFun (Localization.mk r 1) = ‖r‖
    rw [hv_mk]
    simp
  have hchar : CharZero R := by
    refine ⟨fun {m n} hmn => ?_⟩
    by_contra hne
    have hpos : ∃ p : ℕ, 0 < p ∧ (p : R) = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
        rw [Nat.cast_sub hlt.le, hmn, sub_self]
      · refine ⟨m - n, Nat.sub_pos_of_lt hgt, ?_⟩
        rw [Nat.cast_sub hgt.le, hmn, sub_self]
    obtain ⟨p, hp0, hpR⟩ := hpos
    let M : ℝ := (Finset.range p).sup' ⟨0, Finset.mem_range.mpr hp0⟩ (fun j => ‖(j : R)‖)
    have hbdd_M : ∀ k : ℕ, ‖(k : R)‖ ≤ M := by
      intro k
      have hk : (k : R) = ((k % p : ℕ) : R) := by
        conv_lhs => rw [← Nat.div_add_mod k p]
        simp [Nat.cast_add, Nat.cast_mul, hpR]
      rw [hk]
      exact Finset.le_sup' (fun j : ℕ => ‖(j : R)‖) (Finset.mem_range.mpr (Nat.mod_lt k hp0))
    have hlt_n : ∃ k : ℕ, M < ‖(n₀ : R)‖ ^ k := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max M 1) hn₀
      exact ⟨k, lt_of_le_of_lt (le_max_left _ _) hk⟩
    obtain ⟨k, hk⟩ := hlt_n
    have heq_pow : ‖((n₀ ^ k : ℕ) : R)‖ = ‖(n₀ : R)‖ ^ k := by
      rw [Nat.cast_pow, norm_pow]
    linarith [hbdd_M (n₀ ^ k), heq_pow]
  have : CharZero K := IsFractionRing.charZero R
  let vQ : AbsoluteValue ℚ ℝ := v.comp (Rat.castHom K).injective
  have hvQ_unbdd : ¬ ∀ n : ℕ, vQ n ≤ 1 := by
    intro hbdd
    have h1 : vQ n₀ = ‖(n₀ : R)‖ := by
      change v ((n₀ : ℚ) : K) = ‖(n₀ : R)‖
      simp only [Rat.cast_natCast, ← map_natCast (algebraMap R K), hv_alg]
    linarith [hbdd n₀]
  obtain ⟨c, hc0, hc⟩ :=
    (Rat.AbsoluteValue.exists_nat_rpow_iff_isEquiv (f := vQ) (g := Rat.AbsoluteValue.real)).mpr
      (Rat.AbsoluteValue.equiv_real_of_unbounded hvQ_unbdd)
  have hnat_K : ∀ n : ℕ, (v (n : K)) ^ c = (n : ℝ) := by
    intro n
    have h1 := hc n
    change (v ((Rat.castHom K) n)) ^ c = Rat.AbsoluteValue.real n at h1
    simpa [Rat.AbsoluteValue.real_eq_abs] using h1
  have hq_K : ∀ q : ℚ, (v (q : K)) ^ c = |(q : ℝ)| := by
    intro q
    rw [← Rat.num_div_den q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
      map_div₀, Real.div_rpow (v.nonneg _) (v.nonneg _), hnat_K q.den,
      ← AbsoluteValue.apply_natAbs_eq v q.num, hnat_K q.num.natAbs]
    simp [abs_div]
  let w : AbsoluteValue K ℝ :=
    { toFun := fun x => (v x) ^ c
      map_mul' := fun x y => by rw [map_mul, Real.mul_rpow (v.nonneg _) (v.nonneg _)]
      nonneg' := fun x => Real.rpow_nonneg (v.nonneg _) c
      eq_zero' := fun x => by
        rw [Real.rpow_eq_zero (v.nonneg _) hc0.ne', v.eq_zero]
      add_le' := artin_triangle v hc0 hnat_K }
  have hw_y : w (algebraMap R K y) = 1 := by
    change (v (algebraMap R K y)) ^ c = 1
    rw [hv_alg, hy_norm, Real.one_rpow]
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨m, hm1, hm_lt⟩ := exists_pow_near_one_of_completion w hq_K (y := algebraMap R K y)
    hw_y ((ε / 2) ^ c) (Real.rpow_pos_of_pos hε2 c)
  have hlt_R : ‖y ^ m - 1‖ < ε / 2 := by
    have h1 : ‖y ^ m - 1‖ ^ c < (ε / 2) ^ c := by
      rw [← hv_alg, map_sub, map_pow, map_one]
      exact hm_lt
    exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε2.le hc0).mp h1
  obtain ⟨u, huU, hdu⟩ := Metric.mem_closure_iff.mp hy_cl (ε / 2) hε2
  refine ⟨y ^ (m - 1) * u, ?_, ?_⟩
  · change ‖y ^ (m - 1) * u‖ < 1
    rw [norm_mul, norm_pow, hy_norm, one_pow, one_mul]
    exact huU
  · rw [dist_eq_norm, show 1 - y ^ (m - 1) * u = (1 - y ^ m) + y ^ (m - 1) * (y - u) by
      rw [mul_sub, ← pow_succ, Nat.sub_add_cancel hm1]
      ring]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_sub_rev 1 (y ^ m), norm_mul, norm_pow, hy_norm, one_pow, one_mul,
      show ‖y - u‖ = dist y u from (dist_eq_norm y u).symm]
    linarith

end OMA.MO200221

theorem OMA.solution : type_of% @OMA.S_mo_200221.main :=
  ⟨fun _ _ _ => OMA.MO200221.part1,
   fun _ _ _ _ => OMA.MO200221.part2,
   fun _ _ _ _ h => OMA.MO200221.part3 h⟩

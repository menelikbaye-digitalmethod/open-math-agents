import OMAStatements.S_mo_124161

open Polynomial Filter Topology
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_124161.main := by
  classical
  intro a b hab hlen ε hε
  rcases hab.eq_or_lt with rfl | hab'
  · exact ⟨1, one_ne_zero, by simpa using hε⟩
  let r := (b - a) / 4
  have hr : 0 < r := by dsimp [r]; linarith
  have hr' : r < 1 := by dsimp [r]; linarith
  let L : ℝ[X] := C (2 * r)⁻¹ * (X - C ((a + b) / 2))
  have hL : L.natDegree = 1 := by
    dsimp only [L]
    rw [natDegree_C_mul (by positivity : (2 * r)⁻¹ ≠ 0)]
    simp
  have hLc : L.leadingCoeff = (2 * r)⁻¹ := by simp [L, leadingCoeff_mul]
  -- The monic Chebyshev polynomial of degree n has norm at most 2 r^n.
  have basisPoly (n : ℕ) : ∃ q : ℝ[X], q.natDegree = n ∧ q.Monic ∧
      ∀ x ∈ Set.Icc a b, |q.eval x| ≤ 2 * r ^ n := by
    cases n with
    | zero => exact ⟨1, by simp, monic_one, by simp⟩
    | succ n =>
      let q := (Chebyshev.T ℝ (↑(n + 1) : ℤ)).comp L
      refine ⟨C (2 * r ^ (n+1)) * q, ?_, ?_, ?_⟩
      · rw [natDegree_C_mul (by positivity)]
        simp only [q, natDegree_comp, hL, Chebyshev.natDegree_T, Int.natAbs_natCast, mul_one]
      · change (C _ * q).leadingCoeff = 1
        rw [leadingCoeff_mul, leadingCoeff_C]
        simp only [q, leadingCoeff_comp (by omega : L.natDegree ≠ 0), hLc,
          Chebyshev.leadingCoeff_T, Chebyshev.natDegree_T, Int.natAbs_natCast,
          Nat.add_sub_cancel, mul_inv_rev, mul_pow, inv_pow]
        field_simp
        ring
      · intro x hx
        have hx' : |(x - (a+b)/2) / (2*r)| ≤ 1 := by
          rw [abs_div, abs_of_pos (by positivity : 0 < 2*r), div_le_iff₀ (by positivity),
            abs_le]
          obtain ⟨hl, hu⟩ := hx
          dsimp [r]
          constructor <;> linarith
        have hev : L.eval x = (x - (a+b)/2) / (2*r) := by simp [L, div_eq_inv_mul]
        simp only [eval_mul, eval_C, q, eval_comp, hev, abs_mul,
          abs_of_pos (by positivity : 0 < 2 * r ^ (n+1))]
        exact mul_le_of_le_one_right (by positivity) (Chebyshev.abs_eval_T_real_le_one _ hx')
  choose B hdeg hmon hnorm using basisPoly
  let f := Int.castRingHom ℝ
  -- Round coefficients in descending degree. Each correction has size at most one
  -- in the monic basis, and leaves every higher coefficient unchanged.
  have roundCoeffs (n : ℕ) (p : ℝ[X])
      (hp : ∀ k ≥ n, p.coeff k ∈ Set.range f) :
      ∃ (P : ℤ[X]) (c : ℕ → ℝ), (∀ i, |c i| ≤ 1) ∧ (∀ i ≥ n, c i = 0) ∧
        P.map f = p + ∑ i ∈ Finset.range n, C (c i) * B i ∧
        ∀ k ≥ n, (P.map f).coeff k = p.coeff k := by
    induction n generalizing p with
    | zero =>
      obtain ⟨P, hP⟩ := (mem_lifts _).mp ((lifts_iff_coeff_lifts p).mpr
        (fun k => hp k (Nat.zero_le k)))
      exact ⟨P, fun _ => 0, by simp, by simp, by simpa using hP, by simp [hP]⟩
    | succ n ih =>
      let d := (⌊p.coeff n⌋ : ℝ) - p.coeff n
      have hd : |d| ≤ 1 := by
        rw [abs_le]
        dsimp [d]
        constructor <;> linarith [Int.floor_le (p.coeff n), Int.lt_floor_add_one (p.coeff n)]
      let p' := p + C d * B n
      have high (k : ℕ) (hk : n < k) : p'.coeff k = p.coeff k := by
        simp [p', coeff_C_mul, coeff_eq_zero_of_natDegree_lt (show (B n).natDegree < k by rwa [hdeg])]
      obtain ⟨P, c, hc, hzero, hP, hhigh⟩ := ih p' (by
        intro k hk
        rcases hk.eq_or_lt with rfl | hk
        · refine ⟨⌊p.coeff n⌋, ?_⟩
          have hb : (B n).coeff n = 1 := by simpa only [hdeg] using (hmon n).coeff_natDegree
          simp only [p', coeff_add, coeff_C_mul, hb, mul_one]
          change _ = p.coeff n + ((⌊p.coeff n⌋ : ℝ) - p.coeff n)
          simp [f]
        · rw [high k hk]
          exact hp k hk)
      refine ⟨P, Function.update c n d, ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = n <;> simp [Function.update, hi, hc, hd]
      · intro i hi
        simpa [Function.update, show i ≠ n by omega] using hzero i (by omega)
      · rw [Finset.sum_range_succ, Function.update_self]
        have he : ∑ i ∈ Finset.range n, C (Function.update c n d i) * B i =
            ∑ i ∈ Finset.range n, C (c i) * B i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]
        rw [he, hP]
        dsimp [p']
        abel
      · intro k hk
        rw [hhigh k (by omega), high k hk]
  let I := Set.Icc a b
  let u (i : ℕ) : C(I, ℝ) := ⟨fun x => (B i).eval x, (B i).continuous.comp continuous_subtype_val⟩
  have hu (i : ℕ) : ‖u i‖ ≤ 2 * r ^ i :=
    (ContinuousMap.norm_le _ (by positivity)).mpr fun x => by
      change |(B i).eval (x : ℝ)| ≤ _
      exact hnorm i x x.property
  have rounded (n : ℕ) : ∃ (P : ℤ[X]) (c : ℕ → Set.Icc (-1 : ℝ) 1),
      (∀ k ≥ n, (P.map f).coeff k = (B n).coeff k) ∧
      (∀ x : I, (∑' i, (c i : ℝ) • u i) x = P.eval₂ f x) := by
    have topCoeff : (B n).coeff n = 1 := by simpa only [hdeg] using (hmon n).coeff_natDegree
    obtain ⟨P, c, hc, hz, hP, hhigh⟩ := roundCoeffs n (B n) (by
      intro k hk
      rcases hk.eq_or_lt with rfl | hk
      · exact ⟨1, by simp [topCoeff]⟩
      · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt (show (B n).natDegree < k by rwa [hdeg])]⟩)
    let t := Function.update c n 1
    have ht (i : ℕ) : t i ∈ Set.Icc (-1 : ℝ) 1 := by
      by_cases hi : i = n
      · simp [t, hi]
      · simpa [t, hi] using abs_le.mp (hc i)
    refine ⟨P, fun i => ⟨t i, ht i⟩, hhigh, ?_⟩
    intro x
    change (∑' i, t i • u i) x = _
    rw [tsum_eq_sum (s := Finset.range (n+1)) (fun i hi => by
      have hi' : n < i := by simpa using hi
      simp [t, hi'.ne', hz i hi'.le]), Finset.sum_range_succ, ← eval_map, hP]
    simp only [ContinuousMap.add_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, eval_add, eval_finsetSum, eval_mul, eval_C]
    rw [add_comm]
    congr 1
    · simp [t, u]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [t, (Finset.mem_range.mp hi).ne, u]
  choose P c hhigh hrepr using rounded
  -- Compactness gives a subsequence whose coefficients converge at each degree.
  -- The geometric bound makes the corresponding polynomials converge uniformly.
  obtain ⟨v, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq c
  let S (n : ℕ) : C(I, ℝ) := ∑' i, (c n i : ℝ) • u i
  let limit : C(I, ℝ) := ∑' i, (v i : ℝ) • u i
  have conv : Tendsto (fun n => S (φ n)) atTop (𝓝 limit) := by
    apply tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one hr.le hr').mul_left 2)
    · intro i
      have hi := (tendsto_pi_nhds.mp hlim i)
      exact (continuous_subtype_val.continuousAt.tendsto.comp hi).smul tendsto_const_nhds
    · apply Eventually.of_forall
      intro n i
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr (c (φ n) i).property)).trans (hu i)
  let D (n : ℕ) := S (φ (n+1)) - S (φ n)
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [D, Function.comp_apply, sub_self] using (conv.comp (tendsto_add_atTop_nat 1)).sub conv
  have hbound : Tendsto (fun n => (b-a) * ‖D n‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hD.norm.pow 2).const_mul (b-a)
  obtain ⟨n, hn⟩ := (hbound.eventually_lt_const hε).exists
  let Q := P (φ (n+1)) - P (φ n)
  have hlt : φ n < φ (n+1) := hφ (Nat.lt_succ_self n)
  have hQ : Q ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    have he' := congrArg (fun p : ℤ[X] => (p.map f).coeff (φ (n+1))) he
    change ((P (φ (n+1))).map f).coeff _ = ((P (φ n)).map f).coeff _ at he'
    rw [hhigh _ _ le_rfl, hhigh _ _ hlt.le,
      coeff_eq_zero_of_natDegree_lt (show (B (φ n)).natDegree < φ (n+1) by rwa [hdeg])] at he'
    have hm := (hmon (φ (n+1))).coeff_natDegree
    simp only [hdeg, he'] at hm
    exact zero_ne_one hm
  refine ⟨Q, hQ, ?_⟩
  calc
    _ ≤ ∫ _ in a..b, ‖D n‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on hab ((Q.continuous_eval₂ f).pow 2 |>.intervalIntegrable ..)
        (intervalIntegrable_const)
      intro x hx
      have he : D n ⟨x, hx⟩ = Q.eval₂ f x := by
        change S (φ (n+1)) ⟨x, hx⟩ - S (φ n) ⟨x, hx⟩ = _
        rw [show S (φ (n+1)) ⟨x, hx⟩ = _ from hrepr _ _, show S (φ n) ⟨x, hx⟩ = _ from hrepr _ _]
        simp [Q, eval₂_sub]
      have he' := (D n).norm_coe_le_norm (⟨x, hx⟩ : I)
      rw [he, Real.norm_eq_abs] at he'
      change (Q.eval₂ f x) ^ 2 ≤ ‖D n‖ ^ 2
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr he'
    _ = (b-a) * ‖D n‖ ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ < ε := hn

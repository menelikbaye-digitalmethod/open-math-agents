import OMAStatements.S_mo_292348

namespace OMA.P_mo_292348
open OMA.S_mo_292348 Finset

/-- Boundedness of the bilinear form of a non-negative matrix, tested on finitely supported
non-negative vectors. -/
def Bdd (c : ℕ → ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ (S R : Finset ℕ) (u v : ℕ → ℝ), (∀ i, 0 ≤ u i) → (∀ j, 0 ≤ v j) →
    ∑ m ∈ S, ∑ n ∈ R, c m n * u m * v n ≤ K * √(∑ m ∈ S, u m ^ 2) * √(∑ n ∈ R, v n ^ 2)

theorem two_pos : 0 < (2 : ENNReal).toReal := by simp

theorem sqrt_sum_le (x : L2) (R : Finset ℕ) : √(∑ n ∈ R, ‖x n‖ ^ 2) ≤ ‖x‖ := by
  have h := lp.sum_rpow_le_norm_rpow two_pos x R
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  calc √(∑ n ∈ R, ‖x n‖ ^ 2) ≤ √(‖x‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)

theorem rpow_split (x t : ℝ) (hx : 0 ≤ x) : x ^ t * x ^ (1 - t) = x := by
  rw [← Real.rpow_add' hx (by simp), add_sub_cancel, Real.rpow_one]

theorem bdd_of_entry (T : L2 →L[ℂ] L2) (a : ℕ → ℕ → ℝ) (ha : ∀ m n, 0 ≤ a m n)
    (hT : ∀ m n, entry T m n = (a m n : ℂ)) : Bdd a ‖T‖ := by
  intro S R u v hu hv
  obtain ⟨x, hx⟩ : ∃ x : L2, x = ∑ n ∈ R, lp.single 2 n ((v n : ℝ) : ℂ) := ⟨_, rfl⟩
  have hxn : ‖x‖ = √(∑ n ∈ R, v n ^ 2) := by
    have h := lp.norm_sum_single two_pos (fun n => ((v n : ℝ) : ℂ)) R
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [← hx] at h
    have h2 : ∑ n ∈ R, v n ^ 2 = ‖x‖ ^ 2 := by
      rw [h]; refine sum_congr rfl fun n _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h2, Real.sqrt_sq (norm_nonneg _)]
  have hTx : ∀ m, T x m = ((∑ n ∈ R, a m n * v n : ℝ) : ℂ) := by
    intro m
    have h1 : T x = ∑ n ∈ R, ((v n : ℝ) : ℂ) • T (lp.single 2 n 1) := by
      rw [hx, map_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [← map_smul, ← lp.single_smul, smul_eq_mul, mul_one]
    rw [h1, lp.coeFn_sum, Finset.sum_apply]
    push_cast
    refine sum_congr rfl fun n _ => ?_
    have h2 := hT m n
    unfold entry at h2
    rw [lp.coeFn_smul, Pi.smul_apply, h2, smul_eq_mul, mul_comm]
  have hnorm : ∀ m, ‖T x m‖ = ∑ n ∈ R, a m n * v n := by
    intro m
    rw [hTx, Complex.norm_real, Real.norm_of_nonneg]
    exact sum_nonneg fun n _ => mul_nonneg (ha m n) (hv n)
  calc ∑ m ∈ S, ∑ n ∈ R, a m n * u m * v n = ∑ m ∈ S, u m * ‖T x m‖ := by
        refine sum_congr rfl fun m _ => ?_
        rw [hnorm, mul_sum]; refine sum_congr rfl fun n _ => ?_; ring
    _ ≤ √(∑ m ∈ S, u m ^ 2) * √(∑ m ∈ S, ‖T x m‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(∑ m ∈ S, u m ^ 2) * (‖T‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((sqrt_sum_le (T x) S).trans (T.le_opNorm x))
          (Real.sqrt_nonneg _)
    _ = _ := by rw [hxn]; ring

theorem bdd_interp (a b : ℕ → ℕ → ℝ) (ha : ∀ m n, 0 ≤ a m n) (hb : ∀ m n, 0 ≤ b m n)
    (K1 K2 : ℝ) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (h1 : Bdd a K1) (h2 : Bdd b K2)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    Bdd (fun m n => a m n ^ t * b m n ^ (1 - t)) (K1 ^ t * K2 ^ (1 - t)) := by
  intro S R u v hu hv
  have hs : 0 < 1 - t := by linarith
  have hU : 0 ≤ √(∑ m ∈ S, u m ^ 2) := Real.sqrt_nonneg _
  have hV : 0 ≤ √(∑ n ∈ R, v n ^ 2) := Real.sqrt_nonneg _
  have hpq : (1 / t).HolderConjugate (1 / (1 - t)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨one_lt_one_div ht0 ht1, ?_⟩
    rw [one_div, one_div, inv_inv, inv_inv]; ring
  have ha2 : ∀ m n, 0 ≤ a m n * u m * v n := fun m n =>
    mul_nonneg (mul_nonneg (ha _ _) (hu _)) (hv _)
  have hb2 : ∀ m n, 0 ≤ b m n * u m * v n := fun m n =>
    mul_nonneg (mul_nonneg (hb _ _) (hu _)) (hv _)
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg (s := S ×ˢ R)
    (f := fun p => (a p.1 p.2 * u p.1 * v p.2) ^ t)
    (g := fun p => (b p.1 p.2 * u p.1 * v p.2) ^ (1 - t)) hpq
    (fun p _ => Real.rpow_nonneg (ha2 _ _) _) (fun p _ => Real.rpow_nonneg (hb2 _ _) _)
  have e1 : ∑ p ∈ S ×ˢ R, ((a p.1 p.2 * u p.1 * v p.2) ^ t) ^ (1 / t)
      = ∑ m ∈ S, ∑ n ∈ R, a m n * u m * v n := by
    rw [sum_product]; refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    rw [← Real.rpow_mul (ha2 m n), mul_one_div_cancel ht0.ne', Real.rpow_one]
  have e2 : ∑ p ∈ S ×ˢ R, ((b p.1 p.2 * u p.1 * v p.2) ^ (1 - t)) ^ (1 / (1 - t))
      = ∑ m ∈ S, ∑ n ∈ R, b m n * u m * v n := by
    rw [sum_product]; refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    rw [← Real.rpow_mul (hb2 m n), mul_one_div_cancel hs.ne', Real.rpow_one]
  have e3 : ∑ p ∈ S ×ˢ R,
        (a p.1 p.2 * u p.1 * v p.2) ^ t * (b p.1 p.2 * u p.1 * v p.2) ^ (1 - t)
      = ∑ m ∈ S, ∑ n ∈ R, (a m n ^ t * b m n ^ (1 - t)) * u m * v n := by
    rw [sum_product]; refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    rw [Real.mul_rpow (mul_nonneg (ha _ _) (hu _)) (hv _), Real.mul_rpow (ha _ _) (hu _),
      Real.mul_rpow (mul_nonneg (hb _ _) (hu _)) (hv _), Real.mul_rpow (hb _ _) (hu _)]
    have hu2 := rpow_split (u m) t (hu m)
    have hv2 := rpow_split (v n) t (hv n)
    calc a m n ^ t * u m ^ t * v n ^ t * (b m n ^ (1 - t) * u m ^ (1 - t) * v n ^ (1 - t))
        = a m n ^ t * b m n ^ (1 - t) * (u m ^ t * u m ^ (1 - t))
            * (v n ^ t * v n ^ (1 - t)) := by ring
      _ = _ := by rw [hu2, hv2]
  simp only [one_div_one_div] at H
  rw [e1, e2, e3] at H
  have hP := h1 S R u v hu hv
  have hQ := h2 S R u v hu hv
  have hP0 : 0 ≤ ∑ m ∈ S, ∑ n ∈ R, a m n * u m * v n :=
    sum_nonneg fun m _ => sum_nonneg fun n _ => ha2 m n
  have hQ0 : 0 ≤ ∑ m ∈ S, ∑ n ∈ R, b m n * u m * v n :=
    sum_nonneg fun m _ => sum_nonneg fun n _ => hb2 m n
  refine H.trans ((mul_le_mul (Real.rpow_le_rpow hP0 hP ht0.le) (Real.rpow_le_rpow hQ0 hQ hs.le)
    (Real.rpow_nonneg hQ0 _) (Real.rpow_nonneg (hP0.trans hP) _)).trans (le_of_eq ?_))
  rw [Real.mul_rpow (mul_nonneg hK1 hU) hV, Real.mul_rpow hK1 hU,
    Real.mul_rpow (mul_nonneg hK2 hU) hV, Real.mul_rpow hK2 hU]
  have hu2 := rpow_split _ t hU
  have hv2 := rpow_split _ t hV
  calc _ = K1 ^ t * K2 ^ (1 - t) * (√(∑ m ∈ S, u m ^ 2) ^ t * √(∑ m ∈ S, u m ^ 2) ^ (1 - t))
        * (√(∑ n ∈ R, v n ^ 2) ^ t * √(∑ n ∈ R, v n ^ 2) ^ (1 - t)) := by ring
    _ = _ := by rw [hu2, hv2]

theorem exists_op (c : ℕ → ℕ → ℝ) (hc : ∀ m n, 0 ≤ c m n) (K : ℝ) (hK : 0 ≤ K) (h : Bdd c K) :
    ∃ C : L2 →L[ℂ] L2, (∀ m n, entry C m n = (c m n : ℂ)) ∧ ‖C‖ ≤ K := by
  have hsum : ∀ (x : L2) (m : ℕ), Summable (fun n => c m n * ‖x n‖) := by
    intro x m
    refine summable_of_sum_le (c := K * ‖x‖) (fun n => mul_nonneg (hc m n) (norm_nonneg _))
      fun R => ?_
    have h0 := h {m} R (fun _ => 1) (fun n => ‖x n‖) (fun _ => zero_le_one)
      (fun _ => norm_nonneg _)
    simp only [sum_singleton, mul_one, one_pow, Real.sqrt_one] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (sqrt_sum_le x R) hK)
  have he : ∀ (x : L2) (m : ℕ),
      (fun n => ‖(c m n : ℂ) * x n‖) = fun n => c m n * ‖x n‖ := by
    intro x m; funext n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc m n)]
  have hsumC : ∀ (x : L2) (m : ℕ), Summable (fun n => (c m n : ℂ) * x n) := by
    intro x m
    refine Summable.of_norm ?_
    rw [he]; exact hsum x m
  have hnorm_le : ∀ (x : L2) (m : ℕ),
      ‖∑' n, (c m n : ℂ) * x n‖ ≤ ∑' n, c m n * ‖x n‖ := by
    intro x m
    have h0 := norm_tsum_le_tsum_norm (f := fun n => (c m n : ℂ) * x n)
      (by rw [he]; exact hsum x m)
    rwa [he] at h0
  have hbil : ∀ (x : L2) (S : Finset ℕ) (u : ℕ → ℝ), (∀ i, 0 ≤ u i) →
      ∑ m ∈ S, u m * ∑' n, c m n * ‖x n‖ ≤ K * √(∑ m ∈ S, u m ^ 2) * ‖x‖ := by
    intro x S u hu
    have e1 : ∑ m ∈ S, u m * ∑' n, c m n * ‖x n‖
        = ∑' n, ∑ m ∈ S, u m * (c m n * ‖x n‖) := by
      rw [Summable.tsum_finsetSum (fun m _ => (hsum x m).mul_left (u m))]
      refine sum_congr rfl fun m _ => ?_
      rw [tsum_mul_left]
    rw [e1]
    refine Summable.tsum_le_of_sum_le (summable_sum fun m _ => (hsum x m).mul_left (u m))
      fun R => ?_
    rw [sum_comm]
    have h0 := h S R u (fun n => ‖x n‖) hu (fun _ => norm_nonneg _)
    calc ∑ m ∈ S, ∑ n ∈ R, u m * (c m n * ‖x n‖)
        = ∑ m ∈ S, ∑ n ∈ R, c m n * u m * ‖x n‖ := by
          refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring
      _ ≤ _ := h0
      _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_sum_le x R) (mul_nonneg hK (Real.sqrt_nonneg _))
  have hsq : ∀ (x : L2) (S : Finset ℕ),
      ∑ m ∈ S, ‖∑' n, (c m n : ℂ) * x n‖ ^ 2 ≤ (K * ‖x‖) ^ 2 := by
    intro x S
    have hy0 : ∀ m, 0 ≤ ∑' n, c m n * ‖x n‖ := fun m =>
      tsum_nonneg fun n => mul_nonneg (hc m n) (norm_nonneg _)
    have h1 : ∑ m ∈ S, ‖∑' n, (c m n : ℂ) * x n‖ ^ 2 ≤ ∑ m ∈ S, (∑' n, c m n * ‖x n‖) ^ 2 :=
      sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hnorm_le x m) 2
    refine h1.trans ?_
    have h2 := hbil x S (fun m => ∑' n, c m n * ‖x n‖) hy0
    have h3 : ∑ m ∈ S, (∑' n, c m n * ‖x n‖) * ∑' n, c m n * ‖x n‖
        = ∑ m ∈ S, (∑' n, c m n * ‖x n‖) ^ 2 :=
      sum_congr rfl fun m _ => (sq _).symm
    rw [h3] at h2
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∑ m ∈ S, (∑' n, c m n * ‖x n‖) ^ 2 := ⟨_, rfl⟩
    rw [← hs] at h2 ⊢
    have hs0 : 0 ≤ s := hs ▸ sum_nonneg fun m _ => sq_nonneg _
    have h4 : √s * √s = s := Real.mul_self_sqrt hs0
    have h5 : √s ≤ K * ‖x‖ := by
      by_contra hlt
      rw [not_le] at hlt
      have hpos : 0 < √s := lt_of_le_of_lt (mul_nonneg hK (norm_nonneg _)) hlt
      nlinarith [mul_pos hpos (sub_pos.mpr hlt)]
    calc s = √s * √s := h4.symm
      _ ≤ (K * ‖x‖) * (K * ‖x‖) :=
          mul_le_mul h5 h5 (Real.sqrt_nonneg _) (mul_nonneg hK (norm_nonneg _))
      _ = _ := by ring
  have hmem : ∀ x : L2, Memℓp (fun m => ∑' n, (c m n : ℂ) * x n) 2 := by
    intro x
    refine memℓp_gen' (C := (K * ‖x‖) ^ 2) fun S => ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact hsq x S
  let g : L2 →ₗ[ℂ] L2 :=
    { toFun := fun x => ⟨fun m => ∑' n, (c m n : ℂ) * x n, hmem x⟩
      map_add' := by
        intro x y
        apply lp.ext; funext m
        change ∑' n, (c m n : ℂ) * (x + y) n
          = (∑' n, (c m n : ℂ) * x n) + ∑' n, (c m n : ℂ) * y n
        rw [← (hsumC x m).tsum_add (hsumC y m)]
        congr 1; funext n
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := by
        intro r x
        apply lp.ext; funext m
        change ∑' n, (c m n : ℂ) * (r • x) n = r * ∑' n, (c m n : ℂ) * x n
        rw [← tsum_mul_left]
        congr 1; funext n
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }
  have hg : ∀ x, ‖g x‖ ≤ K * ‖x‖ := by
    intro x
    refine lp.norm_le_of_forall_sum_le two_pos (mul_nonneg hK (norm_nonneg _)) fun S => ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact hsq x S
  refine ⟨g.mkContinuous K hg, ?_, ?_⟩
  · intro m n
    change ∑' k, (c m k : ℂ) * (lp.single 2 n (1 : ℂ) : L2) k = _
    rw [tsum_eq_single n]
    · rw [lp.single_apply_self, mul_one]
    · intro k hk
      rw [lp.single_apply_ne _ _ _ hk, mul_zero]
  · exact LinearMap.mkContinuous_norm_le _ hK _

end OMA.P_mo_292348

open OMA.S_mo_292348 OMA.P_mo_292348 in
theorem OMA.solution : type_of% @OMA.S_mo_292348.main := by
  intro A B a b ha hb hA hB t ht0 ht1
  rcases ht0.eq_or_lt with h0 | h0
  · subst h0
    refine ⟨B, fun m n => ?_, ?_⟩
    · rw [hB, Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]
    · rw [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]
  rcases ht1.eq_or_lt with h1 | h1
  · subst h1
    refine ⟨A, fun m n => ?_, ?_⟩
    · rw [hA, sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
    · rw [sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
  exact exists_op _
    (fun m n => mul_nonneg (Real.rpow_nonneg (ha m n) _) (Real.rpow_nonneg (hb m n) _))
    _ (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    (bdd_interp a b ha hb _ _ (norm_nonneg _) (norm_nonneg _) (bdd_of_entry A a ha hA)
      (bdd_of_entry B b hb hB) t h0 h1)

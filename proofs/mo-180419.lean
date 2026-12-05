import OMAStatements.S_mo_180419
import Mathlib

-- Counterexample on H = ℓ²(ℕ): C is the diagonal operator with entries 1/(n+1)^2, and A is the
-- rank-one projection x ↦ ⟪u, x⟫ u with u n = 1/(n+1). On the basis vector e_N,
-- ‖C (A e_N)‖ = ‖C u‖/(N+1) while ‖C e_N‖ = 1/(N+1)^2, so the ratio grows like N.

namespace OMA.P180419

open scoped InnerProductSpace ComplexConjugate

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

noncomputable def c (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2

theorem c_pos (n : ℕ) : 0 < c n := by unfold c; positivity

theorem c_le (n : ℕ) : c n ≤ 1 := by
  unfold c
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

theorem two_toReal : (2 : ENNReal).toReal = 2 := by norm_num

theorem memC (x : H) : Memℓp (fun n => (c n : ℂ) * x n) 2 := by
  apply memℓp_gen
  rw [two_toReal]
  have hx := (lp.memℓp x).summable (by rw [two_toReal]; norm_num)
  rw [two_toReal] at hx
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hx
  rw [norm_mul]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  have h1 : ‖(c n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (c_pos n)]; exact c_le n
  calc ‖(c n : ℂ)‖ * ‖x n‖ ≤ 1 * ‖x n‖ := by gcongr
    _ = ‖x n‖ := one_mul _

noncomputable def Cl : H →ₗ[ℂ] H where
  toFun x := ⟨fun n => (c n : ℂ) * x n, memC x⟩
  map_add' x y := by
    ext n
    exact mul_add _ _ _
  map_smul' a x := by
    ext n
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    show (c n : ℂ) * (a * x n) = a * ((c n : ℂ) * x n)
    ring

theorem Cl_apply (x : H) (n : ℕ) : Cl x n = (c n : ℂ) * x n := rfl

theorem Cl_bound (x : H) : ‖Cl x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  have hp : 0 < (2 : ENNReal).toReal := by rw [two_toReal]; norm_num
  apply lp.norm_le_of_tsum_le hp (norm_nonneg x)
  rw [lp.norm_rpow_eq_tsum hp x]
  have hx := (lp.memℓp x).summable hp
  have hy := (lp.memℓp (Cl x)).summable hp
  refine Summable.tsum_le_tsum (fun n => ?_) hy hx
  apply Real.rpow_le_rpow (by positivity) _ hp.le
  rw [Cl_apply, norm_mul]
  have h1 : ‖(c n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (c_pos n)]; exact c_le n
  calc ‖(c n : ℂ)‖ * ‖x n‖ ≤ 1 * ‖x n‖ := by gcongr
    _ = ‖x n‖ := one_mul _

noncomputable def C : H →L[ℂ] H := Cl.mkContinuous 1 Cl_bound

theorem C_apply (x : H) (n : ℕ) : C x n = (c n : ℂ) * x n := rfl

theorem C_inner (x y : H) : ⟪C x, y⟫_ℂ = ⟪x, C y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext n
  rw [C_apply, C_apply]
  have hs : star (c n : ℂ) = (c n : ℂ) := Complex.conj_ofReal _
  simp only [inner, star_mul', hs]
  ring

theorem C_sa : IsSelfAdjoint C := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact C_inner x y

theorem C_pd (x : H) (hx : x ≠ 0) : 0 < RCLike.re ⟪C x, x⟫_ℂ := by
  obtain ⟨m, hm⟩ : ∃ m, x m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (lp.ext (funext h))
  have hs := (lp.hasSum_inner (C x) x).mapL (Complex.reCLM)
  have hterm : ∀ n, Complex.reCLM ⟪C x n, x n⟫_ℂ = c n * ‖x n‖ ^ 2 := by
    intro n
    rw [C_apply]
    have hs : star (c n : ℂ) = (c n : ℂ) := Complex.conj_ofReal _
    have hz : star (x n) * x n = ((‖x n‖ ^ 2 : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, RCLike.conj_mul]
      norm_cast
    simp only [Complex.reCLM_apply, inner, star_mul', hs]
    rw [mul_comm (c n : ℂ), ← mul_assoc, mul_comm (x n), hz, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]
  simp only [hterm] at hs
  change 0 < Complex.reCLM ⟪C x, x⟫_ℂ
  rw [← hs.tsum_eq]
  refine Summable.tsum_pos hs.summable (fun n => by have := c_pos n; positivity) m ?_
  have := c_pos m
  have : 0 < ‖x m‖ := norm_pos_iff.2 hm
  positivity

theorem C_single (N : ℕ) : C (lp.single 2 N (1 : ℂ)) = lp.single 2 N (c N : ℂ) := by
  ext n
  rw [C_apply, lp.single_apply, lp.single_apply]
  by_cases h : n = N
  · subst h; simp
  · simp [h]

theorem summable_inv_sq : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  simpa using this

theorem C_hs : OMA.S_mo_180419.IsHilbertSchmidt C := by
  refine ⟨ℕ, default, ?_⟩
  have hb : ∀ i, ((default : HilbertBasis ℕ ℂ H) i) = lp.single 2 i (1 : ℂ) := by
    intro i
    rw [← HilbertBasis.repr_symm_single]
    rfl
  have : (fun i => ‖C ((default : HilbertBasis ℕ ℂ H) i)‖ ^ 2) = fun i => (c i) ^ 2 := by
    funext i
    rw [hb, C_single, lp.norm_single (by norm_num), Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  rw [this]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) summable_inv_sq
  have := c_pos n
  have := c_le n
  calc c n ^ 2 ≤ c n * 1 := by rw [sq]; gcongr
    _ = 1 / ((n : ℝ) + 1) ^ 2 := by rw [mul_one]; rfl

noncomputable def uf (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)

theorem mem_u : Memℓp uf 2 := by
  apply memℓp_gen
  rw [two_toReal]
  have : (fun n => ‖uf n‖ ^ (2 : ℝ)) = fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    funext n
    rw [uf, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      Real.rpow_two, div_pow, one_pow]
  rw [this]
  exact summable_inv_sq

noncomputable def u : H := ⟨uf, mem_u⟩

noncomputable def A : H →L[ℂ] H := (innerSL ℂ u).smulRight u

theorem A_apply (x : H) : A x = ⟪u, x⟫_ℂ • u := rfl

theorem A_sa : IsSelfAdjoint A := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, A_apply, inner_smul_left, inner_smul_right,
    inner_conj_symm]
  ring

theorem A_pos (x : H) : 0 ≤ RCLike.re ⟪A x, x⟫_ℂ := by
  have : ⟪A x, x⟫_ℂ = ((‖⟪u, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [A_apply, inner_smul_left, RCLike.conj_mul]
    norm_cast
  rw [this, RCLike.re_to_complex, Complex.ofReal_re]
  positivity

theorem sep : TopologicalSpace.SeparableSpace H := by
  let b : HilbertBasis ℕ ℂ H := default
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hd := b.dense_span
  have h1 : TopologicalSpace.IsSeparable (Submodule.span ℂ (Set.range b) : Set H) :=
    (Set.countable_range b).isSeparable.span
  rw [← TopologicalSpace.isSeparable_closure] at h1
  have : closure ((Submodule.span ℂ (Set.range b)) : Set H) = Set.univ := by
    have := congrArg (fun S : Submodule ℂ H => (S : Set H)) hd
    simpa only [Submodule.topologicalClosure_coe, Submodule.top_coe] using this
  rwa [this] at h1

theorem Cu_ne : C u ≠ 0 := by
  intro h
  have := congrArg (fun z : H => z 0) h
  simp only [C_apply, lp.coeFn_zero, Pi.zero_apply] at this
  have h0 : u 0 = uf 0 := rfl
  rw [h0, uf] at this
  have := c_pos 0
  simp_all

end OMA.P180419

open OMA.P180419 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180419.main) := by
  intro h
  obtain ⟨M, hM⟩ := @h H _ _ _ sep C A C_sa C_pd C_hs A_sa A_pos
  have hK : 0 < ‖C u‖ := norm_pos_iff.2 Cu_ne
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ‖C u‖)
  have h1 := hM (lp.single 2 N (1 : ℂ))
  rw [C_single, A_apply, map_smul, lp.inner_single_right, norm_smul, lp.norm_single (by norm_num),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (c_pos N)] at h1
  have hu : ‖inner ℂ (u N) (1 : ℂ)‖ = 1 / ((N : ℝ) + 1) := by
    have h0 : u N = uf N := rfl
    rw [h0, uf]
    simp only [inner, one_mul]
    rw [norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hu] at h1
  unfold c at h1
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 : ‖C u‖ * ((N : ℝ) + 1) ≤ M := by
    have h3 : 1 / ((N : ℝ) + 1) * ‖C u‖ * ((N : ℝ) + 1) ^ 2 ≤ M := by
      calc 1 / ((N : ℝ) + 1) * ‖C u‖ * ((N : ℝ) + 1) ^ 2
          ≤ M * (1 / ((N : ℝ) + 1) ^ 2) * ((N : ℝ) + 1) ^ 2 := by gcongr
        _ = M := by field_simp
    calc ‖C u‖ * ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) * ‖C u‖ * ((N : ℝ) + 1) ^ 2 := by
          field_simp
      _ ≤ M := h3
  rw [div_lt_iff₀ hK] at hN
  nlinarith

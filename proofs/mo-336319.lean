import OMAStatements.S_mo_336319
import Mathlib

open OMA.S_mo_336319

theorem OMA.eig_sum {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (D : M →ₗ[K] M)
    (μ : ℕ → K) (hμ : Function.Injective μ) (s : Finset ℕ) :
    ∀ v : ℕ → M, (∀ k ∈ s, D (v k) = μ k • v k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro v hv hsum k hk
    have h1 : ∀ j ∈ s, (μ j - μ a) • v j = 0 := by
      apply ih (fun j => (μ j - μ a) • v j)
      · intro j hj
        rw [map_smul, hv j (Finset.mem_insert_of_mem hj), smul_comm]
      · have h2 := congrArg D hsum
        rw [map_sum, map_zero] at h2
        have h3 : ∑ j ∈ insert a s, (μ j - μ a) • v j = 0 := by
          calc ∑ j ∈ insert a s, (μ j - μ a) • v j
              = ∑ j ∈ insert a s, (D (v j)) - μ a • ∑ j ∈ insert a s, v j := by
                rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro j hj
                rw [hv j hj, sub_smul]
            _ = 0 := by rw [h2, hsum, smul_zero, sub_zero]
        rw [Finset.sum_insert ha] at h3
        simpa using h3
    have h4 : ∀ j ∈ s, v j = 0 := by
      intro j hj
      rcases smul_eq_zero.mp (h1 j hj) with h | h
      · exfalso
        apply ha
        have hja : j = a := hμ (sub_eq_zero.mp h)
        rwa [← hja]
      · exact h
    rw [Finset.sum_insert ha, Finset.sum_eq_zero h4, add_zero] at hsum
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hsum
    · exact h4 k hk

theorem OMA.comm_pow {R : Type*} [Ring R] [Algebra ℂ R] (X a : R)
    (h : X * a - a * X = (2 : ℂ) • a) (k : ℕ) :
    X * a ^ k - a ^ k * X = ((2 * k : ℕ) : ℂ) • a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : X * a ^ (k + 1) - a ^ (k + 1) * X
        = (X * a ^ k - a ^ k * X) * a + a ^ k * (X * a - a * X) := by
      rw [pow_succ]; noncomm_ring
    rw [h1, ih, h, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul]
    congr 1
    push_cast
    ring

/-- The diagonal element h of sl_2(C). -/
noncomputable def OMA.hh : L :=
  LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ)

theorem OMA.lie_hh_e : ⁅OMA.hh, e⁆ = (2 : ℂ) • e := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.hh, e, Matrix.mul_apply, Matrix.single]
  norm_num

theorem OMA.e_ne_zero : e ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : L => x.val 0 1) h
  simp [e, Matrix.single] at h1

theorem OMA.cent_e (y : L) : ⁅e, y⁆ = 0 ↔ ∃ a : ℂ, y = a • e := by
  constructor
  · intro h
    have h1 := congrArg Subtype.val h
    rw [LieAlgebra.SpecialLinear.sl_bracket] at h1
    have h00 := congrFun (congrFun h1 0) 0
    have h01 := congrFun (congrFun h1 0) 1
    have htr : Matrix.trace y.val = 0 := y.property
    simp [e, Matrix.mul_apply, Matrix.single] at h00 h01
    simp [Matrix.trace, Fin.sum_univ_two] at htr
    refine ⟨y.val 0 1, ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, Matrix.single]
    · linear_combination (htr - h01) / 2
    · exact h00
    · linear_combination (htr + h01) / 2
  · rintro ⟨a, rfl⟩
    simp

theorem OMA.solution : type_of% @OMA.S_mo_336319.main := by
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨y1, y2⟩ := y
    rw [LieAlgebra.Prod.bracket_apply, Prod.mk_eq_zero, OMA.cent_e, OMA.cent_e]
    constructor
    · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      exact ⟨a, b, rfl⟩
    · rintro ⟨a, b, h⟩
      rw [Prod.mk.injEq] at h
      exact ⟨⟨a, h.1⟩, ⟨b, h.2⟩⟩
  · intro V _ _ _ _ hρ hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨p, hp⟩ := hmem
    have hp' : Polynomial.aeval (LieModule.toEnd ℂ (L × L) V (e, e)) p
        = LieModule.toEnd ℂ (L × L) V (e, 0) := hp
    clear hp
    generalize ha0 : LieModule.toEnd ℂ (L × L) V (e, e) = a0 at hp'
    generalize hb : LieModule.toEnd ℂ (L × L) V (e, 0) = b at hp'
    obtain ⟨X, hX⟩ : ∃ X, LieModule.toEnd ℂ (L × L) V (OMA.hh, OMA.hh) = X := ⟨_, rfl⟩
    have hXa : X * a0 - a0 * X = (2 : ℂ) • a0 := by
      subst hX ha0
      ext m
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LieModule.toEnd_apply_apply,
        LinearMap.smul_apply]
      rw [← lie_lie, LieAlgebra.Prod.bracket_apply, OMA.lie_hh_e, ← Prod.smul_mk, smul_lie]
    have hXb : X * b - b * X = (2 : ℂ) • b := by
      subst hX hb
      ext m
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LieModule.toEnd_apply_apply,
        LinearMap.smul_apply]
      rw [← lie_lie, LieAlgebra.Prod.bracket_apply, OMA.lie_hh_e, lie_zero,
        show (((2 : ℂ) • e, (0 : L)) : L × L) = (2 : ℂ) • ((e, 0) : L × L) by simp, smul_lie]
    have hsum := OMA.eig_sum (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X)
      (fun k : ℕ => ((2 * k : ℕ) : ℂ))
      (by intro i j hij; simpa using hij)
      (Finset.range (p.natDegree + 2))
      (fun k => p.coeff k • a0 ^ k - (if k = 1 then b else 0))
      (by
        intro k _
        simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
        have h1 := OMA.comm_pow X a0 hXa k
        by_cases hk : k = 1
        · subst hk
          simp only [if_true]
          rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
          rw [show p.coeff 1 • (X * a0 ^ 1) - X * b - (p.coeff 1 • (a0 ^ 1 * X) - b * X)
            = p.coeff 1 • (X * a0 ^ 1 - a0 ^ 1 * X) - (X * b - b * X) by
              rw [smul_sub]; abel, h1, hXb, smul_comm]
          norm_num
        · simp only [if_neg hk, sub_zero]
          rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h1, smul_comm])
      (by
        rw [Finset.sum_sub_distrib, ← Polynomial.aeval_eq_sum_range' (by omega), hp']
        rw [Finset.sum_ite_eq' , if_pos (by simp)]
        exact sub_self b)
      1 (by simp)
    simp only [if_true, pow_one] at hsum
    have hb2 : b = p.coeff 1 • a0 := (sub_eq_zero.mp hsum).symm
    rw [← hb, ← ha0, ← map_smul] at hb2
    have h3 := hρ hb2
    rw [Prod.smul_mk, Prod.mk.injEq] at h3
    rcases smul_eq_zero.mp h3.2.symm with h | h
    · rw [h, zero_smul] at h3
      exact OMA.e_ne_zero h3.1
    · exact OMA.e_ne_zero h

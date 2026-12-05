import OMAStatements.S_mo_163368

open Polynomial TensorProduct

namespace OMA.P_mo_163368
open OMA.S_mo_163368

/-- `E ψ (p ⊗ q) = ψ p • q`. -/
noncomputable def E (ψ : ℂ[X] →ₗ[ℂ] ℂ) : ℂ[X] ⊗[ℂ] ℂ[X] →ₗ[ℂ] ℂ[X] :=
  (TensorProduct.lid ℂ ℂ[X]).toLinearMap ∘ₗ TensorProduct.map ψ LinearMap.id

theorem comul_X_pow (n : ℕ) : comul (X ^ n) =
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k) • (((X : ℂ[X]) ^ k) ⊗ₜ[ℂ] ((X : ℂ[X]) ^ (n - k))) := by
  simp only [comul, AlgHom.toLinearMap_apply, map_pow, aeval_X]
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_mul_tmul, nsmul_eq_mul, mul_comm]
  simp

theorem E_map_comul (T : ℂ[X] →ₗ[ℂ] ℂ[X]) (ψ : ℂ[X] →ₗ[ℂ] ℂ) (n : ℕ) :
    E ψ (TensorProduct.map T LinearMap.id (comul (X ^ n))) =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℂ) * ψ (T (X ^ k))) • (X : ℂ[X]) ^ (n - k) := by
  rw [comul_X_pow]
  simp only [E, map_sum, map_nsmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul, Nat.cast_smul_eq_nsmul]

theorem counit_law (q : ℂ[X]) : E (lcoeff ℂ 0) (comul q) = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n c =>
    rw [← smul_X_eq_monomial, map_smul, map_smul]
    have h := E_map_comul LinearMap.id (lcoeff ℂ 0) n
    rw [TensorProduct.map_id] at h
    simp only [LinearMap.id_coe, id_eq] at h
    rw [h, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [coeff_X_pow, Ne.symm hk]
    · simp

theorem key (T : ℂ[X] →ₗ[ℂ] ℂ[X]) (h : IsCoidempotent T) : T = 0 ∨ T = LinearMap.id := by
  obtain ⟨h1, h2⟩ := h
  have hT : ∀ n : ℕ, T (X ^ n) = ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℂ) * coeff (T (X ^ k)) 0) • (X : ℂ[X]) ^ (n - k) := by
    intro n
    have e := congrArg (E (lcoeff ℂ 0)) (LinearMap.congr_fun h1 (X ^ n))
    simp only [LinearMap.comp_apply] at e
    rw [counit_law, E_map_comul] at e
    simpa using e.symm
  have h2' : ∀ p, T (T p) = T p := fun p => LinearMap.congr_fun h2 p
  have hrec : ∀ n : ℕ, coeff (T (X ^ n)) 0 = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * (coeff (T (X ^ k)) 0 * coeff (T (X ^ (n - k))) 0) := by
    intro n
    have e := congrArg (fun p => coeff (T p) 0) (hT n)
    simp only [h2'] at e
    rw [e]
    simp only [map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul, mul_assoc]
  have h0 := hrec 0
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
    one_mul, Nat.sub_self] at h0
  have hc : coeff (T (X ^ 0)) 0 = 0 ∨ coeff (T (X ^ 0)) 0 = 1 := by
    have : coeff (T (X ^ 0)) 0 * (coeff (T (X ^ 0)) 0 - 1) = 0 := by linear_combination -h0
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have ext_mono : ∀ S : ℂ[X] →ₗ[ℂ] ℂ[X], (∀ n : ℕ, T (X ^ n) = S (X ^ n)) → T = S := by
    intro S hS
    refine Polynomial.lhom_ext' fun n => LinearMap.ext_ring ?_
    simpa [← X_pow_eq_monomial] using hS n
  rcases hc with hc | hc
  · left
    have ha : ∀ n : ℕ, coeff (T (X ^ n)) 0 = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rw [hrec n]
        refine Finset.sum_eq_zero fun k hk => ?_
        rcases Nat.lt_or_ge k n with hkn | hkn
        · rw [ih k hkn]; simp
        · have : k = n := by have := Finset.mem_range.mp hk; omega
          subst this
          rw [Nat.sub_self, hc]; simp
    refine ext_mono 0 fun n => ?_
    rw [hT n]
    simp [ha]
  · right
    have ha : ∀ n : ℕ, coeff (T (X ^ (n + 1))) 0 = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        have e := hrec (n + 1)
        rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero] at e
        · simp only [hc, Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero,
            Nat.cast_one, one_mul, mul_one, zero_add] at e
          linear_combination -e
        · intro k hk
          rw [ih k (Finset.mem_range.mp hk)]; simp
    refine ext_mono LinearMap.id fun n => ?_
    rw [hT n, Finset.sum_range_succ', Finset.sum_eq_zero]
    · have hc' : coeff (T 1) 0 = 1 := by simpa using hc
      simp [hc']
    · intro k _
      rw [ha k]; simp

/-- Controls: the two trivial maps are coidempotents, so the definition is not vacuous. -/
theorem controls : IsCoidempotent 0 ∧ IsCoidempotent LinearMap.id := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [TensorProduct.map_zero_left, LinearMap.zero_comp, LinearMap.comp_zero]
  · rfl
  · rw [TensorProduct.map_id]; rfl
  · rfl

end OMA.P_mo_163368

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163368.main) := by
  rintro ⟨T, hT, h0, h1⟩
  rcases OMA.P_mo_163368.key T hT with h | h
  · exact h0 h
  · exact h1 h

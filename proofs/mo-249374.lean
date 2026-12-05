import OMAStatements.S_mo_249374
import Mathlib

namespace OMA.P_mo_249374

open OMA.S_mo_249374

lemma coeff_tpow_mul (n : ℤ) (g : R) (i : ℕ) (j : ℤ) :
    (tpow n * g).coeff (i, j) = g.coeff (i, j - n) := by
  unfold tpow
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := (i, j - n)), one_mul]
  rintro ⟨a, b⟩ _
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  omega

lemma coeff_xx_mul_succ (g : R) (i : ℕ) (j : ℤ) :
    (xx * g).coeff (i + 1, j) = g.coeff (i, j) := by
  unfold xx
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := (i, j)), one_mul]
  rintro ⟨a, b⟩ _
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  omega

lemma coeff_xx_mul_zero (g : R) (j : ℤ) : (xx * g).coeff (0, j) = 0 := by
  unfold xx
  apply AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne
  rintro ⟨a, b⟩
  simp only [Prod.mk_add_mk, ne_eq, Prod.mk.injEq]
  omega

/-- exponent map `x^a y^b ↦ x^(a+b) t^b`. -/
def κ0 (m : Fin 2 →₀ ℕ) : ℕ × ℤ := (m 0 + m 1, (m 1 : ℤ))

lemma pstar_monomial (u : Fin 2 →₀ ℕ) (a : ℂ) :
    pstar (MvPolynomial.monomial u a) = AddMonoidAlgebra.single (κ0 u) a := by
  rw [pstar, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  simp [xx, tpow, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_pow, κ0]

/-- exponent map of `P ↦ x · p^* P`: `x^a y^b ↦ x^(a+b+1) t^b`. -/
def κ (m : Fin 2 →₀ ℕ) : ℕ × ℤ := (m 0 + m 1 + 1, (m 1 : ℤ))

lemma κ_inj : Function.Injective κ := by
  intro m m' h
  simp only [κ, Prod.mk.injEq] at h
  ext i
  fin_cases i <;> simp <;> omega

lemma Ψ_eq (P : MvPolynomial (Fin 2) ℂ) : xx * pstar P = AddMonoidAlgebra.mapDomain κ P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [pstar_monomial, ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.mapDomain_single, xx,
      AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    simp only [κ0, κ, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  | add p q hp hq => rw [map_add, mul_add, hp, hq, AddMonoidAlgebra.mapDomain_add]

lemma range_κ_imp {i : ℕ} {j : ℤ} (h : (i, j) ∈ Set.range κ) : 0 ≤ j ∧ j < i := by
  obtain ⟨m, hm⟩ := h
  simp only [κ, Prod.mk.injEq] at hm
  omega

lemma mem_range_κ {i : ℕ} {j : ℤ} (h0 : 0 ≤ j) (h1 : j < i) : (i, j) ∈ Set.range κ := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  refine ⟨Finsupp.single 0 (i - 1 - k) + Finsupp.single 1 k, ?_⟩
  simp only [κ, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Prod.mk.injEq]
  simp
  omega

lemma coeff_Ψ_of_not_range (P : MvPolynomial (Fin 2) ℂ) (i : ℕ) (j : ℤ)
    (h : (i, j) ∉ Set.range κ) : (xx * pstar P).coeff (i, j) = 0 := by
  rw [Ψ_eq]
  exact Finsupp.mapDomain_of_notMem_range _ _ h

end OMA.P_mo_249374

open OMA.S_mo_249374 OMA.P_mo_249374 in
theorem OMA.solution : type_of% @OMA.S_mo_249374.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    classical
    let hp : R := AddMonoidAlgebra.ofCoeff (h.coeff.filter (fun p => 0 ≤ p.2))
    let hn : R := AddMonoidAlgebra.ofCoeff (h.coeff.filter (fun p => ¬ 0 ≤ p.2))
    refine ⟨-hp, ?_, tpow 1 * hn, ?_, ?_⟩
    · intro i j hj
      have : ¬ 0 ≤ j := by omega
      simp [hp, this]
    · intro i j hij
      rw [coeff_tpow_mul]
      simp only [hn, Finsupp.filter_apply]
      rw [if_neg (by omega)]
    · have e : tpow (-1) * tpow 1 = 1 := by
        simp [tpow, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
        rfl
      rw [← mul_assoc, e, one_mul, sub_neg_eq_add]
      ext p
      by_cases hp0 : 0 ≤ p.2 <;> simp [hn, hp, Finsupp.filter_apply, hp0]
  · intro P
    refine ⟨fun i j hj => coeff_Ψ_of_not_range P i j (fun hm => ?_), fun i j hij => ?_⟩
    · have := range_κ_imp hm
      omega
    · rw [coeff_tpow_mul]
      exact coeff_Ψ_of_not_range P i (j - 1) (fun hm => by have := range_κ_imp hm; omega)
  · rintro g ⟨hg1, hg2⟩
    have hsupp : ↑g.coeff.support ⊆ Set.range κ := by
      rintro ⟨i, j⟩ hp
      simp only [Finset.mem_coe, Finsupp.mem_support_iff] at hp
      apply mem_range_κ
      · by_contra hj
        exact hp (hg1 i j (by omega))
      · by_contra hj
        apply hp
        have := hg2 i (j + 1) (by omega)
        rwa [coeff_tpow_mul, add_sub_cancel_right] at this
    refine ⟨AddMonoidAlgebra.comapDomain κ κ_inj g, ?_, ?_⟩
    · show xx * pstar (AddMonoidAlgebra.comapDomain κ κ_inj g) = g
      rw [Ψ_eq]
      exact AddMonoidAlgebra.mapDomain_comapDomain hsupp κ_inj
    · intro Q hQ
      apply AddMonoidAlgebra.mapDomain_injective (R := ℂ) κ_inj
      rw [← Ψ_eq, hQ, AddMonoidAlgebra.mapDomain_comapDomain hsupp κ_inj]
  · intro P Q
    rw [map_mul]
    ring
  · intro P
    have hs : sigma.comp pstar = pstar.comp (MvPolynomial.aeval (fun i => -MvPolynomial.X i)) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [sigma, pstar, xx, tpow, AddMonoidAlgebra.single_mul_single]
    have hx : sigma xx = -xx := by simp [sigma, xx]
    rw [map_mul, hx, rho1, map_neg, ← AlgHom.comp_apply, hs, AlgHom.comp_apply]
    ring


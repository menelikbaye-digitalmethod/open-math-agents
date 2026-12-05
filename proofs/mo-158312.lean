import OMAStatements.S_mo_158312

namespace OMA.P_mo_158312

open MvPolynomial

noncomputable def xy (k : Type*) [CommRing k] : MvPolynomial (Fin 2) k := X 0 * X 1

noncomputable def Ixy (k : Type*) [CommRing k] : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {xy k}

lemma xy_pow_eq {k : Type*} [CommRing k] (n : ℕ) :
    (xy k) ^ n = monomial (Finsupp.single 0 n + Finsupp.single 1 n) (1 : k) := by
  rw [xy, mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]

lemma coeff_mul_xy_pow {k : Type*} [CommRing k] (n : ℕ) (q : MvPolynomial (Fin 2) k)
    {m : Fin 2 →₀ ℕ} (hm : min (m 0) (m 1) < n) :
    coeff m ((xy k) ^ n * q) = 0 := by
  rw [xy_pow_eq, coeff_mul]
  refine Finset.sum_eq_zero fun uv huv => ?_
  have huv_add : uv.1 + uv.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  rw [coeff_monomial]
  split_ifs with h
  · exfalso
    have h0 : n ≤ m 0 := by rw [← huv_add, ← h]; simp
    have h1 : n ≤ m 1 := by rw [← huv_add, ← h]; simp
    omega
  · simp

lemma mem_Ixy_pow_iff {k : Type*} [CommRing k] (n : ℕ) (p : MvPolynomial (Fin 2) k) :
    p ∈ Ixy k ^ n ↔ ∀ m : Fin 2 →₀ ℕ, min (m 0) (m 1) < n → coeff m p = 0 := by
  rw [Ixy, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, rfl⟩ m hm
    exact coeff_mul_xy_pow n q hm
  · intro hp
    let d := Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) n
    refine ⟨∑ m ∈ p.support, monomial (m - d) (coeff m p), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmin : n ≤ min (m 0) (m 1) := by
      by_contra hlt
      exact (mem_support_iff.mp hm) (hp m (not_le.mp hlt))
    have hd : d ≤ m := by
      intro i
      fin_cases i <;> simp [d] <;> omega
    rw [xy_pow_eq, monomial_mul, one_mul, add_tsub_cancel_of_le hd]

lemma coeff_eq_of_mk_eq {k : Type*} [CommRing k] {n : ℕ} {p q : MvPolynomial (Fin 2) k}
    (h : Ideal.Quotient.mk (Ixy k ^ n) p = Ideal.Quotient.mk (Ixy k ^ n) q)
    {m : Fin 2 →₀ ℕ} (hm : min (m 0) (m 1) < n) :
    coeff m p = coeff m q := by
  have hsub : p - q ∈ Ixy k ^ n := Ideal.Quotient.eq.mp h
  have hc := (mem_Ixy_pow_iff n (p - q)).mp hsub m hm
  rw [coeff_sub, sub_eq_zero] at hc
  exact hc

noncomputable def rep {k : Type*} [CommRing k]
    (a : AdicCompletion (Ixy k) (MvPolynomial (Fin 2) k)) (n : ℕ) : MvPolynomial (Fin 2) k :=
  Quotient.out (AdicCompletion.evalₐ (Ixy k) n a)

lemma mk_rep {k : Type*} [CommRing k]
    (a : AdicCompletion (Ixy k) (MvPolynomial (Fin 2) k)) (n : ℕ) :
    Ideal.Quotient.mk (Ixy k ^ n) (rep a n) = AdicCompletion.evalₐ (Ixy k) n a :=
  Quotient.out_eq (AdicCompletion.evalₐ (Ixy k) n a)

lemma mk_rep_le {k : Type*} [CommRing k]
    (a : AdicCompletion (Ixy k) (MvPolynomial (Fin 2) k)) {m n : ℕ} (hmn : m ≤ n) :
    Ideal.Quotient.mk (Ixy k ^ m) (rep a n) = AdicCompletion.evalₐ (Ixy k) m a := by
  have hpow : Ixy k ^ n ≤ Ixy k ^ m := Ideal.pow_le_pow_right hmn
  have hfac : Ideal.Quotient.factor hpow (AdicCompletion.evalₐ (Ixy k) n a) =
      AdicCompletion.evalₐ (Ixy k) m a := by
    have htr := a.property hmn
    have hm_eq : (Ixy k ^ m • ⊤ : Ideal (MvPolynomial (Fin 2) k)) = Ixy k ^ m := by ext x; simp
    have hn_eq : (Ixy k ^ n • ⊤ : Ideal (MvPolynomial (Fin 2) k)) = Ixy k ^ n := by ext x; simp
    apply (Ideal.quotientEquivAlgOfEq (MvPolynomial (Fin 2) k) hm_eq).symm.injective
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a.val n)
    have hL : (Ideal.quotientEquivAlgOfEq (MvPolynomial (Fin 2) k) hm_eq).symm
        (Ideal.Quotient.factor hpow (AdicCompletion.evalₐ (Ixy k) n a)) =
        Ideal.Quotient.mk (Ixy k ^ m • ⊤) r := by
      have hval : AdicCompletion.eval (Ixy k) (MvPolynomial (Fin 2) k) n a = a.val n := rfl
      simp only [AdicCompletion.evalₐ, AlgHom.coe_comp, Function.comp_apply]
      change (Ideal.quotientEquivAlgOfEq (MvPolynomial (Fin 2) k) hm_eq).symm
        (Ideal.Quotient.factor hpow
          (Ideal.quotientEquivAlgOfEq (MvPolynomial (Fin 2) k) hn_eq (a.val n))) = _
      rw [← hr]
      rfl
    have hR : (Ideal.quotientEquivAlgOfEq (MvPolynomial (Fin 2) k) hm_eq).symm
        (AdicCompletion.evalₐ (Ixy k) m a) = a.val m := by
      simp only [AdicCompletion.evalₐ, AlgHom.coe_comp, Function.comp_apply]
      exact (Ideal.quotientEquivAlgOfEq (MvPolynomial (Fin 2) k) hm_eq).symm_apply_apply _
    rw [hL, hR, ← htr, ← hr]
    rfl
  rw [← hfac, ← mk_rep a n]
  rfl

noncomputable def toPS {k : Type*} [CommRing k]
    (a : AdicCompletion (Ixy k) (MvPolynomial (Fin 2) k)) : MvPowerSeries (Fin 2) k :=
  fun m => coeff m (rep a (min (m 0) (m 1) + 1))

lemma coeff_toPS {k : Type*} [CommRing k]
    (a : AdicCompletion (Ixy k) (MvPolynomial (Fin 2) k)) (m : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff m (toPS a) = coeff m (rep a (min (m 0) (m 1) + 1)) :=
  rfl

noncomputable def embedPowerSeries (k : Type*) [CommRing k] :
    AdicCompletion (Ixy k) (MvPolynomial (Fin 2) k) →+* MvPowerSeries (Fin 2) k where
  toFun := toPS
  map_one' := by
    ext m
    set n := min (m 0) (m 1) + 1
    rw [coeff_toPS, MvPowerSeries.coeff_one]
    have hmk : Ideal.Quotient.mk (Ixy k ^ n) (rep 1 n) = Ideal.Quotient.mk (Ixy k ^ n) 1 := by
      rw [mk_rep, _root_.map_one]; rfl
    rw [coeff_eq_of_mk_eq hmk (Nat.lt_succ_self _), coeff_one]
    simp [eq_comm]
  map_mul' a b := by
    ext m
    rw [coeff_toPS, MvPowerSeries.coeff_mul]
    set n := min (m 0) (m 1) + 1
    have hmk : Ideal.Quotient.mk (Ixy k ^ n) (rep (a * b) n) =
        Ideal.Quotient.mk (Ixy k ^ n) (rep a n * rep b n) := by
      rw [mk_rep, map_mul, ← mk_rep a n, ← mk_rep b n, map_mul]
    rw [coeff_eq_of_mk_eq hmk (Nat.lt_succ_self _), coeff_mul]
    refine Finset.sum_congr rfl fun uv huv => ?_
    have huv_add : uv.1 + uv.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    have hu_le : min (uv.1 0) (uv.1 1) + 1 ≤ n := by
      have h0 : uv.1 0 ≤ m 0 := by rw [← huv_add]; simp
      have h1 : uv.1 1 ≤ m 1 := by rw [← huv_add]; simp
      omega
    have hv_le : min (uv.2 0) (uv.2 1) + 1 ≤ n := by
      have h0 : uv.2 0 ≤ m 0 := by rw [← huv_add]; simp
      have h1 : uv.2 1 ≤ m 1 := by rw [← huv_add]; simp
      omega
    have hau : Ideal.Quotient.mk (Ixy k ^ (min (uv.1 0) (uv.1 1) + 1)) (rep a n) =
        Ideal.Quotient.mk _ (rep a (min (uv.1 0) (uv.1 1) + 1)) := by
      rw [mk_rep_le a hu_le, mk_rep]
    have hbv : Ideal.Quotient.mk (Ixy k ^ (min (uv.2 0) (uv.2 1) + 1)) (rep b n) =
        Ideal.Quotient.mk _ (rep b (min (uv.2 0) (uv.2 1) + 1)) := by
      rw [mk_rep_le b hv_le, mk_rep]
    rw [coeff_eq_of_mk_eq hau (Nat.lt_succ_self _), coeff_eq_of_mk_eq hbv (Nat.lt_succ_self _),
      coeff_toPS, coeff_toPS]
  map_zero' := by
    ext m
    set n := min (m 0) (m 1) + 1
    change coeff m (rep 0 n) = 0
    have hmk : Ideal.Quotient.mk (Ixy k ^ n) (rep 0 n) = Ideal.Quotient.mk (Ixy k ^ n) 0 := by
      rw [mk_rep, _root_.map_zero]; rfl
    rw [coeff_eq_of_mk_eq hmk (Nat.lt_succ_self _), coeff_zero]
  map_add' a b := by
    ext m
    rw [map_add, coeff_toPS, coeff_toPS, coeff_toPS]
    have hmk : Ideal.Quotient.mk (Ixy k ^ (min (m 0) (m 1) + 1)) (rep (a + b) (min (m 0) (m 1) + 1)) =
        Ideal.Quotient.mk _ (rep a (min (m 0) (m 1) + 1) + rep b (min (m 0) (m 1) + 1)) := by
      rw [mk_rep, map_add, ← mk_rep a _, ← mk_rep b _, map_add]
    rw [coeff_eq_of_mk_eq hmk (Nat.lt_succ_self _), coeff_add]

lemma embedPowerSeries_injective (k : Type*) [CommRing k] :
    Function.Injective (embedPowerSeries k) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [map_zero, ← mk_rep a n, Ideal.Quotient.eq_zero_iff_mem, mem_Ixy_pow_iff]
  intro m hm
  have hle : min (m 0) (m 1) + 1 ≤ n := by omega
  have hmk : Ideal.Quotient.mk (Ixy k ^ (min (m 0) (m 1) + 1)) (rep a n) =
      Ideal.Quotient.mk _ (rep a (min (m 0) (m 1) + 1)) := by
    rw [mk_rep_le a hle, mk_rep]
  rw [coeff_eq_of_mk_eq hmk (Nat.lt_succ_self _)]
  exact congrArg (fun f => MvPowerSeries.coeff m f) ha

end OMA.P_mo_158312

theorem OMA.solution : type_of% @OMA.S_mo_158312.main := by
  intro k _ _
  have : IsDomain (MvPowerSeries (Fin 2) k) := NoZeroDivisors.to_isDomain _
  exact (OMA.P_mo_158312.embedPowerSeries_injective k).isDomain (OMA.P_mo_158312.embedPowerSeries k)

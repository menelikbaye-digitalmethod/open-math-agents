import OMAStatements.S_mo_235100
import Mathlib

namespace OMA.P_mo_235100

open OMA.S_mo_235100 IsDedekindDomain Polynomial

private noncomputable def idealX : HeightOneSpectrum (Polynomial (ZMod 2)) where
  asIdeal := Ideal.span {Polynomial.X}
  isPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  ne_bot := by simp [Polynomial.X_ne_zero]

private noncomputable def mkMonic (k : ℕ) (c : Fin k → ZMod 2) : Polynomial (ZMod 2) :=
  Polynomial.X ^ k + ∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

private theorem mkMonic_coeff_lt (k : ℕ) (c : Fin k → ZMod 2) {m : ℕ} (hm : m < k) :
    (mkMonic k c).coeff m = c ⟨m, hm⟩ := by
  unfold mkMonic
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ j : Fin k, (Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).coeff m =
      if j = ⟨m, hm⟩ then c j else 0 := by
    intro j
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : (j : ℕ) = m
    · have hj : j = ⟨m, hm⟩ := Fin.ext h
      subst hj
      simp
    · have hj : j ≠ ⟨m, hm⟩ := fun he => h (congrArg Fin.val he)
      have hm' : m ≠ (j : ℕ) := fun he => h he.symm
      simp [hj, hm']
  simp_rw [hterm]
  simp

private theorem mkMonic_coeff_eq (k : ℕ) (c : Fin k → ZMod 2) :
    (mkMonic k c).coeff k = 1 := by
  unfold mkMonic
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_pos rfl, Polynomial.finsetSum_coeff]
  have hzero : ∑ j : Fin k, (Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).coeff k = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  rw [hzero, add_zero]

private theorem mkMonic_coeff_gt (k : ℕ) (c : Fin k → ZMod 2) {m : ℕ} (hm : k < m) :
    (mkMonic k c).coeff m = 0 := by
  unfold mkMonic
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

private theorem mkMonic_natDegree (k : ℕ) (c : Fin k → ZMod 2) :
    (mkMonic k c).natDegree = k := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    exact mkMonic_coeff_gt k c hm
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [mkMonic_coeff_eq]; exact one_ne_zero)

private theorem mkMonic_monic (k : ℕ) (c : Fin k → ZMod 2) : (mkMonic k c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, mkMonic_natDegree, mkMonic_coeff_eq]

private noncomputable def eMonic (k : ℕ) :
    (Fin k → ZMod 2) ≃ {h : Polynomial (ZMod 2) // h.Monic ∧ h.natDegree = k} where
  toFun c := ⟨mkMonic k c, mkMonic_monic k c, mkMonic_natDegree k c⟩
  invFun h j := h.1.coeff j
  left_inv c := by
    funext j
    exact mkMonic_coeff_lt k c j.2
  right_inv h := by
    apply Subtype.ext
    ext m
    rcases lt_trichotomy m k with hm | rfl | hm
    · exact mkMonic_coeff_lt k _ hm
    · rw [mkMonic_coeff_eq]
      have hlead : h.1.coeff h.1.natDegree = 1 := h.2.1
      rw [h.2.2] at hlead
      exact hlead.symm
    · rw [mkMonic_coeff_gt k _ hm]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [h.2.2]; exact hm)).symm

private theorem carlitzD_eq_prod (k : ℕ) :
    carlitzD (ZMod 2) k = ∏ c : Fin k → ZMod 2, mkMonic k c := by
  unfold carlitzD
  have : Fintype {h : Polynomial (ZMod 2) // h.Monic ∧ h.natDegree = k} :=
    Fintype.ofEquiv (Fin k → ZMod 2) (eMonic k)
  rw [finprod_eq_prod_of_fintype]
  exact (Fintype.prod_equiv (eMonic k) _ _ (fun _ => rfl)).symm

private theorem mkMonic_cons_zero (k : ℕ) (c : Fin k → ZMod 2) :
    mkMonic (k + 1) (Fin.cons 0 c) = Polynomial.X * mkMonic k c := by
  ext m
  cases m with
  | zero =>
    rw [mkMonic_coeff_lt (k + 1) (Fin.cons 0 c) (Nat.zero_lt_succ k)]
    simp
  | succ m =>
    rw [Polynomial.coeff_X_mul]
    rcases lt_trichotomy m k with hm | rfl | hm
    · rw [mkMonic_coeff_lt (k + 1) (Fin.cons 0 c) (Nat.succ_lt_succ hm),
        mkMonic_coeff_lt k c hm]
      rfl
    · rw [mkMonic_coeff_eq (m + 1), mkMonic_coeff_eq m]
    · rw [mkMonic_coeff_gt (k + 1) (Fin.cons 0 c) (Nat.succ_lt_succ hm),
        mkMonic_coeff_gt k c hm]

private theorem intValuation_of_coeff_zero_ne_zero {h : Polynomial (ZMod 2)}
    (h0 : h.coeff 0 ≠ 0) : idealX.intValuation h = 1 := by
  apply le_antisymm (idealX.intValuation_le_one h)
  by_contra hlt
  push Not at hlt
  have hdvd : idealX.asIdeal ∣ Ideal.span {h} :=
    (idealX.intValuation_lt_one_iff_dvd h).mp hlt
  have hmem : h ∈ Ideal.span {Polynomial.X} :=
    (Ideal.span_singleton_le_iff_mem _).mp (Ideal.le_of_dvd hdvd)
  rcases Ideal.mem_span_singleton.mp hmem with ⟨q, rfl⟩
  exact h0 (by simp)

private theorem intValuation_X :
    idealX.intValuation (Polynomial.X : Polynomial (ZMod 2)) = WithZero.exp (-1 : ℤ) :=
  idealX.intValuation_singleton Polynomial.X_ne_zero rfl

private theorem intValuation_carlitzD (k : ℕ) :
    idealX.intValuation (carlitzD (ZMod 2) k) = WithZero.exp (-((2 ^ k - 1 : ℕ) : ℤ)) := by
  induction k with
  | zero =>
    rw [carlitzD_eq_prod]
    have h0 : (∏ c : Fin 0 → ZMod 2, mkMonic 0 c) = 1 := by
      have : ∀ c : Fin 0 → ZMod 2, mkMonic 0 c = 1 := fun c => by
        simp [mkMonic]
      simp [this]
    rw [h0, map_one]
    simp
  | succ k ih =>
    rw [carlitzD_eq_prod]
    have hprod : (∏ c : Fin (k + 1) → ZMod 2, mkMonic (k + 1) c) =
        (∏ c : Fin k → ZMod 2, mkMonic (k + 1) (Fin.cons 0 c)) *
          (∏ c : Fin k → ZMod 2, mkMonic (k + 1) (Fin.cons 1 c)) := by
      rw [← Fintype.prod_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => ZMod 2))
        (fun p : ZMod 2 × (Fin k → ZMod 2) => mkMonic (k + 1) (Fin.cons p.1 p.2))
        (fun c => mkMonic (k + 1) c) (fun _ => rfl)]
      rw [Fintype.prod_prod_type]
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.prod_pair (by decide : (0 : ZMod 2) ≠ 1)]
    rw [hprod, map_mul, map_prod, map_prod]
    have h1 : (∏ c : Fin k → ZMod 2, idealX.intValuation (mkMonic (k + 1) (Fin.cons 1 c))) = 1 := by
      refine Finset.prod_eq_one fun c _ => ?_
      apply intValuation_of_coeff_zero_ne_zero
      rw [mkMonic_coeff_lt (k + 1) (Fin.cons 1 c) (Nat.zero_lt_succ k)]
      simp
    rw [h1, mul_one]
    have h0 : (∏ c : Fin k → ZMod 2, idealX.intValuation (mkMonic (k + 1) (Fin.cons 0 c))) =
        (idealX.intValuation Polynomial.X) ^ (2 ^ k) * idealX.intValuation (carlitzD (ZMod 2) k) := by
      simp_rw [mkMonic_cons_zero, map_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [carlitzD_eq_prod, map_prod]
    rw [h0, intValuation_X, ih, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 1
    have hge1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hge2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have h2 : (2 ^ (k + 1) : ℤ) = 2 * (2 ^ k : ℤ) := by ring
    zify [hge1, hge2]
    simp only [nsmul_eq_mul]
    push_cast
    linarith

private theorem digits_two_pow (k : ℕ) :
    Nat.digits 2 (2 ^ k) = List.replicate k 0 ++ [1] := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.digits_def' (by norm_num) (by positivity : 0 < 2 ^ (k + 1))]
    have hmod : 2 ^ (k + 1) % 2 = 0 := by
      rw [pow_succ]; omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [pow_succ]; omega
    rw [hmod, hdiv, ih]
    rfl

private theorem carlitzFactorial_two_pow (k : ℕ) :
    carlitzFactorial (ZMod 2) (2 ^ k) = carlitzD (ZMod 2) k := by
  unfold carlitzFactorial
  dsimp only
  rw [ZMod.card, digits_two_pow]
  have hlen : (List.replicate k 0 ++ [1]).length = k + 1 := by simp
  rw [hlen, Finset.prod_range_succ]
  have hprev : (∏ i ∈ Finset.range k,
      (carlitzD (ZMod 2) i) ^ ((List.replicate k 0 ++ [1]).getD i 0)) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hget : (List.replicate k 0 ++ [1]).getD i 0 = 0 := by
      rw [List.getD_append _ _ _ _ (by simp [hi])]
      simp [hi]
    rw [hget, pow_zero]
  have hlast : (List.replicate k 0 ++ [1]).getD k 0 = 1 := by
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  rw [hprev, one_mul, hlast, pow_one]

theorem main_disproof : ¬ (type_of% @OMA.S_mo_235100.main) := by
  intro hmain
  let K := idealX.adicCompletion (RatFunc (ZMod 2))
  let xK : K := algebraMap (Polynomial (ZMod 2)) K Polynomial.X
  let z : K := xK⁻¹
  have hsum := hmain (ZMod 2) idealX z
  have htend := hsum.tendsto_atTop_zero
  have hnhds : {y : K | Valued.v y < (1 : WithZero (Multiplicative ℤ))} ∈ nhds (0 : K) := by
    rw [Valued.mem_nhds_zero]
    refine ⟨1, fun y hy => ?_⟩
    simpa [Valuation.restrict_lt_one_iff] using hy
  have hev := htend.eventually hnhds
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  have hle : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
  have hlt : Valued.v (algebraMap (Polynomial (ZMod 2)) K (carlitzFactorial (ZMod 2) (2 ^ N)) *
      z ^ (2 ^ N)) < (1 : WithZero (Multiplicative ℤ)) := hN (2 ^ N) hle
  have hval : Valued.v (algebraMap (Polynomial (ZMod 2)) K (carlitzFactorial (ZMod 2) (2 ^ N)) *
      z ^ (2 ^ N)) = WithZero.exp (1 : ℤ) := by
    rw [carlitzFactorial_two_pow, map_mul, map_pow]
    have hvD : Valued.v (algebraMap (Polynomial (ZMod 2)) K (carlitzD (ZMod 2) N)) =
        WithZero.exp (-((2 ^ N - 1 : ℕ) : ℤ)) := by
      rw [idealX.valuedAdicCompletion_eq_valuation, idealX.valuation_of_algebraMap,
        intValuation_carlitzD]
    have hvX : Valued.v xK = WithZero.exp (-1 : ℤ) := by
      dsimp [xK]
      rw [idealX.valuedAdicCompletion_eq_valuation, idealX.valuation_of_algebraMap, intValuation_X]
      exact WithZero.exp_neg 1
    have hvz : Valued.v z = WithZero.exp (1 : ℤ) := by
      dsimp [z]
      rw [map_inv₀, hvX, ← WithZero.exp_neg, neg_neg]
    rw [hvD, hvz, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 1
    have hge : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    zify [hge]
    simp
  rw [hval, ← WithZero.exp_zero] at hlt
  have h10 : (1 : ℤ) < 0 := WithZero.exp_lt_exp.mp hlt
  omega

end OMA.P_mo_235100

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235100.main) := OMA.P_mo_235100.main_disproof

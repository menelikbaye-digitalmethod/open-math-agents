import OMAStatements.S_mo_404727

/-!
Proof of MathOverflow 404727:
Explicit closed form and uniqueness for the integer coefficients of `(1 - ζ_p) ^ n`
expanded in the integral basis `1, ζ_p, ..., ζ_p ^ (p - 2)`.
-/

namespace OMA.P_mo_404727

private lemma lin_indep_roots {K : Type} [Field K] [CharZero K] {p : ℕ}
    (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (d : ℕ → ℤ)
    (hsum : ∑ i ∈ Finset.range (p - 1), (d i : K) * ζ ^ i = 0) :
    ∀ i < p - 1, d i = 0 := by
  let P : Polynomial ℚ :=
    ∑ i ∈ Finset.range (p - 1), Polynomial.C (d i : ℚ) * Polynomial.X ^ i
  have hP_aeval : Polynomial.aeval ζ P = 0 := by
    simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_ratCast, Rat.cast_intCast]
    exact hsum
  have hcyc_aeval : Polynomial.aeval ζ (Polynomial.cyclotomic p ℚ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic hp.pos
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic p ℚ :=
    (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hp.pos)
      hcyc_aeval (Polynomial.cyclotomic.monic p ℚ)).symm
  have hdvd : Polynomial.cyclotomic p ℚ ∣ P := by
    rw [← hmin]
    exact minpoly.dvd ℚ ζ hP_aeval
  have hP_zero : P = 0 := by
    by_contra hne
    have hdeg_le : (Polynomial.cyclotomic p ℚ).natDegree ≤ P.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hne
    have hcyc_deg : (Polynomial.cyclotomic p ℚ).natDegree = p - 1 := by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
    have hP_deg : P.natDegree ≤ p - 2 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
      intro i hi
      have hi_lt : i < p - 1 := Finset.mem_range.mp hi
      have hi_le : i ≤ p - 2 := by omega
      exact (Polynomial.natDegree_C_mul_X_pow_le (d i : ℚ) i).trans hi_le
    have hp2 : 2 ≤ p := hp.two_le
    omega
  intro i hi
  have hcoeff : P.coeff i = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  have hci : P.coeff i = (d i : ℚ) := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji.symm]
    · intro hi_not
      exact absurd (Finset.mem_range.mpr hi) hi_not
  rw [hci, Int.cast_eq_zero] at hcoeff
  exact hcoeff

end OMA.P_mo_404727

open OMA.P_mo_404727 in
theorem OMA.solution : type_of% @OMA.S_mo_404727.main := by
  intro K _ _ p hp ζ hζ n
  dsimp only
  set S : ℕ → ℤ := fun r =>
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % p = r),
      (-1 : ℤ) ^ k * (Nat.choose n k : ℤ)
  have hp_pos : 0 < p := hp.pos
  have hp_one_lt : 1 < p := hp.one_lt
  have hbin : (1 - ζ) ^ n =
      ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ) : K) * ζ ^ k := by
    rw [sub_eq_add_neg, add_comm 1 (-ζ), add_pow (-ζ) 1 n]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [one_pow, mul_one, neg_pow]
    push_cast
    ring
  have hmod : (1 - ζ) ^ n = ∑ r ∈ Finset.range p, (S r : K) * ζ ^ r := by
    rw [hbin]
    have hfib : (∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ) : K) * ζ ^ k) =
        ∑ r ∈ Finset.range p, ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % p = r),
          ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ) : K) * ζ ^ k := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hp_pos)) _
    rw [hfib]
    refine Finset.sum_congr rfl ?_
    intro r _
    have hinner :
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % p = r),
          ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ) : K) * ζ ^ k) =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % p = r),
          ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ) : K) * ζ ^ r := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hkmod : k % p = r := (Finset.mem_filter.mp hk).2
      have hzk : ζ ^ k = ζ ^ r := by
        conv_lhs => rw [← Nat.div_add_mod k p]
        rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hkmod]
      rw [hzk]
    rw [hinner, ← Finset.sum_mul]
    simp only [S]
    push_cast
    rfl
  have hpm1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have hgeom : ∑ i ∈ Finset.range (p - 1), ζ ^ i + ζ ^ (p - 1) = 0 := by
    have h0 := hζ.geom_sum_eq_zero hp_one_lt
    conv_lhs at h0 => rw [← hpm1, Finset.sum_range_succ]
    exact h0
  have hpow_pm1 : ζ ^ (p - 1) = - ∑ i ∈ Finset.range (p - 1), ζ ^ i :=
    eq_neg_of_add_eq_zero_right hgeom
  have hexp : (1 - ζ) ^ n =
      ∑ i ∈ Finset.range (p - 1), ((S i - S (p - 1) : ℤ) : K) * ζ ^ i := by
    rw [hmod]
    conv_lhs => rw [← hpm1, Finset.sum_range_succ]
    rw [hpow_pm1, mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    push_cast
    ring
  refine ⟨hexp, ?_⟩
  intro c hc i hi
  have hdiff : ∑ j ∈ Finset.range (p - 1), ((c j - (S j - S (p - 1)) : ℤ) : K) * ζ ^ j = 0 := by
    have hsub : ∑ j ∈ Finset.range (p - 1), (c j : K) * ζ ^ j -
        ∑ j ∈ Finset.range (p - 1), ((S j - S (p - 1) : ℤ) : K) * ζ ^ j = 0 := by
      rw [← hc, ← hexp, sub_self]
    rw [← Finset.sum_sub_distrib] at hsub
    convert hsub using 2 with j _
    push_cast
    ring
  exact sub_eq_zero.mp (lin_indep_roots hp hζ (fun j => c j - (S j - S (p - 1))) hdiff i hi)

import OMAStatements.S_oeis_a335379

namespace Part1Discr

open Polynomial
open OMA.S_oeis_a335379

noncomputable def M_Z (n k : ℕ) : ℤ[X] := X ^ k * (X + 1) ^ (n - k) + 1
noncomputable def P7_Z (n k : ℕ) : ℤ[X] := ∑ i ∈ Finset.range 7, (M_Z n k) ^ i

private lemma monic_deg_M_gen {R : Type*} [CommRing R] [Nontrivial R] {n k : ℕ}
    (hn : 2 ≤ n) (hkn : k ≤ n) :
    (X ^ k * (X + 1 : R[X]) ^ (n - k) + 1).Monic ∧
      (X ^ k * (X + 1 : R[X]) ^ (n - k) + 1).natDegree = n := by
  have hp : ((X + 1 : R[X]) ^ (n - k)).Monic := by
    simpa only [show (1 : R[X]) = C 1 from rfl] using (monic_X_add_C (1 : R)).pow (n - k)
  have h1 : ((X ^ k : R[X]) * (X + 1) ^ (n - k)).Monic := (monic_X_pow k).mul hp
  have h2 : ((X ^ k : R[X]) * (X + 1) ^ (n - k)).natDegree = n := by
    rw [(monic_X_pow k).natDegree_mul hp, natDegree_X_pow,
      show (X + 1 : R[X]) = X + C 1 by simp only [map_one],
      natDegree_pow_X_add_C, Nat.add_sub_of_le hkn]
  have hlt : (1 : R[X]).degree < ((X ^ k : R[X]) * (X + 1) ^ (n - k)).degree := by
    rw [degree_one, degree_eq_natDegree h1.ne_zero, h2]
    exact Nat.cast_pos.mpr (by omega)
  exact ⟨h1.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, h2]⟩

private lemma monic_deg_phi7_gen {R : Type*} [CommRing R] [Nontrivial R] {P : R[X]}
    (hPm : P.Monic) (hPd : 0 < P.natDegree) :
    (∑ i ∈ Finset.range 7, P ^ i).Monic ∧
      (∑ i ∈ Finset.range 7, P ^ i).natDegree = 6 * P.natDegree := by
  have hbound : ∀ m, (∑ i ∈ Finset.range m, P ^ i).natDegree ≤ (m - 1) * P.natDegree := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact ih.trans (Nat.mul_le_mul_right _ (by omega))
      · rw [hPm.natDegree_pow m]
        simp
  rw [Finset.sum_range_succ]
  have h6m : (P ^ 6).Monic := hPm.pow 6
  have h6d : (P ^ 6).natDegree = 6 * P.natDegree := hPm.natDegree_pow 6
  have hsum_deg : (∑ i ∈ Finset.range 6, P ^ i).natDegree < (P ^ 6).natDegree := by
    refine (hbound 6).trans_lt ?_
    rw [h6d]
    omega
  have hlt : (∑ i ∈ Finset.range 6, P ^ i).degree < (P ^ 6).degree := by
    by_cases hs : ∑ i ∈ Finset.range 6, P ^ i = 0
    · rw [hs, degree_zero, degree_eq_natDegree h6m.ne_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hs, degree_eq_natDegree h6m.ne_zero]
      exact Nat.cast_lt.mpr hsum_deg
  exact ⟨h6m.add_of_right hlt, by rw [natDegree_add_eq_right_of_natDegree_lt hsum_deg, h6d]⟩

lemma phi7_M_monic_deg {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (phi7 (M n k)).Monic ∧ (phi7 (M n k)).natDegree = 6 * n := by
  have h1n : 1 ≤ n := le_trans hk1 (le_trans hkn (Nat.sub_le n 1))
  have hM : (M n k).Monic ∧ (M n k).natDegree = n := monic_deg_M_gen (R := ZMod 2) hn (by omega)
  have hP := monic_deg_phi7_gen hM.1 (by rw [hM.2]; exact h1n)
  rw [hM.2] at hP
  exact hP

lemma P7_Z_monic_deg_map {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (P7_Z n k).Monic ∧ (P7_Z n k).natDegree = 6 * n ∧
      (P7_Z n k).map (Int.castRingHom (ZMod 2)) = phi7 (M n k) := by
  have h1n : 1 ≤ n := le_trans hk1 (le_trans hkn (Nat.sub_le n 1))
  have hM : (M_Z n k).Monic ∧ (M_Z n k).natDegree = n := monic_deg_M_gen (R := ℤ) hn (by omega)
  have hP := monic_deg_phi7_gen hM.1 (by rw [hM.2]; exact h1n)
  rw [hM.2] at hP
  refine ⟨hP.1, hP.2, ?_⟩
  simp only [P7_Z, M_Z, phi7, M, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_mul, map_X, Polynomial.map_one]

private lemma isCoprime_X_sub_C_of_eval_one {f : (ZMod 2)[X]} {a : ZMod 2}
    (hf : f.eval a = 1) : IsCoprime f (X - C a) := by
  have hdvd : X - C a ∣ f - 1 := dvd_iff_isRoot.mpr (by simp [IsRoot, hf])
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨1, -q, ?_⟩
  calc 1 * f + -q * (X - C a) = f - (X - C a) * q := by ring
    _ = f - (f - 1) := by rw [← hq]
    _ = 1 := by ring

private lemma zmod2_natCast_odd {m : ℕ} (hm : Odd m) : (m : ZMod 2) = 1 := by
  obtain ⟨r, rfl⟩ := hm
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, show (2 : ZMod 2) = 0 from rfl,
    zero_mul, zero_add, Nat.cast_one]

lemma phi7_M_separable {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hirr : Irreducible (M n k)) : (phi7 (M n k)).Separable := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    calc (2 : (ZMod 2)[X]) = C (2 : ZMod 2) := by simp only [map_ofNat]
      _ = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hpar : ¬ (Even k ∧ Even (n - k)) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let Q : (ZMod 2)[X] := X ^ a * (X + 1) ^ b + 1
    have hQ : M n k = Q * Q := by
      have hQ2 : Q * Q = (X ^ a * (X + 1) ^ b) ^ 2 + 1 := by
        dsimp [Q]
        calc (X ^ a * (X + 1) ^ b + 1) * (X ^ a * (X + 1) ^ b + 1)
            = (X ^ a * (X + 1) ^ b) ^ 2 + 2 * (X ^ a * (X + 1) ^ b) + 1 := by ring
          _ = (X ^ a * (X + 1) ^ b) ^ 2 + 1 := by rw [h2, zero_mul, add_zero]
      rw [hQ2, mul_pow, ← pow_mul, ← pow_mul]
      dsimp [M]
      rw [hb, ha, ← mul_two a, ← mul_two b]
    have hQm : Q.Monic ∧ Q.natDegree = a + b := by
      have hp : ((X + 1 : (ZMod 2)[X]) ^ b).Monic := by
        simpa only [show (1 : (ZMod 2)[X]) = C 1 from rfl] using (monic_X_add_C (1 : ZMod 2)).pow b
      have h1 : (X ^ a * (X + 1 : (ZMod 2)[X]) ^ b).Monic := (monic_X_pow a).mul hp
      have h2' : (X ^ a * (X + 1 : (ZMod 2)[X]) ^ b).natDegree = a + b := by
        rw [(monic_X_pow a).natDegree_mul hp, natDegree_X_pow,
          show (X + 1 : (ZMod 2)[X]) = X + C 1 by simp only [map_one], natDegree_pow_X_add_C]
      have hlt : (1 : (ZMod 2)[X]).degree < (X ^ a * (X + 1 : (ZMod 2)[X]) ^ b).degree := by
        rw [degree_one, degree_eq_natDegree h1.ne_zero, h2']
        exact Nat.cast_pos.mpr (by omega)
      exact ⟨h1.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, h2']⟩
    have hnu : ¬ IsUnit Q := by
      intro hu
      have hdeg0 : Q.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      have : Q.natDegree = a + b := hQm.2
      omega
    exact (hirr.isUnit_or_isUnit hQ).elim hnu hnu
  set P := M n k
  have hderiv_phi : (phi7 P).derivative = (1 + P ^ 2 + P ^ 4) * P.derivative := by
    simp only [phi7, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, derivative_add, derivative_one, derivative_pow, pow_one, Nat.cast_ofNat]
    rw [show (2 : ZMod 2) = 0 from rfl, show (3 : ZMod 2) = 1 from rfl,
      show (4 : ZMod 2) = 0 from rfl, show (5 : ZMod 2) = 1 from rfl,
      show (6 : ZMod 2) = 0 from rfl, map_zero, map_one]
    ring
  have hcop1 : IsCoprime (phi7 P) (1 + P ^ 2 + P ^ 4) := by
    refine ⟨1, P ^ 2 + P, ?_⟩
    simp only [phi7, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one]
    calc 1 * (1 + P + P ^ 2 + P ^ 3 + P ^ 4 + P ^ 5 + P ^ 6) +
          (P ^ 2 + P) * (1 + P ^ 2 + P ^ 4)
        = 1 + 2 * (P + P ^ 2 + P ^ 3 + P ^ 4 + P ^ 5 + P ^ 6) := by ring
      _ = 1 := by rw [h2, zero_mul, add_zero]
  have hP0 : (phi7 P).eval 0 = 1 := by
    have hp0 : P.eval 0 = 1 := by
      dsimp [P, M]
      simp [Nat.ne_of_gt hk1]
    rw [phi7, eval_finsetSum]
    simp only [eval_pow, hp0, one_pow, Finset.sum_const, Finset.card_range]
    decide
  have hP1 : (phi7 P).eval 1 = 1 := by
    have hp1 : P.eval 1 = 1 := by
      dsimp [P, M]
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      have hnk0 : n - k ≠ 0 := by omega
      simp [h11, hnk0]
    rw [phi7, eval_finsetSum]
    simp only [eval_pow, hp1, one_pow, Finset.sum_const, Finset.card_range]
    decide
  have hcopX : IsCoprime (phi7 P) X := by
    simpa using isCoprime_X_sub_C_of_eval_one hP0
  have hcopX1 : IsCoprime (phi7 P) (X + 1) := by
    have hX1 : X - C (1 : ZMod 2) = X + 1 := by
      rw [sub_eq_add_neg, show (-C (1 : ZMod 2) : (ZMod 2)[X]) = 1 from by
        rw [← C_neg, show (-1 : ZMod 2) = 1 from rfl, C_1]]
    rw [← hX1]
    exact isCoprime_X_sub_C_of_eval_one hP1
  have hderiv_P : P.derivative =
      C (k : ZMod 2) * X ^ (k - 1) * (X + 1) ^ (n - k) +
        X ^ k * C ((n - k : ℕ) : ZMod 2) * (X + 1) ^ (n - k - 1) := by
    dsimp [P, M]
    rw [derivative_add, derivative_one, add_zero, derivative_mul, derivative_pow,
      derivative_pow, derivative_X, derivative_add, derivative_X, derivative_one]
    simp only [mul_one, add_zero, C_eq_natCast]
    ring
  have hcopP : IsCoprime (phi7 P) P.derivative := by
    rw [hderiv_P]
    rcases Nat.even_or_odd k with hk_even | hk_odd <;>
      rcases Nat.even_or_odd (n - k) with hnk_even | hnk_odd
    · exact absurd ⟨hk_even, hnk_even⟩ hpar
    · have hk2 : (k : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff k 2).mpr (even_iff_two_dvd.mp hk_even)
      have hnk2 : ((n - k : ℕ) : ZMod 2) = 1 := zmod2_natCast_odd hnk_odd
      rw [hk2, hnk2, map_zero, map_one, zero_mul, zero_mul, zero_add, mul_one]
      exact (hcopX.pow_right).mul_right (hcopX1.pow_right)
    · have hk2 : (k : ZMod 2) = 1 := zmod2_natCast_odd hk_odd
      have hnk2 : ((n - k : ℕ) : ZMod 2) = 0 :=
        (ZMod.natCast_eq_zero_iff (n - k) 2).mpr (even_iff_two_dvd.mp hnk_even)
      rw [hk2, hnk2, map_one, map_zero, one_mul, mul_zero, zero_mul, add_zero]
      exact (hcopX.pow_right).mul_right (hcopX1.pow_right)
    · have hk2 : (k : ZMod 2) = 1 := zmod2_natCast_odd hk_odd
      have hnk2 : ((n - k : ℕ) : ZMod 2) = 1 := zmod2_natCast_odd hnk_odd
      rw [hk2, hnk2, map_one, one_mul, mul_one]
      have hk_eq : k = (k - 1) + 1 := by omega
      have hnk_eq : n - k = (n - k - 1) + 1 := by omega
      have h1pow : ((X + 1 : (ZMod 2)[X]) ^ (n - k)) = (X + 1) ^ ((n - k - 1) + 1) :=
        congr_arg ((X + 1 : (ZMod 2)[X]) ^ ·) hnk_eq
      have h2pow : ((X : (ZMod 2)[X]) ^ k) = X ^ ((k - 1) + 1) :=
        congr_arg ((X : (ZMod 2)[X]) ^ ·) hk_eq
      have hfact : (X ^ (k - 1) * (X + 1) ^ (n - k) + X ^ k * (X + 1) ^ (n - k - 1) : (ZMod 2)[X]) =
          X ^ (k - 1) * (X + 1) ^ (n - k - 1) := by
        rw [h1pow, h2pow, pow_succ _ (n - k - 1), pow_succ _ (k - 1)]
        calc X ^ (k - 1) * ((X + 1) ^ (n - k - 1) * (X + 1)) +
              X ^ (k - 1) * X * (X + 1) ^ (n - k - 1)
            = X ^ (k - 1) * (X + 1) ^ (n - k - 1) * (2 * X + 1) := by ring
          _ = X ^ (k - 1) * (X + 1) ^ (n - k - 1) := by rw [h2, zero_mul, zero_add, mul_one]
      rw [hfact]
      exact (hcopX.pow_right).mul_right (hcopX1.pow_right)
  change IsCoprime (phi7 P) (phi7 P).derivative
  rw [hderiv_phi]
  exact hcop1.mul_right hcopP

private lemma cyclotomic7_facts (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 7) :
    (primitiveRoots 7 K).card = 6 ∧
    (∏ μ ∈ primitiveRoots 7 K, (1 - μ)) = 7 ∧
    (∏ μ ∈ primitiveRoots 7 K, μ) = 1 ∧
    (∏ μ ∈ primitiveRoots 7 K, ∏ ν ∈ (primitiveRoots 7 K).erase μ, (μ - ν)) = (7 : K) ^ 5 ∧
    ∀ A C : K, A ≠ 0 →
      (∏ μ ∈ primitiveRoots 7 K, (A * (1 - μ) + C)) =
        ∑ i ∈ Finset.range 7, A ^ (6 - i) * (A + C) ^ i := by
  let S := primitiveRoots 7 K
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hPhi : cyclotomic 7 K = ∏ μ ∈ S, (X - C μ) :=
    cyclotomic_eq_prod_X_sub_primitiveRoots hζ
  have hcard : S.card = 6 := by
    have hnd := natDegree_cyclotomic 7 K
    rw [hPhi, natDegree_prod_of_monic _ _ (fun μ _ => monic_X_sub_C μ)] at hnd
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at hnd
    rw [Nat.totient_prime Fact.out] at hnd
    norm_num at hnd
    exact hnd
  have hprod1 : (∏ μ ∈ S, (1 - μ)) = 7 := by
    have := eval_one_cyclotomic_prime (R := K) (p := 7)
    rw [hPhi, eval_prod] at this
    simpa using this
  have hprod0 : (∏ μ ∈ S, μ) = 1 := by
    have h0 := congr_arg (eval 0) (cyclotomic_prime K 7)
    rw [hPhi, eval_prod, eval_finsetSum] at h0
    simp only [eval_sub, eval_X, eval_C, zero_sub, eval_pow] at h0
    have hsum0 : (∑ i ∈ Finset.range 7, (0 : K) ^ i) = 1 := by
      rw [Finset.sum_range_succ']
      simp
    have hneg : (∏ μ ∈ S, (-μ)) = (-1 : K) ^ 6 * ∏ μ ∈ S, μ := by
      calc (∏ μ ∈ S, (-μ)) = ∏ μ ∈ S, (-1 : K) * μ := by
            refine Finset.prod_congr rfl fun μ _ => by ring
        _ = (-1 : K) ^ S.card * ∏ μ ∈ S, μ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = (-1 : K) ^ 6 * ∏ μ ∈ S, μ := by rw [hcard]
    rw [hneg, hsum0] at h0
    norm_num at h0
    exact h0
  have hprod_diff : (∏ μ ∈ S, ∏ ν ∈ S.erase μ, (μ - ν)) = (7 : K) ^ 5 := by
    have hmul := cyclotomic_prime_mul_X_sub_one K 7
    have hderiv := congr_arg derivative hmul
    rw [derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero, mul_one,
      derivative_sub, derivative_X_pow, derivative_one, sub_zero] at hderiv
    have hPhi_deriv : (cyclotomic 7 K).derivative = ∑ α ∈ S, ∏ ν ∈ S.erase α, (X - C ν) := by
      rw [hPhi, derivative_prod_finset]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp [derivative_sub, derivative_X, derivative_C]
    have hμ_eq : ∀ μ ∈ S, (μ - 1) * ∏ ν ∈ S.erase μ, (μ - ν) = 7 * μ ^ 6 := by
      intro μ hμ
      have hev := congr_arg (eval μ) hderiv
      have hroot : (cyclotomic 7 K).eval μ = 0 := by
        rw [hPhi, eval_prod]
        exact Finset.prod_eq_zero hμ (by simp)
      have hderiv_ev : (cyclotomic 7 K).derivative.eval μ = ∏ ν ∈ S.erase μ, (μ - ν) := by
        rw [hPhi_deriv, eval_finsetSum]
        rw [Finset.sum_eq_single μ]
        · simp [eval_prod]
        · intro α hα hαμ
          rw [eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hαμ.symm, hμ⟩) (by simp)
        · intro h
          exact absurd hμ h
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_pow,
        hroot, hderiv_ev, Nat.cast_ofNat] at hev
      simpa [mul_comm] using hev
    have hprod_eq : (∏ μ ∈ S, ((μ - 1) * ∏ ν ∈ S.erase μ, (μ - ν))) =
        ∏ μ ∈ S, ((7 : K) * μ ^ 6) :=
      Finset.prod_congr rfl hμ_eq
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, hcard] at hprod_eq
    have hμ1 : (∏ μ ∈ S, (μ - 1)) = 7 := by
      calc (∏ μ ∈ S, (μ - 1)) = ∏ μ ∈ S, (-1 : K) * (1 - μ) := by
            refine Finset.prod_congr rfl fun μ _ => by ring
        _ = (-1 : K) ^ S.card * ∏ μ ∈ S, (1 - μ) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = 7 := by rw [hcard, hprod1]; norm_num
    have hμ6 : (∏ μ ∈ S, μ ^ 6) = 1 := by
      rw [Finset.prod_pow, hprod0, one_pow]
    rw [hμ1, hμ6, mul_one] at hprod_eq
    have h7ne : (7 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h7ne
    simpa [pow_succ'] using hprod_eq
  have hprod_lin : ∀ A C : K, A ≠ 0 →
      (∏ μ ∈ S, (A * (1 - μ) + C)) = ∑ i ∈ Finset.range 7, A ^ (6 - i) * (A + C) ^ i := by
    intro A C hA
    have h1 : ∀ μ ∈ S, A * (1 - μ) + C = A * ((A + C) / A - μ) := by
      intro μ _
      calc A * (1 - μ) + C = (A + C) - A * μ := by ring
        _ = A * ((A + C) / A) - A * μ := by rw [mul_div_cancel₀ _ hA]
        _ = A * ((A + C) / A - μ) := by ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have hev : (∏ μ ∈ S, ((A + C) / A - μ)) = (cyclotomic 7 K).eval ((A + C) / A) := by
      rw [hPhi, eval_prod]
      simp
    rw [hev, cyclotomic_prime, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi6 : i ≤ 6 := by have := Finset.mem_range.mp hi; omega
    have h6 : 6 = (6 - i) + i := (Nat.sub_add_cancel hi6).symm
    rw [eval_pow, eval_X, div_pow]
    conv_lhs =>
      arg 1
      rw [h6, pow_add]
    calc A ^ (6 - i) * A ^ i * ((A + C) ^ i / A ^ i)
        = A ^ (6 - i) * (A ^ i * ((A + C) ^ i / A ^ i)) := by ring
      _ = A ^ (6 - i) * (A + C) ^ i := by rw [mul_div_cancel₀ _ (pow_ne_zero i hA)]
  exact ⟨hcard, hprod1, hprod0, hprod_diff, hprod_lin⟩

private lemma resultant_M_sub_C_deriv (K : Type*) [Field K] [CharZero K]
    {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (μ : K) :
    let M_K : K[X] := X ^ k * (X + 1) ^ (n - k) + 1
    resultant (M_K - C μ) M_K.derivative n (n - 1) =
      (1 - μ) ^ (n - 2) *
        ((n : K) ^ n * (1 - μ) + (-1 : K) ^ k * (k : K) ^ k * ((n - k : ℕ) : K) ^ (n - k)) := by
  intro M_K
  let a := k - 1
  let b := n - k - 1
  have hk_eq : k = a + 1 := by omega
  have hnk_eq : n - k = b + 1 := by omega
  have hab : a + b = n - 2 := by omega
  have hab1 : a + b + 1 = n - 1 := by omega
  have hM_monic : M_K.Monic ∧ M_K.natDegree = n := monic_deg_M_gen hn (by omega)
  have hMμ_deg : (M_K - C μ).natDegree = n := by
    rw [natDegree_sub_C, hM_monic.2]
  let L : K[X] := C (n : K) * X + C (k : K)
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_deg : L.natDegree = 1 := by
    dsimp [L]
    rw [natDegree_add_C, natDegree_C_mul hnK, natDegree_X]
  have hderiv : M_K.derivative = X ^ a * (X + 1) ^ b * L := by
    have hMK : M_K = X ^ (a + 1) * (X + 1) ^ (b + 1) + 1 := by
      dsimp [M_K]
      rw [← hk_eq, ← hnk_eq]
    rw [hMK, derivative_add, derivative_one, add_zero, derivative_mul, derivative_pow,
      derivative_pow, derivative_X, derivative_add, derivative_X, derivative_one]
    simp only [mul_one, add_zero, Nat.add_sub_cancel, C_eq_natCast]
    have hnk_cast : ((a + 1 : ℕ) : K[X]) * (X + 1) + ((b + 1 : ℕ) : K[X]) * X =
        ((n : ℕ) : K[X]) * X + ((k : ℕ) : K[X]) := by
      have ha1 : ((a + 1 : ℕ) : K[X]) = ((k : ℕ) : K[X]) := by rw [← hk_eq]
      have hb1 : ((b + 1 : ℕ) : K[X]) = ((n - k : ℕ) : K[X]) := by rw [← hnk_eq]
      have hnk_add : ((k : ℕ) : K[X]) + ((n - k : ℕ) : K[X]) = ((n : ℕ) : K[X]) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
      rw [ha1, hb1]
      linear_combination X * hnk_add
    calc ((a + 1 : ℕ) : K[X]) * X ^ a * (X + 1) ^ (b + 1) +
          X ^ (a + 1) * (((b + 1 : ℕ) : K[X]) * (X + 1) ^ b)
        = X ^ a * (X + 1) ^ b *
            (((a + 1 : ℕ) : K[X]) * (X + 1) + ((b + 1 : ℕ) : K[X]) * X) := by
          rw [pow_succ _ a, pow_succ _ b]
          ring
      _ = X ^ a * (X + 1) ^ b * L := by
          dsimp [L]
          rw [hnk_cast, C_eq_natCast, C_eq_natCast]
  have hX1_deg : ((X + 1 : K[X]) ^ b).natDegree = b := by
    rw [show (X + 1 : K[X]) = X + C 1 by simp only [map_one], natDegree_pow_X_add_C]
  have hXa_deg : (X ^ a : K[X]).natDegree = a := natDegree_X_pow a
  have hXa_X1_deg : (X ^ a * (X + 1 : K[X]) ^ b).natDegree = a + b := by
    have hp : ((X + 1 : K[X]) ^ b).Monic := by
      simpa only [show (1 : K[X]) = C 1 from rfl] using (monic_X_add_C (1 : K)).pow b
    rw [(monic_X_pow a).natDegree_mul hp, hXa_deg, hX1_deg]
  have hsplit1 := resultant_mul_right (M_K - C μ) (X ^ a * (X + 1) ^ b) L n hMμ_deg.le
  rw [hXa_X1_deg, hL_deg, hab1] at hsplit1
  have hsplit2 := resultant_mul_right (M_K - C μ) (X ^ a) ((X + 1) ^ b) n hMμ_deg.le
  rw [hXa_deg, hX1_deg] at hsplit2
  rw [hderiv, hsplit1, hsplit2]
  have hres1 : resultant (M_K - C μ) (X ^ a) n a = (-1 : K) ^ (n * a) * (1 - μ) ^ a := by
    rw [resultant_X_pow_right _ n a hMμ_deg.le, coeff_zero_eq_eval_zero]
    have hev0 : (M_K - C μ).eval 0 = 1 - μ := by
      dsimp [M_K]
      simp [Nat.ne_of_gt hk1]
    rw [hev0]
  have hres2 : resultant (M_K - C μ) ((X + 1) ^ b) n b =
      (-1 : K) ^ (n * b) * (1 - μ) ^ b := by
    rw [show (X + 1 : K[X]) = X - C (-1) by simp [sub_eq_add_neg]]
    rw [resultant_X_sub_C_pow_right _ (-1) n b hMμ_deg.le]
    have hev1 : (M_K - C μ).eval (-1) = 1 - μ := by
      dsimp [M_K]
      have hnk0 : n - k ≠ 0 := by omega
      simp [hnk0]
    rw [hev1]
  have hres3 : resultant (M_K - C μ) L n 1 =
      (-1 : K) ^ n *
        ((n : K) ^ n * (1 - μ) + (-1 : K) ^ k * (k : K) ^ k * ((n - k : ℕ) : K) ^ (n - k)) := by
    have hL_eq : L = C (n : K) * (X + C ((k : K) / (n : K))) := by
      dsimp [L]
      rw [mul_add, ← C_mul, mul_div_cancel₀ _ hnK]
    have hr3 := resultant_C_mul_right (M_K - C μ) (X + C ((k : K) / (n : K))) n 1 (n : K)
    rw [← hL_eq] at hr3
    rw [hr3, resultant_X_add_C_right _ n _ hMμ_deg.le]
    have hevL : (M_K - C μ).eval (-((k : K) / (n : K))) =
        (1 - μ) + (-1 : K) ^ k * (k : K) ^ k * ((n - k : ℕ) : K) ^ (n - k) / (n : K) ^ n := by
      dsimp [M_K]
      have hsub : -((k : K) / (n : K)) + 1 = ((n - k : ℕ) : K) / (n : K) := by
        rw [Nat.cast_sub (by omega), sub_div, div_self hnK]
        ring
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_C, hsub]
      have hneg_pow : (-((k : K) / (n : K))) ^ k = (-1 : K) ^ k * ((k : K) ^ k / (n : K) ^ k) := by
        rw [neg_eq_neg_one_mul, mul_pow, div_pow]
      rw [hneg_pow, div_pow, show (-1 : K) ^ k * ((k : K) ^ k / (n : K) ^ k) *
          (((n - k : ℕ) : K) ^ (n - k) / (n : K) ^ (n - k)) =
          (-1 : K) ^ k * (k : K) ^ k * ((n - k : ℕ) : K) ^ (n - k) /
            ((n : K) ^ k * (n : K) ^ (n - k)) by ring,
        ← pow_add, Nat.add_sub_of_le (by omega)]
      ring
    rw [hevL]
    have hpow : (n : K) ^ n ≠ 0 := pow_ne_zero n hnK
    calc (n : K) ^ n * ((-1 : K) ^ n *
          ((1 - μ) + (-1 : K) ^ k * (k : K) ^ k * ((n - k : ℕ) : K) ^ (n - k) / (n : K) ^ n))
        = (-1 : K) ^ n * ((n : K) ^ n * (1 - μ) +
            (n : K) ^ n * ((-1 : K) ^ k * (k : K) ^ k * ((n - k : ℕ) : K) ^ (n - k) / (n : K) ^ n)) := by
          ring
      _ = (-1 : K) ^ n * ((n : K) ^ n * (1 - μ) +
            (-1 : K) ^ k * (k : K) ^ k * ((n - k : ℕ) : K) ^ (n - k)) := by
          rw [mul_div_cancel₀ _ hpow]
  rw [hres1, hres2, hres3]
  have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  have hsign : (-1 : K) ^ (n * a) * (-1 : K) ^ (n * b) * (-1 : K) ^ n = 1 := by
    calc (-1 : K) ^ (n * a) * (-1 : K) ^ (n * b) * (-1 : K) ^ n
        = (-1 : K) ^ (n * a + n * b + n) := by rw [pow_add, pow_add]
      _ = (-1 : K) ^ (n * (a + b + 1)) := by rw [← mul_add, ← mul_add_one]
      _ = (-1 : K) ^ (n * (n - 1)) := by rw [hab1]
      _ = 1 := heven.neg_one_pow
  calc ((-1 : K) ^ (n * a) * (1 - μ) ^ a) * ((-1 : K) ^ (n * b) * (1 - μ) ^ b) *
        ((-1 : K) ^ n *
          ((n : K) ^ n * (1 - μ) + (-1 : K) ^ k * (k : K) ^ k * ((n - k : ℕ) : K) ^ (n - k)))
      = ((-1 : K) ^ (n * a) * (-1 : K) ^ (n * b) * (-1 : K) ^ n) *
          ((1 - μ) ^ a * (1 - μ) ^ b) *
          ((n : K) ^ n * (1 - μ) + (-1 : K) ^ k * (k : K) ^ k * ((n - k : ℕ) : K) ^ (n - k)) := by
        ring
    _ = (1 - μ) ^ (n - 2) *
          ((n : K) ^ n * (1 - μ) + (-1 : K) ^ k * (k : K) ^ k * ((n - k : ℕ) : K) ^ (n - k)) := by
        rw [hsign, one_mul, ← pow_add, hab]

private lemma monic_prod_sub_C {K : Type*} [Field K] (s : Finset K) {P : K[X]} {n : ℕ}
    (hPm : P.Monic) (hPd : P.natDegree = n) (hn : 1 ≤ n) :
    (∏ ν ∈ s, (P - C ν)).Monic ∧ (∏ ν ∈ s, (P - C ν)).natDegree = s.card * n := by
  classical
  have hsub : ∀ ν : K, (P - C ν).Monic ∧ (P - C ν).natDegree = n := by
    intro ν
    have hm : (P - C ν).Monic := by
      refine hPm.sub_of_left ?_
      rw [degree_eq_natDegree hPm.ne_zero, hPd]
      exact (degree_C_le).trans_lt (Nat.cast_pos.mpr hn)
    exact ⟨hm, by rw [natDegree_sub_C, hPd]⟩
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, Nat.add_one_mul]
    have ha := hsub a
    exact ⟨ha.1.mul ih.1, by rw [ha.1.natDegree_mul ih.1, ha.2, ih.2, add_comm]⟩

private lemma resultant_F_G_eval (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 7) {n : ℕ} (hn : 1 ≤ n) (P : K[X])
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    let F_K : K[X] := ∑ i ∈ Finset.range 7, P ^ i
    let S := primitiveRoots 7 K
    let G : K[X] := ∑ μ ∈ S, ∏ ν ∈ S.erase μ, (P - C ν)
    resultant F_K G (6 * n) (5 * n) = (7 : K) ^ (5 * n) := by
  intro F_K S G
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hS_facts := cyclotomic7_facts K hζ
  have hPhi : cyclotomic 7 K = ∏ μ ∈ S, (X - C μ) :=
    cyclotomic_eq_prod_X_sub_primitiveRoots hζ
  have hF_prod : F_K = ∏ μ ∈ S, (P - C μ) := by
    have hc := congr_arg (fun p => p.comp P) (cyclotomic_prime K 7)
    rw [hPhi] at hc
    simpa [F_K, sum_comp, prod_comp, sub_comp, X_comp, C_comp, X_pow_comp] using hc.symm
  have hF_K_md : F_K.Monic ∧ F_K.natDegree = 6 * n := by
    have hP := monic_deg_phi7_gen hPm (by rw [hPd]; exact hn)
    rw [hPd] at hP
    exact hP
  have hM_sub_md : ∀ μ : K, (P - C μ).Monic ∧ (P - C μ).natDegree = n := by
    intro μ
    have hm : (P - C μ).Monic := by
      refine hPm.sub_of_left ?_
      rw [degree_eq_natDegree hPm.ne_zero, hPd]
      exact (degree_C_le).trans_lt (Nat.cast_pos.mpr hn)
    exact ⟨hm, by rw [natDegree_sub_C, hPd]⟩
  have hG_eq_comp : G = (cyclotomic 7 K).derivative.comp P := by
    have hd : (cyclotomic 7 K).derivative = ∑ μ ∈ S, ∏ ν ∈ S.erase μ, (X - C ν) := by
      rw [hPhi, derivative_prod_finset]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp [derivative_sub, derivative_X, derivative_C]
    rw [hd, sum_comp]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp [prod_comp, sub_comp, X_comp, C_comp]
  have hG_deg : G.natDegree = 5 * n := by
    have hc6 : (cyclotomic 7 K).natDegree = 6 := by
      rw [natDegree_cyclotomic, Nat.totient_prime Fact.out]
    have hcd5 : (cyclotomic 7 K).derivative.natDegree = 5 := by
      rw [natDegree_derivative, hc6]
    rw [hG_eq_comp, natDegree_comp, hcd5, hPd]
  have hprod_lc : (∏ μ ∈ S, (P - C μ).leadingCoeff) ≠ 0 := by
    simp [fun μ => (hM_sub_md μ).1.leadingCoeff]
  rw [show 6 * n = F_K.natDegree from hF_K_md.2.symm, hF_prod,
    resultant_prod_left S (fun μ => P - C μ) G (5 * n) hprod_lc hG_deg.le]
  have hterm : ∀ μ ∈ S,
      resultant (P - C μ) G (P - C μ).natDegree (5 * n) =
        ∏ ν ∈ S.erase μ, (μ - ν) ^ n := by
    intro μ hμ
    rw [(hM_sub_md μ).2]
    have hG_split : G = (∏ ν ∈ S.erase μ, (P - C ν)) +
        (P - C μ) * (∑ α ∈ S.erase μ, ∏ ν ∈ (S.erase α).erase μ, (P - C ν)) := by
      dsimp [G]
      rw [← Finset.add_sum_erase S _ hμ, add_right_inj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hμα : μ ∈ S.erase α := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hα).1.symm, hμ⟩
      rw [← Finset.mul_prod_erase (S.erase α) _ hμα]
    let Q := ∑ α ∈ S.erase μ, ∏ ν ∈ (S.erase α).erase μ, (P - C ν)
    have hQ_deg : Q.natDegree ≤ 4 * n := by
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun α hα => ?_)
      have hμα : μ ∈ S.erase α := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hα).1.symm, hμ⟩
      have hcard_er : ((S.erase α).erase μ).card = 4 := by
        rw [Finset.card_erase_of_mem hμα, Finset.card_erase_of_mem (Finset.mem_erase.mp hα).2,
          hS_facts.1]
      dsimp only [Function.comp_apply]
      rw [(monic_prod_sub_C ((S.erase α).erase μ) hPm hPd hn).2, hcard_er]
    rw [hG_split, resultant_add_mul_right (P - C μ) _ Q n (5 * n)
      (by omega) (hM_sub_md μ).2.le]
    have hprod_deg : (∏ ν ∈ S.erase μ, (P - C ν)).natDegree = 5 * n := by
      rw [(monic_prod_sub_C (S.erase μ) hPm hPd hn).2, Finset.card_erase_of_mem hμ, hS_facts.1]
    have hprod_lc' : (∏ ν ∈ S.erase μ, (P - C ν).leadingCoeff) ≠ 0 := by
      simp [fun ν => (hM_sub_md ν).1.leadingCoeff]
    have hrr := resultant_prod_right (S.erase μ) (P - C μ) (fun ν => P - C ν) n
      (hM_sub_md μ).2.le hprod_lc'
    rw [hprod_deg] at hrr
    rw [hrr]
    refine Finset.prod_congr rfl fun ν _ => ?_
    have hsub : P - C ν = C (μ - ν) + (P - C μ) * 1 := by
      rw [C_sub]
      ring
    rw [(hM_sub_md ν).2, hsub,
      resultant_add_mul_right (P - C μ) (C (μ - ν)) 1 n n (by simp) (hM_sub_md μ).2.le,
      resultant_C_right, show (P - C μ).coeff n = 1 from by
        rw [← (hM_sub_md μ).2, coeff_natDegree, (hM_sub_md μ).1.leadingCoeff],
      one_pow, one_mul]
  rw [Finset.prod_congr rfl hterm]
  calc (∏ μ ∈ S, ∏ ν ∈ S.erase μ, (μ - ν) ^ n)
      = ∏ μ ∈ S, (∏ ν ∈ S.erase μ, (μ - ν)) ^ n := by
        refine Finset.prod_congr rfl fun μ _ => Finset.prod_pow (S.erase μ) n (fun ν => μ - ν)
    _ = (∏ μ ∈ S, ∏ ν ∈ S.erase μ, (μ - ν)) ^ n := Finset.prod_pow S n _
    _ = ((7 : K) ^ 5) ^ n := by rw [hS_facts.2.2.2.1]
    _ = (7 : K) ^ (5 * n) := by rw [← pow_mul]

private lemma P7_Z_discr_eq_of_root (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 7) {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (P7_Z n k).discr =
      (-1 : ℤ) ^ (3 * n * (6 * n - 1)) * 7 ^ (6 * n - 2) *
        ∑ i ∈ Finset.range 7,
          ((n : ℤ) ^ n) ^ (6 - i) *
            ((n : ℤ) ^ n + (-1 : ℤ) ^ k * (k : ℤ) ^ k * ((n - k : ℕ) : ℤ) ^ (n - k)) ^ i := by
  let φ : ℤ →+* K := Int.castRingHom K
  apply Int.cast_injective (α := K)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hP7 := P7_Z_monic_deg_map hn hk1 hkn
  have hres_Z : (P7_Z n k).resultant (P7_Z n k).derivative (6 * n) (6 * n - 1) =
      (-1 : ℤ) ^ (3 * n * (6 * n - 1)) * (P7_Z n k).discr := by
    have hdeg_pos : 0 < (P7_Z n k).degree := by
      rw [degree_eq_natDegree hP7.1.ne_zero, hP7.2.1]
      exact Nat.cast_pos.mpr (by omega)
    have hrd := resultant_deriv hdeg_pos
    have hdiv2 : 6 * n * (6 * n - 1) / 2 = 3 * n * (6 * n - 1) := by
      rw [show 6 * n = 2 * (3 * n) by ring, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    rw [hP7.2.1, hP7.1.leadingCoeff, mul_one, hdiv2] at hrd
    exact hrd
  let M_K : K[X] := X ^ k * (X + 1) ^ (n - k) + 1
  let F_K : K[X] := ∑ i ∈ Finset.range 7, M_K ^ i
  have hF_map : (P7_Z n k).map φ = F_K := by
    simp only [P7_Z, F_K, M_Z, M_K, φ, Polynomial.map_sum, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_mul, map_X, Polynomial.map_one]
  have hd_map : (P7_Z n k).derivative.map φ = F_K.derivative := by
    rw [← derivative_map, hF_map]
  have hres_K : (((P7_Z n k).resultant (P7_Z n k).derivative (6 * n) (6 * n - 1) : ℤ) : K) =
      resultant F_K F_K.derivative (6 * n) (6 * n - 1) := by
    rw [show (((P7_Z n k).resultant (P7_Z n k).derivative (6 * n) (6 * n - 1) : ℤ) : K) =
      φ ((P7_Z n k).resultant (P7_Z n k).derivative (6 * n) (6 * n - 1)) from rfl,
      ← resultant_map_map, hF_map, hd_map]
  let S := primitiveRoots 7 K
  have hS_facts := cyclotomic7_facts K hζ
  have hPhi : cyclotomic 7 K = ∏ μ ∈ S, (X - C μ) :=
    cyclotomic_eq_prod_X_sub_primitiveRoots hζ
  have hF_prod : F_K = ∏ μ ∈ S, (M_K - C μ) := by
    have hc := congr_arg (fun p => p.comp M_K) (cyclotomic_prime K 7)
    rw [hPhi] at hc
    simpa [F_K, sum_comp, prod_comp, sub_comp, X_comp, C_comp, X_pow_comp] using hc.symm
  let G : K[X] := ∑ μ ∈ S, ∏ ν ∈ S.erase μ, (M_K - C ν)
  have hF_deriv : F_K.derivative = G * M_K.derivative := by
    rw [hF_prod, derivative_prod_finset]
    dsimp [G]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp [derivative_sub, derivative_C]
  have hM_K_md : M_K.Monic ∧ M_K.natDegree = n := monic_deg_M_gen hn (by omega)
  have hF_K_md : F_K.Monic ∧ F_K.natDegree = 6 * n := by
    have hP := monic_deg_phi7_gen hM_K_md.1 (by omega)
    rw [hM_K_md.2] at hP
    exact hP
  have hM_sub_md : ∀ μ : K, (M_K - C μ).Monic ∧ (M_K - C μ).natDegree = n := by
    intro μ
    have hm : (M_K - C μ).Monic := by
      refine hM_K_md.1.sub_of_left ?_
      rw [degree_eq_natDegree hM_K_md.1.ne_zero, hM_K_md.2]
      exact (degree_C_le).trans_lt (Nat.cast_pos.mpr (by omega))
    exact ⟨hm, by rw [natDegree_sub_C, hM_K_md.2]⟩
  have hMd_deg : M_K.derivative.natDegree = n - 1 := by
    rw [natDegree_derivative, hM_K_md.2]
  have hG_eq_comp : G = (cyclotomic 7 K).derivative.comp M_K := by
    have hd : (cyclotomic 7 K).derivative = ∑ μ ∈ S, ∏ ν ∈ S.erase μ, (X - C ν) := by
      rw [hPhi, derivative_prod_finset]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp [derivative_sub, derivative_X, derivative_C]
    rw [hd, sum_comp]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp [prod_comp, sub_comp, X_comp, C_comp]
  have hG_deg : G.natDegree = 5 * n := by
    have hc6 : (cyclotomic 7 K).natDegree = 6 := by
      rw [natDegree_cyclotomic, Nat.totient_prime Fact.out]
    have hcd5 : (cyclotomic 7 K).derivative.natDegree = 5 := by
      rw [natDegree_derivative, hc6]
    rw [hG_eq_comp, natDegree_comp, hcd5, hM_K_md.2]
  have hres_split : resultant F_K F_K.derivative (6 * n) (6 * n - 1) =
      resultant F_K G (6 * n) (5 * n) * resultant F_K M_K.derivative (6 * n) (n - 1) := by
    rw [hF_deriv, show 6 * n - 1 = 5 * n + (n - 1) by omega, ← hG_deg, ← hMd_deg]
    exact resultant_mul_right F_K G M_K.derivative (6 * n) hF_K_md.2.le
  have hprod_lc : (∏ μ ∈ S, (M_K - C μ).leadingCoeff) ≠ 0 := by
    simp [fun μ => (hM_sub_md μ).1.leadingCoeff]
  have hres_FG : resultant F_K G (6 * n) (5 * n) = (7 : K) ^ (5 * n) :=
    resultant_F_G_eval K hζ (by omega) M_K hM_K_md.1 hM_K_md.2
  have hres_FM : resultant F_K M_K.derivative (6 * n) (n - 1) =
      (7 : K) ^ (n - 2) * ∑ i ∈ Finset.range 7,
        ((n : K) ^ n) ^ (6 - i) *
          ((n : K) ^ n + (-1 : K) ^ k * (k : K) ^ k * ((n - k : ℕ) : K) ^ (n - k)) ^ i := by
    rw [show 6 * n = F_K.natDegree from hF_K_md.2.symm, hF_prod,
      resultant_prod_left S (fun μ => M_K - C μ) M_K.derivative (n - 1) hprod_lc hMd_deg.le]
    have hterm : ∀ μ ∈ S,
        resultant (M_K - C μ) M_K.derivative (M_K - C μ).natDegree (n - 1) =
          (1 - μ) ^ (n - 2) *
            ((n : K) ^ n * (1 - μ) +
              (-1 : K) ^ k * (k : K) ^ k * ((n - k : ℕ) : K) ^ (n - k)) := by
      intro μ _
      rw [(hM_sub_md μ).2]
      exact resultant_M_sub_C_deriv K hn hk1 hkn μ
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
      show (∏ μ ∈ S, (1 - μ) ^ (n - 2)) = (∏ μ ∈ S, (1 - μ)) ^ (n - 2) from
        Finset.prod_pow S (n - 2) _,
      hS_facts.2.1]
    congr 1
    exact hS_facts.2.2.2.2 ((n : K) ^ n)
      ((-1 : K) ^ k * (k : K) ^ k * ((n - k : ℕ) : K) ^ (n - k))
      (pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega)))
  have hres_val : resultant F_K F_K.derivative (6 * n) (6 * n - 1) =
      (7 : K) ^ (6 * n - 2) * ∑ i ∈ Finset.range 7,
        ((n : K) ^ n) ^ (6 - i) *
          ((n : K) ^ n + (-1 : K) ^ k * (k : K) ^ k * ((n - k : ℕ) : K) ^ (n - k)) ^ i := by
    rw [hres_split, hres_FG, hres_FM, ← mul_assoc, ← pow_add,
      show 5 * n + (n - 2) = 6 * n - 2 by omega]
  have hres_Z_cast := congr_arg (Int.cast (R := K)) hres_Z
  rw [hres_K, hres_val] at hres_Z_cast
  push_cast at hres_Z_cast
  have hsign_sq : (-1 : K) ^ (3 * n * (6 * n - 1)) * (-1 : K) ^ (3 * n * (6 * n - 1)) = 1 := by
    rw [← pow_add, ← two_mul]
    exact (even_two_mul _).neg_one_pow
  have hd_eq : ((P7_Z n k).discr : K) =
      (-1 : K) ^ (3 * n * (6 * n - 1)) * (7 : K) ^ (6 * n - 2) * ∑ i ∈ Finset.range 7,
        ((n : K) ^ n) ^ (6 - i) *
          ((n : K) ^ n + (-1 : K) ^ k * (k : K) ^ k * ((n - k : ℕ) : K) ^ (n - k)) ^ i := by
    calc ((P7_Z n k).discr : K)
        = ((-1 : K) ^ (3 * n * (6 * n - 1)) * (-1 : K) ^ (3 * n * (6 * n - 1))) *
            ((P7_Z n k).discr : K) := by rw [hsign_sq, one_mul]
      _ = (-1 : K) ^ (3 * n * (6 * n - 1)) *
            ((-1 : K) ^ (3 * n * (6 * n - 1)) * ((P7_Z n k).discr : K)) := by ring
      _ = (-1 : K) ^ (3 * n * (6 * n - 1)) *
            ((7 : K) ^ (6 * n - 2) * ∑ i ∈ Finset.range 7,
              ((n : K) ^ n) ^ (6 - i) *
                ((n : K) ^ n + (-1 : K) ^ k * (k : K) ^ k *
                  ((n - k : ℕ) : K) ^ (n - k)) ^ i) := by
          rw [← hres_Z_cast]
      _ = _ := by ring
  rw [hd_eq]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_natCast, Int.cast_sum]

private lemma P7_Z_discr_eq {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (P7_Z n k).discr =
      (-1 : ℤ) ^ (3 * n * (6 * n - 1)) * 7 ^ (6 * n - 2) *
        ∑ i ∈ Finset.range 7,
          ((n : ℤ) ^ n) ^ (6 - i) *
            ((n : ℤ) ^ n + (-1 : ℤ) ^ k * (k : ℤ) ^ k * ((n - k : ℕ) : ℤ) ^ (n - k)) ^ i := by
  classical
  exact P7_Z_discr_eq_of_root ℂ (Complex.isPrimitiveRoot_exp 7 (by decide)) hn hk1 hkn

private lemma odd_zmod8_sq {a : ℤ} (ha : Odd a) : (a : ZMod 8) ^ 2 = 1 := by
  have hmod : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
    obtain ⟨m, rfl⟩ := ha
    omega
  have hcast : ((a % 8 : ℤ) : ZMod 8) = (a : ZMod 8) := ZMod.intCast_mod a 8
  rw [← hcast]
  rcases hmod with h | h | h | h <;> rw [h] <;> decide

private lemma int_odd_natCast {m : ℕ} (hm : Odd m) : Odd (m : ℤ) := by
  obtain ⟨r, rfl⟩ := hm
  exact ⟨r, by omega⟩

private lemma eight_dvd_pow_of_even_four_le {m : ℕ} (hm4 : 4 ≤ m) (hme : Even m) :
    (8 : ℤ) ∣ (m : ℤ) ^ m := by
  obtain ⟨r, rfl⟩ := hme
  have h2m : (2 : ℤ) ∣ ((r + r : ℕ) : ℤ) := by
    rw [Nat.cast_add]
    exact ⟨r, by ring⟩
  have hpow : (2 : ℤ) ^ 4 ∣ ((r + r : ℕ) : ℤ) ^ 4 := pow_dvd_pow_of_dvd h2m 4
  have hle : ((r + r : ℕ) : ℤ) ^ 4 ∣ ((r + r : ℕ) : ℤ) ^ (r + r) :=
    pow_dvd_pow _ hm4
  exact (show (8 : ℤ) ∣ (2 : ℤ) ^ 4 by norm_num).trans (hpow.trans hle)

lemma P7_Z_discr_mod_eight {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hpar : ¬ (Even k ∧ Even (n - k))) (hn2 : ¬ (n = 2 ∧ k = 1))
    (hodd : ¬ (Odd n ∧ (k = 2 ∨ k = n - 2))) : ((P7_Z n k).discr : ZMod 8) = 1 := by
  have hdiscr := congr_arg (Int.cast (R := ZMod 8)) (P7_Z_discr_eq hn hk1 hkn)
  push_cast at hdiscr
  have h7 : (7 : ZMod 8) ^ (6 * n - 2) = 1 := by
    have h7neg : (7 : ZMod 8) = -1 := by decide
    have heven : Even (6 * n - 2) := ⟨3 * n - 1, by omega⟩
    rw [h7neg, heven.neg_one_pow]
  rw [hdiscr, h7, mul_one]
  let A : ℤ := (n : ℤ) ^ n
  let C_val : ℤ := (-1 : ℤ) ^ k * (k : ℤ) ^ k * ((n - k : ℕ) : ℤ) ^ (n - k)
  have hA_def : (A : ZMod 8) = (n : ZMod 8) ^ n := by dsimp [A]; push_cast; rfl
  have hC_def : (C_val : ZMod 8) =
      (-1 : ZMod 8) ^ k * (k : ZMod 8) ^ k * ((n - k : ℕ) : ZMod 8) ^ (n - k) := by
    dsimp [C_val]; push_cast; rfl
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · have hn4 : 4 ≤ n := by
      by_contra hlt
      have hn_eq : n = 2 := by
        rcases hn_even with ⟨r, hr⟩
        omega
      exact hn2 ⟨hn_eq, by omega⟩
    have hA8 : (8 : ℤ) ∣ A := eight_dvd_pow_of_even_four_le hn4 hn_even
    have hAZ : (A : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd A 8).mpr hA8
    have hk_odd : Odd k := by
      rw [← Nat.not_even_iff_odd]
      intro hke
      rcases hn_even with ⟨r, hr⟩
      rcases hke with ⟨s, hs⟩
      exact hpar ⟨⟨s, hs⟩, ⟨r - s, by omega⟩⟩
    have hnk_odd : Odd (n - k) := by
      rw [← Nat.not_even_iff_odd]
      intro hnke
      rcases hn_even with ⟨r, hr⟩
      rcases hnke with ⟨s, hs⟩
      exact hpar ⟨⟨r - s, by omega⟩, ⟨s, hs⟩⟩
    have hC_odd : Odd C_val := by
      dsimp [C_val]
      have h1 : Odd ((-1 : ℤ) ^ k) := Odd.pow (by decide : Odd (-1 : ℤ))
      have h2 : Odd ((k : ℤ) ^ k) := (int_odd_natCast hk_odd).pow
      have h3 : Odd (((n - k : ℕ) : ℤ) ^ (n - k)) := (int_odd_natCast hnk_odd).pow
      exact (h1.mul h2).mul h3
    have hC6 : (C_val : ZMod 8) ^ 6 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, odd_zmod8_sq hC_odd, one_pow]
    have hsum : (∑ i ∈ Finset.range 7,
        (A : ZMod 8) ^ (6 - i) * ((A : ZMod 8) + (C_val : ZMod 8)) ^ i) = 1 := by
      rw [Finset.sum_range_succ]
      have hzero : (∑ i ∈ Finset.range 6,
          (A : ZMod 8) ^ (6 - i) * ((A : ZMod 8) + (C_val : ZMod 8)) ^ i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi6 : 6 - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
        rw [hAZ, zero_pow hi6, zero_mul]
      rw [hzero, zero_add, Nat.sub_self, pow_zero, one_mul, hAZ, zero_add, hC6]
    have heven_exp : Even (3 * n * (6 * n - 1)) :=
      (hn_even.mul_left 3).mul_right _
    rw [heven_exp.neg_one_pow, one_mul, ← hA_def, ← hC_def, hsum]
  · have hC8 : (8 : ℤ) ∣ C_val := by
      dsimp [C_val]
      rcases Nat.even_or_odd k with hke | hko
      · have hk4 : 4 ≤ k := by
          have hk2 : k ≠ 2 := fun h => hodd ⟨hn_odd, Or.inl h⟩
          rcases hke with ⟨r, hr⟩
          omega
        have hdvd := eight_dvd_pow_of_even_four_le hk4 hke
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd _) _
      · have hnke : Even (n - k) := by
          rcases hn_odd with ⟨r, hr⟩
          rcases hko with ⟨s, hs⟩
          exact ⟨r - s, by omega⟩
        have hnk4 : 4 ≤ n - k := by
          have hnk2 : k ≠ n - 2 := fun h => hodd ⟨hn_odd, Or.inr h⟩
          rcases hnke with ⟨r, hr⟩
          omega
        have hdvd := eight_dvd_pow_of_even_four_le hnk4 hnke
        exact dvd_mul_of_dvd_right hdvd _
    have hCZ : (C_val : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd C_val 8).mpr hC8
    have hA_odd : Odd A := (int_odd_natCast hn_odd).pow
    have hA6 : (A : ZMod 8) ^ 6 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, odd_zmod8_sq hA_odd, one_pow]
    have hsum : (∑ i ∈ Finset.range 7,
        (A : ZMod 8) ^ (6 - i) * ((A : ZMod 8) + (C_val : ZMod 8)) ^ i) = -1 := by
      rw [hCZ]
      have hterm : ∀ i ∈ Finset.range 7,
          (A : ZMod 8) ^ (6 - i) * ((A : ZMod 8) + 0) ^ i = 1 := by
        intro i hi
        have hi6 : i ≤ 6 := by have := Finset.mem_range.mp hi; omega
        rw [add_zero, ← pow_add, Nat.sub_add_cancel hi6, hA6]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
      decide
    have hodd_exp : Odd (3 * n * (6 * n - 1)) := by
      have h3n : Odd (3 * n) := (by decide : Odd 3).mul hn_odd
      have h6n1 : Odd (6 * n - 1) := by
        rcases hn_odd with ⟨r, hr⟩
        exact ⟨6 * r + 2, by omega⟩
      exact h3n.mul h6n1
    rw [hodd_exp.neg_one_pow, ← hA_def, ← hC_def, hsum]
    norm_num

end Part1Discr

namespace Part2Stickel

open Polynomial
open OMA.S_oeis_a335379

private lemma zmod8_odd_sq {z : ℤ} (hz : Odd z) : (z : ZMod 8) ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ := hz
  have hk : ((2 * k + 1 : ℤ) : ZMod 8) ^ 2 - 1 = 4 * (k : ZMod 8) * ((k : ZMod 8) + 1) := by
    push_cast
    ring
  have h2 : (8 : ℤ) ∣ 4 * k * (k + 1) := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨m * (2 * m + 1), ?_⟩; ring
    · refine ⟨(m + 1) * (2 * m + 1), ?_⟩; ring
  have h0 : ((4 * k * (k + 1) : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h2
  push_cast at h0
  linear_combination hk + h0

private lemma multiset_eq_of_nodup {α : Type*} [DecidableEq α] {s t : Multiset α}
    (hs : s.Nodup) (ht : t.Nodup) (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  refine Multiset.ext.mpr fun a => ?_
  by_cases ha : a ∈ s
  · rw [Multiset.count_eq_one_of_mem hs ha, Multiset.count_eq_one_of_mem ht ((h a).mp ha)]
  · rw [Multiset.count_eq_zero.mpr ha, Multiset.count_eq_zero.mpr (mt (h a).mpr ha)]

private lemma omega_eq_card_of_prod {f : (ZMod 2)[X]} {G : Finset ((ZMod 2)[X])}
    (hf : f = ∏ g ∈ G, g) (hG : ∀ g ∈ G, g.Monic ∧ Irreducible g) :
    omega f = G.card := by
  classical
  have hfac : UniqueFactorizationMonoid.normalizedFactors f = G.val := by
    rw [hf]
    clear hf
    induction G using Finset.induction_on with
    | empty => simp
    | insert g s hgs ih =>
      have hG' : ∀ x ∈ s, x.Monic ∧ Irreducible x := fun x hx => hG x (Finset.mem_insert_of_mem hx)
      have hgs' := hG g (Finset.mem_insert_self g s)
      have hs0 : (∏ x ∈ s, x) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun x hx => (hG' x hx).1.ne_zero
      rw [Finset.prod_insert hgs,
        UniqueFactorizationMonoid.normalizedFactors_mul hgs'.2.ne_zero hs0,
        ih hG', UniqueFactorizationMonoid.normalizedFactors_irreducible hgs'.2,
        hgs'.1.normalize_eq_self, Finset.insert_val_of_notMem hgs,
        Multiset.singleton_add]
  simp only [omega, hfac, Multiset.toFinset_card_of_nodup G.nodup, Finset.card_def]

lemma omega_le_natDegree {f : (ZMod 2)[X]} (hf : f ≠ 0) : omega f ≤ f.natDegree := by
  classical
  have hf_assoc := UniqueFactorizationMonoid.prod_normalizedFactors hf
  have hdeg_fac : (UniqueFactorizationMonoid.normalizedFactors f).prod.natDegree = f.natDegree := by
    rcases hf_assoc with ⟨u, hu⟩
    have hp_nz : (UniqueFactorizationMonoid.normalizedFactors f).prod ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hu
      exact hf hu.symm
    conv_rhs => rw [← hu]
    rw [Polynomial.natDegree_mul hp_nz u.ne_zero, Polynomial.natDegree_eq_zero_of_isUnit u.isUnit,
      add_zero]
  have hcard_le : omega f ≤ (UniqueFactorizationMonoid.normalizedFactors f).card := by
    simpa [omega] using Multiset.toFinset_card_le (UniqueFactorizationMonoid.normalizedFactors f)
  have hnz : (0 : (ZMod 2)[X]) ∉ UniqueFactorizationMonoid.normalizedFactors f := fun h =>
    (UniqueFactorizationMonoid.irreducible_of_normalized_factor 0 h).ne_zero rfl
  have hsum_gen : ∀ (t : Multiset (ZMod 2)[X]), (∀ g ∈ t, 1 ≤ g.natDegree) →
      t.card ≤ (Multiset.map Polynomial.natDegree t).sum := by
    intro t ht
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha : 1 ≤ a.natDegree := ht a (Multiset.mem_cons_self a s)
      have hs := ih fun g hg => ht g (Multiset.mem_cons_of_mem hg)
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      omega
  have hsum : (UniqueFactorizationMonoid.normalizedFactors f).card ≤
      (Multiset.map Polynomial.natDegree (UniqueFactorizationMonoid.normalizedFactors f)).sum :=
    hsum_gen _ fun g hg =>
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg).natDegree_pos
  rw [← hdeg_fac, Polynomial.natDegree_multiset_prod _ hnz]
  exact hcard_le.trans hsum

private lemma sign_of_orbit_partition {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (τ : Equiv.Perm α) (G : Finset ι) (S : ι → Finset α)
    (hne : ∀ a ∈ G, (S a).Nonempty)
    (hdisj : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → Disjoint (S a) (S b))
    (huniv : G.biUnion S = Finset.univ)
    (hinv : ∀ a ∈ G, ∀ i ∈ S a, τ i ∈ S a)
    (htrans : ∀ a ∈ G, ∀ i ∈ S a, ∀ j ∈ S a, ∃ m : ℕ, (τ ^ m) i = j) :
    (τ.sign : ℤ) = (-1 : ℤ) ^ (Fintype.card α - G.card) := by
  induction G using Finset.induction_on generalizing α τ with
  | empty =>
    have hempty : IsEmpty α := by
      refine ⟨fun x => ?_⟩
      have hx : x ∈ (∅ : Finset ι).biUnion S := by rw [huniv]; exact Finset.mem_univ x
      simp at hx
    have hτ : τ = 1 := Equiv.Perm.ext fun x => (IsEmpty.false x).elim
    simp [hτ, Fintype.card_eq_zero]
  | insert a G' ha ih =>
    have ha_mem := Finset.mem_insert_self a G'
    have hG' : ∀ b ∈ G', (S b).Nonempty := fun b hb => hne b (Finset.mem_insert_of_mem hb)
    have hdisj' : ∀ b ∈ G', ∀ c ∈ G', b ≠ c → Disjoint (S b) (S c) :=
      fun b hb c hc hbc => hdisj b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc
    have hinv_a : ∀ i, τ i ∈ S a ↔ i ∈ S a := by
      have himg_sub : (S a).image τ ⊆ S a :=
        Finset.image_subset_iff.mpr fun i hi => hinv a ha_mem i hi
      have himg_eq : (S a).image τ = S a :=
        Finset.eq_of_subset_of_card_le himg_sub
          (by rw [Finset.card_image_of_injective _ τ.injective])
      intro i
      constructor
      · intro hτi
        rw [← himg_eq, Finset.mem_image] at hτi
        obtain ⟨j, hj, hji⟩ := hτi
        exact (τ.injective hji) ▸ hj
      · exact hinv a ha_mem i
    let τ₁ : Equiv.Perm { x : α // x ∈ S a } := τ.subtypePerm hinv_a
    let τ₂ : Equiv.Perm { x : α // x ∉ S a } := τ.subtypePerm fun x => not_congr (hinv_a x)
    have hpow1 : ∀ (k : ℕ) (z : { x : α // x ∈ S a }), ((τ₁ ^ k) z).1 = (τ ^ k) z.1 := by
      intro k z
      simp [τ₁, Equiv.Perm.subtypePerm_pow]
    have hsign_split : τ.sign = τ₁.sign * τ₂.sign := by
      have hcongr : τ = (Equiv.Perm.ofSubtype τ₁) * (Equiv.Perm.ofSubtype τ₂) := by
        ext x
        by_cases hx : x ∈ S a
        · have h2 : (Equiv.Perm.ofSubtype τ₂) x = x :=
            Equiv.Perm.ofSubtype_apply_of_not_mem τ₂ (not_not.mpr hx)
          rw [Equiv.Perm.mul_apply, h2]
          exact (Equiv.Perm.ofSubtype_apply_of_mem τ₁ hx).symm
        · have h2 : (Equiv.Perm.ofSubtype τ₂) x = τ x := Equiv.Perm.ofSubtype_apply_of_mem τ₂ hx
          have hτx : τ x ∉ S a := fun h => hx ((hinv_a x).mp h)
          have h1 : (Equiv.Perm.ofSubtype τ₁) (τ x) = τ x :=
            Equiv.Perm.ofSubtype_apply_of_not_mem τ₁ hτx
          rw [Equiv.Perm.mul_apply, h2, h1]
      rw [hcongr, Equiv.Perm.sign_mul, Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_ofSubtype]
    have hτ₁_sign : (τ₁.sign : ℤ) = (-1 : ℤ) ^ ((S a).card - 1) := by
      by_cases h1 : (S a).card = 1
      · obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp h1
        have hsub : Subsingleton { x : α // x ∈ S a } := ⟨fun u v => by
          apply Subtype.ext
          have hu : u.1 = x0 := Finset.mem_singleton.mp (hx0 ▸ u.2)
          have hv : v.1 = x0 := Finset.mem_singleton.mp (hx0 ▸ v.2)
          exact hu.trans hv.symm⟩
        have hτ1 : τ₁ = 1 := Equiv.Perm.ext fun _ => Subsingleton.elim _ _
        simp [hτ1, h1]
      · have hcard_ge : 1 < (S a).card := by
          have := (hne a ha_mem).card_pos
          omega
        have hfix_pow : ∀ (z : { x : α // x ∈ S a }), τ₁ z = z → ∀ k : ℕ, (τ₁ ^ k) z = z := by
          intro z hfix k
          induction k with
          | zero => rfl
          | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, ihk, hfix]
        have hcyc : τ₁.IsCycle := by
          obtain ⟨x0, hx0⟩ := hne a ha_mem
          refine ⟨⟨x0, hx0⟩, ?_, ?_⟩
          · intro hfix
            obtain ⟨y0, hy0, hyne⟩ := Finset.exists_mem_ne hcard_ge x0
            obtain ⟨m, hm⟩ := htrans a ha_mem x0 hx0 y0 hy0
            have hval : (τ ^ m) x0 = x0 := by rw [← hpow1 m ⟨x0, hx0⟩, hfix_pow _ hfix m]
            exact hyne (hm.symm.trans hval)
          · intro u _
            obtain ⟨m, hm⟩ := htrans a ha_mem x0 hx0 u.1 u.2
            refine ⟨(m : ℤ), ?_⟩
            rw [zpow_natCast]
            exact Subtype.ext (by rw [hpow1, hm])
        have hsupp : τ₁.support = Finset.univ := by
          ext u
          simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
          intro hfix
          obtain ⟨y0, hy0, hyne⟩ := Finset.exists_mem_ne hcard_ge u.1
          obtain ⟨m, hm⟩ := htrans a ha_mem u.1 u.2 y0 hy0
          have hval : (τ ^ m) u.1 = u.1 := by rw [← hpow1 m u, hfix_pow _ hfix m]
          exact hyne (hm.symm.trans hval)
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (hne a ha_mem).card_pos.ne'
        rw [hcyc.sign, hsupp, Finset.card_univ, Fintype.card_coe, hn]
        simp [pow_succ]
    let S' : ι → Finset { x : α // x ∉ S a } := fun b => (S b).subtype (fun x => x ∉ S a)
    have hne' : ∀ b ∈ G', (S' b).Nonempty := by
      intro b hb
      obtain ⟨x, hx⟩ := hne b (Finset.mem_insert_of_mem hb)
      have hxa : x ∉ S a := by
        have hne_ba : a ≠ b := fun h => ha (h ▸ hb)
        exact fun h => Finset.disjoint_left.mp (hdisj a ha_mem b (Finset.mem_insert_of_mem hb) hne_ba) h hx
      exact ⟨⟨x, hxa⟩, Finset.mem_subtype.mpr hx⟩
    have hdisjS' : ∀ b ∈ G', ∀ c ∈ G', b ≠ c → Disjoint (S' b) (S' c) := by
      intro b hb c hc hbc
      rw [Finset.disjoint_left]
      intro x hxb hxc
      exact Finset.disjoint_left.mp (hdisj' b hb c hc hbc)
        (Finset.mem_subtype.mp hxb) (Finset.mem_subtype.mp hxc)
    have huniv' : G'.biUnion S' = Finset.univ := by
      ext ⟨x, hxa⟩
      simp only [Finset.mem_univ, iff_true]
      have hx : x ∈ (insert a G').biUnion S := by rw [huniv]; exact Finset.mem_univ x
      rcases Finset.mem_biUnion.mp hx with ⟨b, hb, hxb⟩
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact False.elim (hxa hxb)
      · exact Finset.mem_biUnion.mpr ⟨b, hb', Finset.mem_subtype.mpr hxb⟩
    have hinv' : ∀ b ∈ G', ∀ i ∈ S' b, τ₂ i ∈ S' b := by
      intro b hb i hi
      rw [Finset.mem_subtype] at hi ⊢
      exact hinv b (Finset.mem_insert_of_mem hb) i.1 hi
    have htrans' : ∀ b ∈ G', ∀ i ∈ S' b, ∀ j ∈ S' b, ∃ m : ℕ, (τ₂ ^ m) i = j := by
      intro b hb i hi j hj
      rw [Finset.mem_subtype] at hi hj
      obtain ⟨m, hm⟩ := htrans b (Finset.mem_insert_of_mem hb) i.1 hi j.1 hj
      exact ⟨m, Subtype.ext (by simpa [τ₂, Equiv.Perm.subtypePerm_pow] using hm)⟩
    have ih2 := ih τ₂ S' hne' hdisjS' huniv' hinv' htrans'
    have hcard_compl : Fintype.card { x : α // x ∉ S a } + (S a).card = Fintype.card α := by
      have hc := Fintype.card_subtype_compl (fun x => x ∈ S a)
      rw [Fintype.card_coe] at hc
      have hle : (S a).card ≤ Fintype.card α := by
        simpa [Fintype.card_coe] using Finset.card_le_univ (S a)
      omega
    have hG'_le : G'.card ≤ Fintype.card { x : α // x ∉ S a } := by
      have hinj : Function.Injective (fun b : { b // b ∈ G' } => (hne' b.1 b.2).choose) := by
        intro ⟨b1, hb1⟩ ⟨b2, hb2⟩ h
        by_contra hne_b
        have hne_val : b1 ≠ b2 := fun h' => hne_b (Subtype.ext h')
        have h1 : (hne' b1 hb1).choose ∈ S' b1 := (hne' b1 hb1).choose_spec
        have h2 : (hne' b2 hb2).choose ∈ S' b2 := (hne' b2 hb2).choose_spec
        change (hne' b1 hb1).choose = (hne' b2 hb2).choose at h
        rw [h] at h1
        exact Finset.disjoint_left.mp (hdisjS' b1 hb1 b2 hb2 hne_val) h1 h2
      simpa using Fintype.card_le_of_injective _ hinj
    have hSa_pos : 1 ≤ (S a).card := (hne a ha_mem).card_pos
    have hcard_ins : (insert a G').card = G'.card + 1 := Finset.card_insert_of_notMem ha
    rw [hsign_split, Units.val_mul, hτ₁_sign, ih2, ← pow_add, hcard_ins]
    congr 1
    omega

private lemma prod_Ioi_symm_perm {d : ℕ} {R : Type*} [CommMonoid R] (σ : Equiv.Perm (Fin d))
    {f : Fin d → Fin d → R} (hf : ∀ i j, f i j = f j i) :
    ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, f (σ j) (σ i) =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, f j i := by
  classical
  have hL := Finset.prod_sigma' (Finset.univ : Finset (Fin d)) Finset.Ioi (fun i j => f (σ j) (σ i))
  have hR := Finset.prod_sigma' (Finset.univ : Finset (Fin d)) Finset.Ioi (fun i j => f j i)
  change (Finset.univ : Finset (Fin d)).prod (fun i => ∏ j ∈ Finset.Ioi i, f (σ j) (σ i)) =
    (Finset.univ : Finset (Fin d)).prod (fun i => ∏ j ∈ Finset.Ioi i, f j i)
  rw [hL, hR]
  set D := (Finset.univ : Finset (Fin d)).sigma Finset.Ioi
  let φ : Sigma (fun _ : Fin d => Fin d) → Sigma (fun _ : Fin d => Fin d) :=
    fun x => ⟨σ x.1 ⊓ σ x.2, σ x.1 ⊔ σ x.2⟩
  have hφD : D.image φ = D := by
    ext ⟨x1, x2⟩
    suffices (∃ a, ∃ b ∈ Finset.Ioi a, σ a ⊓ σ b = x1 ∧ σ a ⊔ σ b = x2) ↔ x2 ∈ Finset.Ioi x1 by
      simpa [D, φ]
    refine ⟨?_, fun hlt => ?_⟩
    · rintro ⟨i, j, hij, rfl, rfl⟩
      rw [Finset.mem_Ioi] at hij ⊢
      exact inf_le_sup.lt_of_ne <| by simp [hij.ne]
    · rw [Finset.mem_Ioi] at hlt
      obtain hlt' | hle := lt_or_ge (σ.symm x1) (σ.symm x2)
      · refine ⟨σ.symm x1, σ.symm x2, Finset.mem_Ioi.mpr hlt', ?_, ?_⟩
        · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, inf_of_le_left hlt.le]
        · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, sup_of_le_right hlt.le]
      · refine ⟨σ.symm x2, σ.symm x1, Finset.mem_Ioi.mpr
          (hle.lt_of_ne (fun h => hlt.ne (σ.symm.injective h.symm))), ?_, ?_⟩
        · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, inf_of_le_right hlt.le]
        · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, sup_of_le_left hlt.le]
  nth_rw 2 [← hφD]
  rw [Finset.prod_image fun x hx y hy => Finset.injOn_of_card_image_eq (by rw [hφD]) hx hy]
  refine Finset.prod_congr rfl fun ⟨i, j⟩ _ => ?_
  dsimp [φ]
  rcases le_or_gt (σ i) (σ j) with h | h
  · rw [sup_of_le_right h, inf_of_le_left h]
  · rw [sup_of_le_left h.le, inf_of_le_right h.le, hf]

private lemma prod_Ioi_sub_perm {d : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin d))
    (v : Fin d → R) :
    ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (v (σ j) - v (σ i)) =
      ((σ.sign : ℤ) : R) * ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
  have hflip : ∀ w : Fin d → R,
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (w j - w i) =
        ∏ j : Fin d, ∏ i ∈ Finset.Iio j, (w j - w i) := fun w => Finset.prod_comm' (by simp)
  rw [hflip (fun i => v (σ i)), hflip v]
  exact Equiv.Perm.prod_Iio_comp_eq_sign_mul_prod σ (f := fun i j => v j - v i) (fun i j => by ring)

private lemma two_mul_sum_range_sub (d : ℕ) :
    2 * ∑ x ∈ Finset.range d, (d - 1 - x) = d * (d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero, Nat.add_sub_cancel]
    have hcongr : ∑ x ∈ Finset.range d, (d - (x + 1)) = ∑ x ∈ Finset.range d, (d - 1 - x) :=
      Finset.sum_congr rfl fun x _ => by omega
    rw [mul_add, hcongr, ih]
    cases d with
    | zero => simp
    | succ d => simp only [Nat.add_sub_cancel]; ring

private lemma card_fin_pairs_lt (d : ℕ) :
    ((Finset.univ : Finset (Fin d)).sigma Finset.Ioi).card = d * (d - 1) / 2 := by
  rw [Finset.card_sigma]
  have hIoi : ∀ i : Fin d, (Finset.Ioi i).card = d - 1 - i.1 := by
    intro i
    have hmap : (Finset.Ioi i).image (Fin.val : Fin d → ℕ) = Finset.Ico (i.1 + 1) d := by
      ext k
      simp only [Finset.mem_image, Finset.mem_Ioi, Finset.mem_Ico]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Fin.lt_def.mp hj, j.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨k, h2⟩, Fin.lt_def.mpr h1, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hmap, Nat.card_Ico]
    omega
  simp_rw [hIoi]
  rw [Fin.sum_univ_eq_sum_range (fun k => d - 1 - k)]
  exact (Nat.div_eq_of_eq_mul_right zero_lt_two (two_mul_sum_range_sub d).symm).symm

private lemma discr_map_via_res {R L : Type*} [CommRing R] [Nontrivial R] [Field L] [CharZero L]
    (φ : R →+* L) {F : R[X]} (hFm : F.Monic) (hd : 0 < F.natDegree) :
    (F.map φ).discr = φ F.discr := by
  let FL := F.map φ
  have hFL_monic : FL.Monic := hFm.map φ
  have hFL_deg : FL.natDegree = F.natDegree := hFm.natDegree_map φ
  have hFL_pos : 0 < FL.degree := by
    rw [Polynomial.degree_eq_natDegree hFL_monic.ne_zero, hFL_deg]
    exact Nat.cast_pos.mpr hd
  have hF_pos : 0 < F.degree := by
    rw [Polynomial.degree_eq_natDegree hFm.ne_zero]
    exact Nat.cast_pos.mpr hd
  have hrdL := Polynomial.resultant_deriv hFL_pos
  have hrdR := Polynomial.resultant_deriv hF_pos
  rw [hFL_deg, hFL_monic.leadingCoeff, mul_one] at hrdL
  rw [hFm.leadingCoeff, mul_one] at hrdR
  have hc := congrArg φ hrdR
  rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map, map_mul, map_pow, map_neg,
    map_one] at hc
  change FL.resultant FL.derivative F.natDegree (F.natDegree - 1) =
    (-1 : L) ^ (F.natDegree * (F.natDegree - 1) / 2) * φ F.discr at hc
  rw [hrdL] at hc
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hc

private lemma roots_fin_prod_X_sub_C {d : ℕ} {R : Type*} [CommRing R] [IsDomain R] (v : Fin d → R) :
    (∏ i : Fin d, (X - C (v i))).roots = (Finset.univ : Finset (Fin d)).val.map v := by
  have h : (∏ i : Fin d, (X - C (v i))) =
      (((Finset.univ : Finset (Fin d)).val.map v).map (fun a => X - C a)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [h, Polynomial.roots_multiset_prod_X_sub_C]

private lemma derivative_finset_prod_X_sub_C {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]
    (s : Finset ι) (v : ι → R) :
    (∏ i ∈ s, (X - C (v i))).derivative = ∑ j ∈ s, ∏ k ∈ s.erase j, (X - C (v k)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his, Polynomial.derivative_mul, ih, Polynomial.derivative_X_sub_C,
      one_mul, Finset.sum_insert his, Finset.erase_insert his, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : j ≠ i := fun h => his (h ▸ hj)
    rw [Finset.erase_insert_of_ne hij.symm, Finset.prod_insert (fun h => his (Finset.erase_subset _ _ h))]

private lemma discr_eq_vandermonde_sq {d : ℕ} (hd : 0 < d) {F : ℤ[X]} (hFm : F.Monic)
    (hFd : F.natDegree = d) {L : Type*} [Field L] [Algebra ℤ L] [CharZero L]
    {r : Fin d → NumberField.RingOfIntegers L}
    (hprod : F.map (algebraMap ℤ L) =
      ∏ i : Fin d, (X - C (algebraMap (NumberField.RingOfIntegers L) L (r i)))) :
    algebraMap ℤ (NumberField.RingOfIntegers L) F.discr =
      (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (r j - r i)) ^ 2 := by
  let rL : Fin d → L := fun i => algebraMap (NumberField.RingOfIntegers L) L (r i)
  let FL : L[X] := F.map (algebraMap ℤ L)
  have hFL_def : FL = F.map (algebraMap ℤ L) := rfl
  have hFL_deg : FL.natDegree = d := by
    rw [hFL_def, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), hFd]
  have hFL_monic : FL.Monic := hFm.map _
  have hFL_pos : 0 < FL.degree := by
    rw [Polynomial.degree_eq_natDegree hFL_monic.ne_zero, hFL_deg]
    exact Nat.cast_pos.mpr hd
  have hres_deriv := Polynomial.resultant_deriv hFL_pos
  rw [hFL_deg, hFL_monic.leadingCoeff, mul_one] at hres_deriv
  have hdiscr_map : FL.discr = algebraMap ℤ L F.discr :=
    discr_map_via_res (algebraMap ℤ L) hFm (hFd ▸ hd)
  have hroots : FL.roots = (Finset.univ : Finset (Fin d)).val.map rL := by
    rw [hFL_def, hprod]
    exact roots_fin_prod_X_sub_C rL
  have hFL_splits : FL.Splits := by
    rw [hFL_def, hprod]
    exact Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C _
  have hderiv_deg : FL.derivative.natDegree ≤ d - 1 := by
    have h := Polynomial.natDegree_derivative_le FL
    rwa [hFL_deg] at h
  have hres_eval := Polynomial.resultant_eq_prod_eval FL FL.derivative (d - 1)
    hderiv_deg hFL_splits
  rw [hFL_monic.leadingCoeff, one_pow, one_mul, hFL_deg, hroots, Multiset.map_map,
    ← Finset.prod_eq_multiset_prod] at hres_eval
  have heval_i : ∀ i : Fin d, FL.derivative.eval (rL i) =
      ∏ j ∈ Finset.univ.erase i, (rL i - rL j) := by
    intro i
    have hderiv_prod : FL.derivative = ∑ j : Fin d, ∏ k ∈ Finset.univ.erase j, (X - C (rL k)) := by
      rw [hFL_def, hprod]
      exact derivative_finset_prod_X_sub_C Finset.univ rL
    rw [hderiv_prod, Polynomial.eval_finsetSum, Finset.sum_eq_single i]
    · simp [Polynomial.eval_prod]
    · intro j _ hji
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (by simp)
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  simp_rw [Function.comp_apply, heval_i] at hres_eval
  have hpair : ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (rL i - rL j) =
      (-1 : L) ^ (d * (d - 1) / 2) * (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (rL j - rL i)) ^ 2 := by
    have hsplit : ∀ i : Fin d,
        ∏ j ∈ Finset.univ.erase i, (rL i - rL j) =
          (∏ j ∈ Finset.Iio i, (rL i - rL j)) * (∏ j ∈ Finset.Ioi i, (rL i - rL j)) := by
      intro i
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
        rw [Finset.mem_Iio] at hj1; rw [Finset.mem_Ioi] at hj2; exact not_lt.mpr hj2.le hj1)]
      congr 1
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi]
      exact ne_iff_lt_or_gt
    simp_rw [hsplit, Finset.prod_mul_distrib]
    have hcomm : ∏ i : Fin d, ∏ j ∈ Finset.Iio i, (rL i - rL j) =
        ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (rL j - rL i) :=
      (Finset.prod_comm' (by simp)).symm
    rw [hcomm, ← Finset.prod_mul_distrib]
    have hneg : ∀ i : Fin d,
        (∏ j ∈ Finset.Ioi i, (rL j - rL i)) * (∏ j ∈ Finset.Ioi i, (rL i - rL j)) =
          (∏ j ∈ Finset.Ioi i, (-1 : L)) * (∏ j ∈ Finset.Ioi i, (rL j - rL i) ^ 2) := by
      intro i
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by ring
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    · simp_rw [Finset.prod_pow_eq_pow_sum, ← Finset.card_sigma, card_fin_pairs_lt]
    · simp only [Finset.prod_pow]
  rw [hres_deriv, hdiscr_map] at hres_eval
  have hsq_L : algebraMap ℤ L F.discr = (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (rL j - rL i)) ^ 2 := by
    have hsgn : (-1 : L) ^ (d * (d - 1) / 2) * (-1 : L) ^ (d * (d - 1) / 2) = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    have hc := congrArg ((-1 : L) ^ (d * (d - 1) / 2) * ·) hres_eval
    rw [hpair, ← mul_assoc, ← mul_assoc, hsgn, one_mul, one_mul] at hc
    exact hc
  apply NumberField.RingOfIntegers.coe_injective
  have hLHS : (algebraMap (NumberField.RingOfIntegers L) L)
      (algebraMap ℤ (NumberField.RingOfIntegers L) F.discr) = algebraMap ℤ L F.discr := by
    simp
  rw [hLHS, hsq_L]
  push_cast [rL]
  rfl

private lemma orbit_partition_sign {d : ℕ} {k : Type*} [Field k] [CharP k 2]
    (φ : ZMod 2 →+* k) {f : (ZMod 2)[X]} (hf_monic : f.Monic) (hf_sep : f.Separable)
    {r_q : Fin d → k} (hf_k_prod : f.map φ = ∏ i : Fin d, (X - C (r_q i)))
    (τ : Equiv.Perm (Fin d)) (htau_q : ∀ i : Fin d, r_q (τ i) = (r_q i) ^ 2) :
    (τ.sign : ℤ) = (-1 : ℤ) ^ (d - omega f) := by
  classical
  have hqr_inj : Function.Injective r_q := by
    have hnodup : (f.map φ).roots.Nodup := Polynomial.nodup_roots hf_sep.map
    rw [hf_k_prod, roots_fin_prod_X_sub_C] at hnodup
    intro i j hij
    by_contra hne
    have hne' : j ≠ i := fun h => hne h.symm
    have hc : Multiset.count (r_q i) ((Finset.univ : Finset (Fin d)).val.map r_q) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp hnodup (r_q i)
    have hle : 2 ≤ Multiset.count (r_q i) ((Finset.univ : Finset (Fin d)).val.map r_q) := by
      have heq_f : (Finset.univ : Finset (Fin d)).val = i ::ₘ j ::ₘ ((Finset.univ.erase i).erase j).val := by
        rw [← Finset.insert_val_of_notMem (Finset.notMem_erase j _), Finset.insert_erase
          (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ j⟩),
          ← Finset.insert_val_of_notMem (Finset.notMem_erase i _), Finset.insert_erase (Finset.mem_univ i)]
      rw [heq_f, Multiset.map_cons, Multiset.map_cons, Multiset.count_cons_self, hij,
        Multiset.count_cons_self]
      omega
    omega
  let G := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  have hf_prod_G : f = ∏ g ∈ G, g := by
    have hnodup_f : (UniqueFactorizationMonoid.normalizedFactors f).Nodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf_monic.ne_zero).mp
        hf_sep.squarefree
    have hprod_m := UniqueFactorizationMonoid.prod_normalizedFactors hf_monic.ne_zero
    have hunit : Associated (∏ g ∈ G, g) f := by
      have hval : (UniqueFactorizationMonoid.normalizedFactors f).dedup = G.val := rfl
      rw [Finset.prod_eq_multiset_prod, ← hval, hnodup_f.dedup]
      simpa using hprod_m
    have hG_monic : ∀ g ∈ G, g.Monic := by
      intro g hg
      rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf_monic.ne_zero] at hg
      exact hg.2.1
    exact Polynomial.eq_of_monic_of_associated
      hf_monic (Polynomial.monic_prod_of_monic G (fun g => g) hG_monic) hunit.symm
  have hG_spec : ∀ g ∈ G, g.Monic ∧ Irreducible g := by
    intro g hg
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf_monic.ne_zero] at hg
    exact ⟨hg.2.1, hg.1⟩
  have homega : omega f = G.card := omega_eq_card_of_prod hf_prod_G hG_spec
  let S : (ZMod 2)[X] → Finset (Fin d) :=
    fun g => Finset.univ.filter fun i => (g.map φ).eval (r_q i) = 0
  have hS_prod : ∀ g ∈ G, g.map φ = ∏ i ∈ S g, (X - C (r_q i)) := by
    intro g hg
    have hgdvd : g ∣ f := hf_prod_G ▸ Finset.dvd_prod_of_mem _ hg
    have hgdvd_k : g.map φ ∣ f.map φ := Polynomial.map_dvd φ hgdvd
    have hf_splits : (f.map φ).Splits := by
      rw [hf_k_prod]
      exact Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _
    have hgk_splits : (g.map φ).Splits :=
      Polynomial.Splits.of_dvd hf_splits (hf_monic.map φ).ne_zero hgdvd_k
    have hgk_nodup : (g.map φ).roots.Nodup :=
      Polynomial.nodup_roots ((hf_sep.map).of_dvd hgdvd_k)
    have hroots_g : (g.map φ).roots = (S g).val.map r_q := by
      refine multiset_eq_of_nodup hgk_nodup ((S g).nodup.map hqr_inj) fun a => ?_
      constructor
      · intro ha
        have ha_f : a ∈ (f.map φ).roots := by
          rw [Polynomial.mem_roots (hf_monic.map φ).ne_zero, Polynomial.IsRoot.def]
          obtain ⟨u, hu⟩ := hgdvd_k
          rw [hu, Polynomial.eval_mul, Polynomial.isRoot_of_mem_roots ha, zero_mul]
        rw [hf_k_prod, roots_fin_prod_X_sub_C, Multiset.mem_map] at ha_f
        obtain ⟨i, _, hiq⟩ := ha_f
        have hiS : i ∈ S g := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hiq]
          exact Polynomial.isRoot_of_mem_roots ha
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_def.mp hiS, hiq⟩
      · rintro hmem
        rw [Multiset.mem_map] at hmem
        obtain ⟨i, hiS, rfl⟩ := hmem
        rw [Polynomial.mem_roots ((hG_spec g hg).1.map φ).ne_zero, Polynomial.IsRoot.def]
        exact (Finset.mem_filter.mp (Finset.mem_def.mpr hiS)).2
    rw [hgk_splits.eq_prod_roots, hroots_g, ((hG_spec g hg).1.map φ).leadingCoeff,
      Polynomial.C_1, one_mul, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hne : ∀ g ∈ G, (S g).Nonempty := by
    intro g hg
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 : g.map φ = 1 := by rw [hS_prod g hg, hemp, Finset.prod_empty]
    have hdeg0 : g.natDegree = 0 := by
      rw [← Polynomial.natDegree_map_eq_of_injective φ.injective, h1, Polynomial.natDegree_one]
    have hg1 : g = 1 := (hG_spec g hg).1.natDegree_eq_zero.mp hdeg0
    exact not_irreducible_one (hg1 ▸ (hG_spec g hg).2)
  have hdisj : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → Disjoint (S g₁) (S g₂) := by
    intro g₁ hg₁ g₂ hg₂ hne12
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have hcop12 : IsCoprime g₁ g₂ := by
      have hndvd : ¬ g₁ ∣ g₂ := by
        intro hdvd
        rcases (hG_spec g₂ hg₂).2.dvd_iff.mp hdvd with hunit | hassoc
        · exact (hG_spec g₁ hg₁).2.not_isUnit hunit
        · exact hne12 (Polynomial.eq_of_monic_of_associated (hG_spec g₁ hg₁).1 (hG_spec g₂ hg₂).1 hassoc.symm)
      have hrel := (hG_spec g₁ hg₁).2.isRelPrime_iff_not_dvd.mpr hndvd
      exact EuclideanDomain.gcd_isUnit_iff.mp
        (hrel (EuclideanDomain.gcd_dvd_left g₁ g₂) (EuclideanDomain.gcd_dvd_right g₁ g₂))
    have hcop_k : IsCoprime (g₁.map φ) (g₂.map φ) := hcop12.map (Polynomial.mapRingHom φ)
    have hdvd1 : X - C (r_q i) ∣ g₁.map φ := by
      rw [hS_prod g₁ hg₁]
      exact Finset.dvd_prod_of_mem _ hi1
    have hdvd2 : X - C (r_q i) ∣ g₂.map φ := by
      rw [hS_prod g₂ hg₂]
      exact Finset.dvd_prod_of_mem _ hi2
    have hdvd_one : X - C (r_q i) ∣ 1 := (hcop_k.isUnit_of_dvd' hdvd1 hdvd2).dvd
    have hdeg0 : (X - C (r_q i)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd_one)
    simp at hdeg0
  have huniv : G.biUnion S = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    have h0 : (f.map φ).eval (r_q i) = 0 := by
      rw [hf_k_prod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hf_prod_G, Polynomial.map_prod, Polynomial.eval_prod] at h0
    obtain ⟨g, hg, hgi⟩ := Finset.prod_eq_zero_iff.mp h0
    exact ⟨g, hg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩⟩
  have hfr_eval : ∀ (p : (ZMod 2)[X]) (x : k), (p.map φ).eval (x ^ 2) = ((p.map φ).eval x) ^ 2 := by
    intro p x
    have hpow2 : ∀ (c : ZMod 2), (φ c) ^ 2 = φ c := fun c => by
      have hc : c = 0 ∨ c = 1 := by revert c; decide
      rcases hc with rfl | rfl <;> simp
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_map,
      Polynomial.eval₂_eq_sum_range, CharTwo.sum_sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, hpow2, ← pow_mul, ← pow_mul, mul_comm 2 i]
  have hinv : ∀ g ∈ G, ∀ i ∈ S g, τ i ∈ S g := by
    intro g hg i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [htau_q i, hfr_eval, hi.2, zero_pow two_ne_zero]
  have htrans : ∀ g ∈ G, ∀ i ∈ S g, ∀ j ∈ S g, ∃ m : ℕ, (τ ^ m) i = j := by
    intro g hg i hi j hj
    let O : Finset (Fin d) := Set.Finite.toFinset (Set.toFinite { x : Fin d | ∃ m : ℕ, (τ ^ m) i = x })
    have hmem_O : ∀ x, x ∈ O ↔ ∃ m : ℕ, (τ ^ m) i = x := fun x => Set.Finite.mem_toFinset _
    have hiO : i ∈ O := (hmem_O i).mpr ⟨0, rfl⟩
    have h_all : ∀ m : ℕ, (τ ^ m) i ∈ S g := by
      intro m
      induction m with
      | zero => exact hi
      | succ m ihm =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hinv g hg _ ihm
    have hO_sub : O ⊆ S g := by
      intro x hx
      obtain ⟨m, rfl⟩ := (hmem_O x).mp hx
      exact h_all m
    have hO_inv : O.image τ = O := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun x hx => ?_)
        (by rw [Finset.card_image_of_injective _ τ.injective])
      obtain ⟨m, rfl⟩ := (hmem_O x).mp hx
      exact (hmem_O _).mpr ⟨m + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    let h : k[X] := ∏ x ∈ O, (X - C (r_q x))
    have hh_monic : h.Monic :=
      Polynomial.monic_prod_of_monic O (fun x => X - C (r_q x)) fun _ _ => Polynomial.monic_X_sub_C _
    have hh_frob : h.map (frobenius k 2) = h := by
      dsimp [h]
      rw [Polynomial.map_prod]
      have hterm : ∀ x : Fin d, (X - C (r_q x)).map (frobenius k 2) = X - C (r_q (τ x)) := by
        intro x
        simp [frobenius_def, htau_q x]
      simp_rw [hterm]
      conv_rhs => rw [← hO_inv]
      rw [Finset.prod_image (fun a _ b _ hab => τ.injective hab)]
    have hcoeff_sq : ∀ n : ℕ, h.coeff n = 0 ∨ h.coeff n = 1 := by
      intro n
      have hc : (h.coeff n) ^ 2 = h.coeff n := by
        have := congrArg (fun p : k[X] => p.coeff n) hh_frob
        simpa [Polynomial.coeff_map, frobenius_def] using this
      have hfac : h.coeff n * (h.coeff n - 1) = 0 := by linear_combination hc
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    let h0 : (ZMod 2)[X] :=
      ∑ n ∈ Finset.range (h.natDegree + 1), C (if h.coeff n = 0 then (0 : ZMod 2) else 1) * X ^ n
    have hh0_map : h0.map φ = h := by
      apply Polynomial.ext
      intro n
      rw [Polynomial.coeff_map]
      dsimp [h0]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      split_ifs with hn hcz
      · rw [map_zero]
        exact hcz.symm
      · rw [map_one]
        exact (hcoeff_sq n).resolve_left hcz |>.symm
      · rw [map_zero]
        rw [Finset.mem_range] at hn
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have hh0_monic : h0.Monic := by
      rw [← Polynomial.monic_map_iff (f := φ)]
      rw [hh0_map]
      exact hh_monic
    have hh_dvd : h ∣ g.map φ := by
      rw [hS_prod g hg]
      exact Finset.prod_dvd_prod_of_subset O (S g) (fun x => X - C (r_q x)) hO_sub
    have hh0_dvd : h0 ∣ g := by
      rw [← Polynomial.modByMonic_eq_zero_iff_dvd hh0_monic]
      apply Polynomial.map_injective φ φ.injective
      rw [Polynomial.map_zero, Polynomial.map_modByMonic φ hh0_monic, hh0_map,
        Polynomial.modByMonic_eq_zero_iff_dvd hh_monic]
      exact hh_dvd
    have hdeg_pos : 1 ≤ h0.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective φ.injective, hh0_map]
      have hdeg_O : h.natDegree = O.card := by
        dsimp [h]
        rw [Polynomial.natDegree_prod_of_monic O (fun x => X - C (r_q x))
          fun _ _ => Polynomial.monic_X_sub_C _]
        simp
      rw [hdeg_O]
      exact Finset.card_pos.mpr ⟨i, hiO⟩
    rcases (hG_spec g hg).2.dvd_iff.mp hh0_dvd with h_unit | h_assoc
    · exfalso
      have hd0 : h0.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit h_unit
      omega
    · have hcard_eq : O.card = (S g).card := by
        have hd_eq : h.natDegree = (g.map φ).natDegree := by
          rw [← hh0_map, Polynomial.natDegree_map_eq_of_injective φ.injective,
            Polynomial.natDegree_map_eq_of_injective φ.injective]
          rcases h_assoc with ⟨u, hu⟩
          rw [← hu, Polynomial.natDegree_mul (hG_spec g hg).2.ne_zero u.ne_zero,
            Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
        have h1 : h.natDegree = O.card := by
          dsimp [h]
          rw [Polynomial.natDegree_prod_of_monic O (fun x => X - C (r_q x))
            fun _ _ => Polynomial.monic_X_sub_C _]
          simp
        have h2 : (g.map φ).natDegree = (S g).card := by
          rw [hS_prod g hg, Polynomial.natDegree_prod_of_monic (S g) (fun x => X - C (r_q x))
            fun _ _ => Polynomial.monic_X_sub_C _]
          simp
        omega
      have hO_eq : O = S g := Finset.eq_of_subset_of_card_le hO_sub hcard_eq.ge
      exact (hmem_O j).mp (hO_eq ▸ hj)
  have hτ_sign := sign_of_orbit_partition τ G S hne hdisj huniv hinv htrans
  rw [← homega, Fintype.card_fin] at hτ_sign
  exact hτ_sign

theorem stickelberger_mod_eight {f : (ZMod 2)[X]} (hf_monic : f.Monic)
    (hf_sep : f.Separable) (hd_pos : 0 < f.natDegree) {F : ℤ[X]}
    (hF_monic : F.Monic) (hF_deg : F.natDegree = f.natDegree)
    (hF_map : F.map (Int.castRingHom (ZMod 2)) = f)
    (hdiscr8 : (F.discr : ZMod 8) = 1) :
    Even (f.natDegree - omega f) := by
  classical
  set d := f.natDegree
  have hF_discr_odd : Odd F.discr := by
    have h8 : (8 : ℤ) ∣ F.discr - 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (F.discr - 1) 8).mp (by push_cast; rw [hdiscr8, sub_self])
    obtain ⟨m, hm⟩ := h8
    exact ⟨4 * m, by omega⟩
  have hF_discr_ne : F.discr ≠ 0 := fun h => by simp [h] at hF_discr_odd
  let FQ : ℚ[X] := F.map (algebraMap ℤ ℚ)
  have hFQ_def : FQ = F.map (algebraMap ℤ ℚ) := rfl
  have hFQ_monic : FQ.Monic := hF_monic.map _
  have hFQ_deg : FQ.natDegree = d := by
    rw [hFQ_def, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), hF_deg]
  have hFQ_pos : 0 < FQ.degree := by
    rw [Polynomial.degree_eq_natDegree hFQ_monic.ne_zero, hFQ_deg]
    exact Nat.cast_pos.mpr hd_pos
  have hFQ_sep : FQ.Separable := by
    have hdiscrQ : FQ.discr = (F.discr : ℚ) := discr_map_via_res (algebraMap ℤ ℚ) hF_monic (hF_deg ▸ hd_pos)
    have hres_ne : FQ.resultant FQ.derivative FQ.natDegree (d - 1) ≠ 0 := by
      rw [hFQ_deg]
      rw [← hFQ_deg, Polynomial.resultant_deriv hFQ_pos, hFQ_deg, hFQ_monic.leadingCoeff, mul_one, hdiscrQ]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Int.cast_ne_zero.mpr hF_discr_ne)
    have hdeg_deriv : FQ.derivative.natDegree ≤ d - 1 :=
      (Polynomial.natDegree_derivative_le FQ).trans (by rw [hFQ_deg])
    have hres_eq : FQ.resultant FQ.derivative FQ.natDegree (d - 1) =
        FQ.resultant FQ.derivative FQ.natDegree FQ.derivative.natDegree := by
      have hk : FQ.derivative.natDegree + (d - 1 - FQ.derivative.natDegree) = d - 1 :=
        Nat.add_sub_cancel' hdeg_deriv
      rw [← hk, Polynomial.resultant_add_right_deg FQ FQ.derivative FQ.natDegree
        FQ.derivative.natDegree (d - 1 - FQ.derivative.natDegree) le_rfl]
      change FQ.coeff FQ.natDegree ^ (d - 1 - FQ.derivative.natDegree) * _ = _
      rw [← Polynomial.leadingCoeff, hFQ_monic.leadingCoeff, one_pow, one_mul]
    rw [hres_eq] at hres_ne
    exact (Polynomial.isUnit_resultant_iff_isCoprime hFQ_monic).mp (Ne.isUnit hres_ne)
  let L := FQ.SplittingField
  have hFD_L : FiniteDimensional ℚ L := inferInstanceAs (FiniteDimensional ℚ FQ.SplittingField)
  have _ : IsSplittingField ℚ L FQ := Polynomial.IsSplittingField.splittingField FQ
  have _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := hFD_L }
  have _ : IsGalois ℚ L := IsGalois.of_separable_splitting_field hFQ_sep
  let := IsIntegralClosure.MulSemiringAction ℤ ℚ L (NumberField.RingOfIntegers L)
  have _ : Algebra.IsInvariant ℤ (NumberField.RingOfIntegers L) (L ≃ₐ[ℚ] L) :=
    Algebra.isInvariant_of_isGalois ℤ ℚ L (NumberField.RingOfIntegers L)
  let FL : L[X] := F.map (algebraMap ℤ L)
  have hFL_def : FL = F.map (algebraMap ℤ L) := rfl
  have hFL_eq : FL = FQ.map (algebraMap ℚ L) := by
    simp [hFL_def, hFQ_def, Polynomial.map_map]
    rfl
  have hFL_splits : FL.Splits := hFL_eq ▸ Polynomial.SplittingField.splits FQ
  have hFL_sep : FL.Separable := hFL_eq ▸ hFQ_sep.map
  have hFL_deg : FL.natDegree = d := by
    rw [hFL_def, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), hF_deg]
  have hroots_card : FL.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hFL_sep),
      ← hFL_splits.natDegree_eq_card_roots, hFL_deg]
  let eFin : Fin d ≃ FL.roots.toFinset :=
    (FL.roots.toFinset.equivFin.trans (finCongr hroots_card)).symm
  let rL : Fin d → L := fun i => (eFin i).1
  have hrL_inj : Function.Injective rL := Subtype.val_injective.comp eFin.injective
  have hrL_mem : ∀ i, rL i ∈ FL.roots := fun i => Multiset.mem_toFinset.mp (eFin i).2
  have hr_int : ∀ i, IsIntegral ℤ (rL i) := by
    intro i
    refine ⟨F, hF_monic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    exact Polynomial.isRoot_of_mem_roots (hrL_mem i)
  let r : Fin d → NumberField.RingOfIntegers L := fun i => ⟨rL i, hr_int i⟩
  have hr_inj : Function.Injective r := fun i j h =>
    hrL_inj (congrArg (fun x : NumberField.RingOfIntegers L => (x : L)) h)
  have hFL_prod : FL = ∏ i : Fin d, (X - C (algebraMap (NumberField.RingOfIntegers L) L (r i))) := by
    have hroots_eq : FL.roots = (Finset.univ : Finset (Fin d)).val.map rL := by
      refine multiset_eq_of_nodup (Polynomial.nodup_roots hFL_sep) (Finset.univ.nodup.map hrL_inj) fun a => ?_
      constructor
      · intro ha
        obtain ⟨i, hi⟩ := eFin.surjective ⟨a, Multiset.mem_toFinset.mpr ha⟩
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, congrArg Subtype.val hi⟩
      · rintro hmem
        rw [Multiset.mem_map] at hmem
        obtain ⟨i, _, rfl⟩ := hmem
        exact hrL_mem i
    rw [hFL_splits.eq_prod_roots, hroots_eq, (hF_monic.map _).leadingCoeff,
      Polynomial.C_1, one_mul, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have _ : P.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  obtain ⟨Q, hQ_max, hQ_over⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := NumberField.RingOfIntegers L) P
  have _ : Finite (ℤ ⧸ P) :=
    Finite.of_equiv (ZMod 2) (Int.quotientSpanNatEquivZMod 2).symm.toEquiv
  have _ : Module.Finite (ℤ ⧸ P) (NumberField.RingOfIntegers L ⧸ Q) :=
    Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ P) (NumberField.RingOfIntegers L ⧸ Q)
  have _ : Finite (NumberField.RingOfIntegers L ⧸ Q) := Module.finite_of_finite (ℤ ⧸ P)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q
  have hunder : Q.under ℤ = P := hQ_over.over.symm
  have hcard_P : Nat.card (ℤ ⧸ Q.under ℤ) = 2 := by
    have heq : Q.under ℤ = Ideal.span {(2 : ℤ)} := hunder
    rw [heq]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod 2).toEquiv).trans
      (Nat.card_eq_fintype_card.trans (ZMod.card 2))
  have hσ_frob : ∀ x : NumberField.RingOfIntegers L, σ • x - x ^ 2 ∈ Q := fun x => by
    simpa [hcard_P] using hσ x
  have hperm : ∀ g : L ≃ₐ[ℚ] L, ∃ π : Equiv.Perm (Fin d), ∀ i, g • r i = r (π i) := by
    intro g
    have hmap : ∀ i : Fin d, ∃ j : Fin d, g • r i = r j := by
      intro i
      have hroot : g (rL i) ∈ FL.roots := by
        rw [hFL_def, Polynomial.mem_roots (hF_monic.map _).ne_zero, Polynomial.IsRoot.def,
          ← hFL_def, hFL_eq, Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply]
        have h0 : Polynomial.aeval (rL i) FQ = 0 := by
          rw [← Polynomial.eval_map_algebraMap, ← hFL_eq]
          exact Polynomial.isRoot_of_mem_roots (hrL_mem i)
        rw [h0, map_zero]
      obtain ⟨j, hj⟩ := eFin.surjective ⟨g (rL i), Multiset.mem_toFinset.mpr hroot⟩
      refine ⟨j, NumberField.RingOfIntegers.coe_injective ?_⟩
      have hgal : (algebraMap (NumberField.RingOfIntegers L) L) (g • r i) = g (rL i) :=
        algebraMap_galRestrict_apply ℤ g (r i)
      rw [hgal]
      exact (congrArg Subtype.val hj).symm
    choose fn hfn using hmap
    have hinj : Function.Injective fn := by
      intro i1 i2 h
      have h1 := hfn i1
      have h2 := hfn i2
      rw [h, ← h2] at h1
      exact hr_inj (MulAction.injective g h1)
    exact ⟨Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, rfl⟩),
      hfn⟩
  obtain ⟨τ, hτ⟩ := hperm σ
  let k := NumberField.RingOfIntegers L ⧸ Q
  let : Field k := Ideal.Quotient.field Q
  let q : NumberField.RingOfIntegers L →+* k := Ideal.Quotient.mk Q
  let φ : ZMod 2 →+* k :=
    (algebraMap (ℤ ⧸ P) k).comp (Int.quotientSpanNatEquivZMod 2).symm.toRingHom
  have hφ_comp : φ.comp (Int.castRingHom (ZMod 2)) =
      q.comp (algebraMap ℤ (NumberField.RingOfIntegers L)) := by
    ext x
    simp only [eq_intCast]
  have _ : CharP k 2 := charP_of_injective_ringHom φ.injective 2
  have hF_int_prod : F.map (algebraMap ℤ (NumberField.RingOfIntegers L)) =
      ∏ i : Fin d, (X - C (r i)) := by
    apply Polynomial.map_injective (algebraMap (NumberField.RingOfIntegers L) L)
      NumberField.RingOfIntegers.coe_injective
    rw [Polynomial.map_map, Polynomial.map_prod]
    have hcm : (algebraMap (NumberField.RingOfIntegers L) L).comp
        (algebraMap ℤ (NumberField.RingOfIntegers L)) = algebraMap ℤ L := rfl
    have hFL_prod' : F.map (algebraMap ℤ L) =
        ∏ i : Fin d, (X - C (algebraMap (NumberField.RingOfIntegers L) L (r i))) := hFL_prod
    rw [hcm, hFL_prod']
    refine Finset.prod_congr rfl fun i _ => by simp
  have hf_k_prod : f.map φ = ∏ i : Fin d, (X - C (q (r i))) := by
    rw [← hF_map, Polynomial.map_map, hφ_comp, ← Polynomial.map_map, hF_int_prod, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => by simp
  have htau_q : ∀ i : Fin d, q (r (τ i)) = (q (r i)) ^ 2 := by
    intro i
    rw [← hτ i, ← sub_eq_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hσ_frob (r i))
  have hτ_sign : (τ.sign : ℤ) = (-1 : ℤ) ^ (d - omega f) :=
    orbit_partition_sign φ hf_monic hf_sep hf_k_prod τ htau_q
  let Δ : NumberField.RingOfIntegers L := ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (r j - r i)
  let Pp : NumberField.RingOfIntegers L := ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (r j + r i)
  have hPp_inv : ∀ g : L ≃ₐ[ℚ] L, g • Pp = Pp := by
    intro g
    obtain ⟨π, hπ⟩ := hperm g
    let gHom := MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (NumberField.RingOfIntegers L) g
    change gHom Pp = Pp
    dsimp [Pp]
    simp_rw [map_prod, map_add]
    have hπ' : ∀ i, gHom (r i) = r (π i) := hπ
    simp_rw [hπ']
    exact prod_Ioi_symm_perm π fun i j => add_comm (r i) (r j)
  obtain ⟨p0, hp0⟩ := Algebra.IsInvariant.isInvariant (A := ℤ) (G := L ≃ₐ[ℚ] L) Pp hPp_inv
  have hσ_Δ : σ • Δ = (τ.sign : ℤ) • Δ := by
    let σHom := MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (NumberField.RingOfIntegers L) σ
    change σHom Δ = (τ.sign : ℤ) • Δ
    dsimp [Δ]
    simp_rw [map_prod, map_sub]
    have hτ' : ∀ i, σHom (r i) = r (τ i) := hτ
    simp_rw [hτ']
    rw [prod_Ioi_sub_perm τ r, zsmul_eq_mul]
  have hdvd2 : ∃ W : NumberField.RingOfIntegers L, Δ - Pp = 2 * W := by
    let I2 : Ideal (NumberField.RingOfIntegers L) := Ideal.span {(2 : NumberField.RingOfIntegers L)}
    have hdiff : Δ - Pp ∈ I2 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      dsimp [Δ, Pp]
      simp_rw [map_prod, map_sub, map_add]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      have h20 : (Ideal.Quotient.mk I2) 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have hsub_add : ∀ a : NumberField.RingOfIntegers L ⧸ I2, -a = a := by
        intro a
        have : a + a = 0 := by rw [← two_mul, ← map_ofNat (Ideal.Quotient.mk I2) 2, h20, zero_mul]
        exact neg_eq_iff_add_eq_zero.mpr this
      rw [sub_eq_add_neg, hsub_add]
    obtain ⟨W, hW⟩ := Ideal.mem_span_singleton.mp hdiff
    exact ⟨W, hW⟩
  obtain ⟨W, hW⟩ := hdvd2
  have hΔ_sq : algebraMap ℤ (NumberField.RingOfIntegers L) F.discr = Δ ^ 2 :=
    discr_eq_vandermonde_sq hd_pos hF_monic hF_deg hFL_prod
  have h4W : algebraMap ℤ (NumberField.RingOfIntegers L) (F.discr - p0 ^ 2) =
      4 * (W * (Pp + W)) := by
    rw [map_sub, map_pow, hΔ_sq, hp0]
    have hΔ_eq : Δ = Pp + 2 * W := by linear_combination hW
    rw [hΔ_eq]
    ring
  have h4_dvd : ∃ kz : ℤ, F.discr - p0 ^ 2 = 4 * kz ∧
      algebraMap ℤ (NumberField.RingOfIntegers L) kz = W * (Pp + W) := by
    have hint : IsIntegral ℤ ((algebraMap ℤ ℚ (F.discr - p0 ^ 2)) / (4 : ℚ)) := by
      have heq_L : (algebraMap ℚ L ((algebraMap ℤ ℚ (F.discr - p0 ^ 2)) / (4 : ℚ))) =
          algebraMap (NumberField.RingOfIntegers L) L (W * (Pp + W)) := by
        have hc := congrArg (algebraMap (NumberField.RingOfIntegers L) L) h4W
        have hLHS : algebraMap (NumberField.RingOfIntegers L) L
            (algebraMap ℤ (NumberField.RingOfIntegers L) (F.discr - p0 ^ 2)) =
            algebraMap ℤ L (F.discr - p0 ^ 2) := by simp
        rw [hLHS, map_mul, map_ofNat] at hc
        rw [map_div₀, map_ofNat]
        have hmid : algebraMap ℚ L (algebraMap ℤ ℚ (F.discr - p0 ^ 2)) =
            algebraMap ℤ L (F.discr - p0 ^ 2) := by simp
        rw [hmid]
        exact (div_eq_iff (by norm_num : (4 : L) ≠ 0)).mpr (by rw [hc, mul_comm])
      rw [← isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ L), heq_L]
      exact (W * (Pp + W)).isIntegral_coe
    obtain ⟨kz, hkz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    have hkz_int : F.discr - p0 ^ 2 = 4 * kz := by
      have hq : (4 : ℚ) * algebraMap ℤ ℚ kz = algebraMap ℤ ℚ (F.discr - p0 ^ 2) := by
        rw [hkz]
        ring
      have hq' : algebraMap ℤ ℚ (4 * kz) = algebraMap ℤ ℚ (F.discr - p0 ^ 2) := by
        simpa [map_mul, map_ofNat] using hq
      exact (RingHom.injective_int (algebraMap ℤ ℚ) hq').symm
    refine ⟨kz, hkz_int, ?_⟩
    apply NumberField.RingOfIntegers.coe_injective
    have hc := congrArg (algebraMap (NumberField.RingOfIntegers L) L) h4W
    have hLHS1 : algebraMap (NumberField.RingOfIntegers L) L
        (algebraMap ℤ (NumberField.RingOfIntegers L) (F.discr - p0 ^ 2)) =
        algebraMap ℤ L (F.discr - p0 ^ 2) := by simp
    have hLHS2 : algebraMap (NumberField.RingOfIntegers L) L
        (algebraMap ℤ (NumberField.RingOfIntegers L) kz) = algebraMap ℤ L kz := by
      simp
    rw [hLHS1, hkz_int, map_mul, map_ofNat, map_mul, map_ofNat] at hc
    rw [hLHS2]
    exact mul_left_cancel₀ (by norm_num : (4 : L) ≠ 0) hc
  obtain ⟨kz, hkz_eq, hkz_map⟩ := h4_dvd
  have hp0_odd : Odd p0 := by
    have h4_even : Even (F.discr - p0 ^ 2) := ⟨2 * kz, by omega⟩
    by_contra hp0_even
    rw [Int.not_odd_iff_even] at hp0_even
    have hp02_even : Even (p0 ^ 2) := hp0_even.pow_of_ne_zero two_ne_zero
    have hdiscr_even : Even F.discr := by
      have : F.discr = (F.discr - p0 ^ 2) + p0 ^ 2 := by ring
      rw [this]
      exact h4_even.add hp02_even
    exact (Int.not_even_iff_odd.mpr hF_discr_odd) hdiscr_even
  have hp0_sq8 : (p0 : ZMod 8) ^ 2 = 1 := zmod8_odd_sq hp0_odd
  by_contra hnot_even
  have hsign_neg : (τ.sign : ℤ) = -1 := by
    rw [hτ_sign]
    exact Odd.neg_one_pow (Nat.not_even_iff_odd.mp hnot_even)
  have hσ_W : σ • W = -Pp - W := by
    have h2 : (2 : NumberField.RingOfIntegers L) * (σ • W + Pp + W) = 0 := by
      have hσ_Δ' : σ • (Pp + 2 * W) = -(Pp + 2 * W) := by
        have hΔ_eq : Δ = Pp + 2 * W := by linear_combination hW
        rw [← hΔ_eq, hσ_Δ, hsign_neg, neg_one_smul]
      have hσ_2 : σ • (2 : NumberField.RingOfIntegers L) = 2 := by
        change σ • (algebraMap ℤ (NumberField.RingOfIntegers L) 2) =
          algebraMap ℤ (NumberField.RingOfIntegers L) 2
        exact smul_algebraMap _ _
      rw [smul_add, hPp_inv σ, smul_mul', hσ_2] at hσ_Δ'
      linear_combination hσ_Δ'
    have h20 : (2 : NumberField.RingOfIntegers L) ≠ 0 := by norm_num
    have hzero := (mul_eq_zero.mp h2).resolve_left h20
    linear_combination hzero
  have hq_kz : q (algebraMap ℤ (NumberField.RingOfIntegers L) kz) = 1 := by
    rw [hkz_map, map_mul, map_add, ← hp0]
    have hq_p0 : q (algebraMap ℤ (NumberField.RingOfIntegers L) p0) = 1 := by
      have hp02 : (p0 : ZMod 2) = 1 := by
        obtain ⟨m0, rfl⟩ := hp0_odd
        push_cast
        simp [show (2 : ZMod 2) = 0 from rfl]
      rw [← RingHom.comp_apply, ← hφ_comp, RingHom.comp_apply]
      change φ (p0 : ZMod 2) = 1
      rw [hp02, map_one]
    have hq_σW : q (σ • W) = (q W) ^ 2 := by
      rw [← sub_eq_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hσ_frob W)
    have hq_neg : ∀ x : k, -x = x := CharTwo.neg_eq
    have h1 : q (σ • W) = -q (algebraMap ℤ _ p0) - q W := by rw [hσ_W, map_sub, map_neg, ← hp0]
    rw [hq_σW, hq_p0, sub_eq_add_neg, hq_neg, hq_neg] at h1
    have h2 : (q W) ^ 2 + q W = 1 := by
      have : (q W) ^ 2 + q W = (1 + q W) + q W := by rw [h1]
      rw [this, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [hq_p0]
    linear_combination h2
  have hkz_odd : Odd kz := by
    by_contra hkz_even
    rw [Int.not_odd_iff_even] at hkz_even
    obtain ⟨m, hm⟩ := hkz_even
    have h0 : q (algebraMap ℤ (NumberField.RingOfIntegers L) kz) = 0 := by
      rw [hm, ← two_mul, map_mul, map_mul, map_ofNat]
      have h20 : q 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by
        change (algebraMap ℤ (NumberField.RingOfIntegers L) 2) ∈ Q
        rw [← Ideal.mem_comap, ← Ideal.under_def, hunder]
        exact Ideal.subset_span rfl)
      rw [h20, zero_mul]
    rw [hq_kz] at h0
    exact one_ne_zero h0
  obtain ⟨m, rfl⟩ := hkz_odd
  have h8 : (F.discr : ZMod 8) = 5 := by
    have hd : F.discr = p0 ^ 2 + 4 * (2 * m + 1) := by omega
    have hm8 : ((4 * (2 * m + 1) : ℤ) : ZMod 8) = 4 := by
      have h8d := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * (2 * m + 1) - 4) 8).mpr ⟨m, by ring⟩
      rw [Int.cast_sub, Int.cast_ofNat] at h8d
      exact sub_eq_zero.mp h8d
    rw [hd, Int.cast_add, Int.cast_pow, hp0_sq8, hm8]
    norm_num
  rw [hdiscr8] at h8
  exact absurd h8 (by decide)

end Part2Stickel
namespace OMA_a335379

open Polynomial OMA.S_oeis_a335379

lemma not_even_even_of_irreducible {n k : ℕ} (hk1 : 1 ≤ k)
    (hirr : Irreducible (M n k)) : ¬ (Even k ∧ Even (n - k)) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    calc (2 : (ZMod 2)[X]) = C (2 : ZMod 2) := by simp only [map_ofNat]
      _ = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  let Q : (ZMod 2)[X] := X ^ a * (X + 1) ^ b + 1
  have hQ : M n k = Q * Q := by
    have hQ2 : Q * Q = (X ^ a * (X + 1) ^ b) ^ 2 + 1 := by
      dsimp [Q]
      calc (X ^ a * (X + 1) ^ b + 1) * (X ^ a * (X + 1) ^ b + 1)
          = (X ^ a * (X + 1) ^ b) ^ 2 + 2 * (X ^ a * (X + 1) ^ b) + 1 := by ring
        _ = (X ^ a * (X + 1) ^ b) ^ 2 + 1 := by rw [h2, zero_mul, add_zero]
    rw [hQ2, mul_pow, ← pow_mul, ← pow_mul]
    dsimp [M]
    rw [hb, ha, ← mul_two a, ← mul_two b]
  have hQu : ¬ IsUnit Q := by
    intro hu
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hQdeg : Q.natDegree = a + b := by
      have hp : ((X + 1 : (ZMod 2)[X]) ^ b).Monic := by
        simpa only [show (1 : (ZMod 2)[X]) = C 1 from rfl] using
          (Polynomial.monic_X_add_C (1 : ZMod 2)).pow b
      have h1 : ((X ^ a : (ZMod 2)[X]) * (X + 1) ^ b).Monic :=
        (Polynomial.monic_X_pow a).mul hp
      have h2' : ((X ^ a : (ZMod 2)[X]) * (X + 1) ^ b).natDegree = a + b := by
        rw [(Polynomial.monic_X_pow a).natDegree_mul hp, Polynomial.natDegree_X_pow,
          show (X + 1 : (ZMod 2)[X]) = X + C 1 by simp only [map_one],
          Polynomial.natDegree_pow_X_add_C]
      have hlt : (1 : (ZMod 2)[X]).degree < ((X ^ a : (ZMod 2)[X]) * (X + 1) ^ b).degree := by
        rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree h1.ne_zero, h2']
        exact Nat.cast_pos.mpr (by omega)
      rw [show Q = X ^ a * (X + 1) ^ b + 1 from rfl,
        Polynomial.natDegree_add_eq_left_of_degree_lt hlt, h2']
    omega
  rcases hirr.isUnit_or_isUnit hQ with hu | hu <;> exact hQu hu

end OMA_a335379

open OMA.S_oeis_a335379

theorem OMA.solution : type_of% @OMA.S_oeis_a335379.main := by
  intro n hn
  let E : Finset ℕ := if n = 2 then {1} else if Odd n then {2, n - 2} else ∅
  have hE_card : E.card ≤ 2 := by
    dsimp [E]
    split_ifs
    · simp
    · exact (Finset.card_insert_le 2 {n - 2}).trans (by simp)
    · simp
  refine (Finset.card_le_card ?_).trans hE_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk
  rcases hk with ⟨⟨hk1, hkn⟩, hirr, hodd_om⟩
  by_contra hkE
  have hn2 : ¬ (n = 2 ∧ k = 1) := by
    rintro ⟨rfl, rfl⟩
    apply hkE
    dsimp [E]
    simp
  have hodd : ¬ (Odd n ∧ (k = 2 ∨ k = n - 2)) := by
    rintro ⟨hn_odd, hk2⟩
    apply hkE
    dsimp [E]
    by_cases h2 : n = 2
    · subst h2
      exfalso
      exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hn_odd
    · simp only [if_neg h2, if_pos hn_odd, Finset.mem_insert, Finset.mem_singleton]
      exact hk2
  have hpar := OMA_a335379.not_even_even_of_irreducible hk1 hirr
  have hphi := Part1Discr.phi7_M_monic_deg hn hk1 hkn
  have hPZ := Part1Discr.P7_Z_monic_deg_map hn hk1 hkn
  have hsep := Part1Discr.phi7_M_separable hn hk1 hkn hirr
  have hdiscr := Part1Discr.P7_Z_discr_mod_eight hn hk1 hkn hpar hn2 hodd
  have hd_pos : 0 < (phi7 (M n k)).natDegree := by rw [hphi.2]; omega
  have heven_sub := Part2Stickel.stickelberger_mod_eight hphi.1 hsep hd_pos hPZ.1
    (hPZ.2.1.trans hphi.2.symm) hPZ.2.2 hdiscr
  have hle := Part2Stickel.omega_le_natDegree hphi.1.ne_zero
  have heven_deg : Even (phi7 (M n k)).natDegree := by
    rw [hphi.2]
    exact ⟨3 * n, by omega⟩
  have heven_om : Even (omega (phi7 (M n k))) := by
    rcases heven_sub with ⟨r, hr⟩
    rcases heven_deg with ⟨s, hs⟩
    exact ⟨s - r, by omega⟩
  exact Nat.not_odd_iff_even.mpr heven_om hodd_om

import OMAStatements.S_oeis_a267483
import Mathlib

/-!
Proof of the m = 2 case. Writing `x = q + 1/q`, the factor `1 + t^2 + 2 t T(k, x/2)` is
`(1 + t q^k)(1 + t q^(-k))`, so `G(2;n,t,x)` becomes `Product_{j=-M..M} (1 + t q^j)` with
`M = n + 1`, whose `t^2` coefficient is `q^(-g) [2M+1, 2]_q` by the q-binomial theorem. The
identity is checked in Laurent polynomials; a degree bound on `G(2;n,x)` makes the sum over
`k = 0..g` complete.
-/

namespace GaussCheb_a267483

open Polynomial Finset OMA.S_oeis_a267483


noncomputable def φ : ℚ[X] →ₐ[ℚ] (LaurentPolynomial ℚ) := aeval ((LaurentPolynomial.T (R := ℚ)) 1 + (LaurentPolynomial.T (R := ℚ)) (-1))

theorem TT (a b : ℤ) : (LaurentPolynomial.T (R := ℚ)) a * (LaurentPolynomial.T (R := ℚ)) b = (LaurentPolynomial.T (R := ℚ)) (a + b) := (LaurentPolynomial.T_add a b).symm

theorem two_u : 2 * φ (C (1 / 2 : ℚ) * X) = (LaurentPolynomial.T (R := ℚ)) 1 + (LaurentPolynomial.T (R := ℚ)) (-1) := by
  simp only [φ, map_mul, aeval_C, aeval_X]
  rw [← mul_assoc, ← map_ofNat (algebraMap ℚ (LaurentPolynomial ℚ)) 2, ← map_mul]
  norm_num

theorem cheb_pair (k : ℕ) :
    2 * φ (chebHalf k) = (LaurentPolynomial.T (R := ℚ)) k + (LaurentPolynomial.T (R := ℚ)) (-k) ∧
      2 * φ (chebHalf (k + 1)) = (LaurentPolynomial.T (R := ℚ)) (k + 1) + (LaurentPolynomial.T (R := ℚ)) (-(k + 1)) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [chebHalf, φ]; norm_num
    · simp only [chebHalf, Nat.cast_zero, zero_add, Nat.cast_one, Chebyshev.T_one, X_comp]
      rw [two_u]
  | succ k ih =>
    refine ⟨by exact_mod_cast ih.2, ?_⟩
    have hrec : chebHalf (k + 2) =
        2 * (C (1 / 2 : ℚ) * X) * chebHalf (k + 1) - chebHalf k := by
      simp only [chebHalf]
      have := Chebyshev.T_add_two ℚ (k : ℤ)
      push_cast
      rw [this, sub_comp, mul_comp, mul_comp, X_comp, ofNat_comp]
      norm_cast
    have e : ((k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
    rw [show k + 1 + 1 = k + 2 by ring, hrec, map_sub, map_mul, map_mul]
    have h1 := ih.1
    have h2 := ih.2
    have hu := two_u
    have : (2 : (LaurentPolynomial ℚ)) * (φ 2 * φ (C (1 / 2 : ℚ) * X) * φ (chebHalf (k + 1)) - φ (chebHalf k)) =
        (2 * φ (C (1 / 2 : ℚ) * X)) * (2 * φ (chebHalf (k + 1))) - 2 * φ (chebHalf k) := by
      simp only [map_ofNat]; ring
    rw [this, hu, h1, h2]
    simp only [add_mul, mul_add, TT]
    push_cast
    ring_nf

theorem factor (k : ℕ) :
    (1 + X ^ 2 + 2 * X * C (chebHalf k)).map φ.toRingHom =
      (1 + C ((LaurentPolynomial.T (R := ℚ)) k) * X) * (1 + C ((LaurentPolynomial.T (R := ℚ)) (-k)) * X) := by
  have h := (cheb_pair k).1
  have h1 : C ((LaurentPolynomial.T (R := ℚ)) k) * C ((LaurentPolynomial.T (R := ℚ)) (-k)) = (1 : Polynomial (LaurentPolynomial ℚ)) := by
    rw [← C_mul, TT]; simp
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat]
  have h2 : (2 : Polynomial (LaurentPolynomial ℚ)) * X * C (φ.toRingHom (chebHalf k)) = X * C ((LaurentPolynomial.T (R := ℚ)) k) + X * C ((LaurentPolynomial.T (R := ℚ)) (-k)) := by
    rw [← mul_add, ← C_add, ← h, C_mul, map_ofNat C 2]; simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; ring
  rw [h2]
  linear_combination X ^ 2 * h1.symm

theorem prod_pairs (M : ℕ) :
    (1 + X) * ∏ k ∈ Icc 1 M, ((1 + C ((LaurentPolynomial.T (R := ℚ)) k) * X) * (1 + C ((LaurentPolynomial.T (R := ℚ)) (-k)) * X)) =
      ∏ j ∈ range (2 * M + 1), (1 + C ((LaurentPolynomial.T (R := ℚ)) ((j : ℤ) + -(M : ℤ))) * X : Polynomial (LaurentPolynomial ℚ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [prod_Icc_succ_top (by omega), ← mul_assoc, ih]
    conv_rhs => rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, prod_range_succ, prod_range_succ']
    have hmid : ∏ j ∈ range (2 * M + 1), (1 + C ((LaurentPolynomial.T (R := ℚ)) (((j + 1 : ℕ) : ℤ) + -((M + 1 : ℕ) : ℤ))) * X) =
        ∏ j ∈ range (2 * M + 1), (1 + C ((LaurentPolynomial.T (R := ℚ)) ((j : ℤ) + -(M : ℤ))) * X : Polynomial (LaurentPolynomial ℚ)) := by
      refine prod_congr rfl fun j _ => ?_
      congr 3; push_cast; ring
    rw [hmid]
    have e1 : (((2 * M + 1 + 1 : ℕ) : ℤ) + -((M + 1 : ℕ) : ℤ)) = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : (((0 : ℕ) : ℤ) + -((M + 1 : ℕ) : ℤ)) = -((M + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2]
    ring

noncomputable def gQ (N m : ℕ) : (LaurentPolynomial ℚ) := toLaurent ((gauss N m).map (Int.castRingHom ℚ))

theorem two_choose (m : ℕ) : 2 * ((m.choose 2 : ℕ) : ℤ) = m * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; linear_combination ih

theorem qbin (N : ℕ) : ∀ (s : ℤ) (m : ℕ),
    (∏ j ∈ range N, (1 + C ((LaurentPolynomial.T (R := ℚ)) ((j : ℤ) + s)) * X : Polynomial (LaurentPolynomial ℚ))).coeff m =
      (LaurentPolynomial.T (R := ℚ)) (s * m + (m.choose 2 : ℕ)) * gQ N m := by
  induction N with
  | zero =>
    intro s m
    cases m with
    | zero => simp [gQ, gauss]
    | succ m => simp [gQ, gauss, coeff_one]
  | succ N ih =>
    intro s m
    rw [prod_range_succ']
    have hsh : ∏ j ∈ range N, (1 + C ((LaurentPolynomial.T (R := ℚ)) (((j + 1 : ℕ) : ℤ) + s)) * X : Polynomial (LaurentPolynomial ℚ)) =
        ∏ j ∈ range N, (1 + C ((LaurentPolynomial.T (R := ℚ)) ((j : ℤ) + (s + 1))) * X : Polynomial (LaurentPolynomial ℚ)) := by
      refine prod_congr rfl fun j _ => ?_
      congr 3; push_cast; ring
    rw [hsh]
    set R := ∏ j ∈ range N, (1 + C ((LaurentPolynomial.T (R := ℚ)) ((j : ℤ) + (s + 1))) * X : Polynomial (LaurentPolynomial ℚ))
    have hR : R * (1 + C ((LaurentPolynomial.T (R := ℚ)) (((0 : ℕ) : ℤ) + s)) * X) = R + C ((LaurentPolynomial.T (R := ℚ)) s) * (R * X) := by
      simp; ring
    rw [hR, coeff_add, coeff_C_mul]
    cases m with
    | zero =>
      rw [coeff_mul_X_zero, ih]
      simp [gQ, gauss]
    | succ m =>
      rw [coeff_mul_X, ih, ih]
      have hg : gQ (N + 1) (m + 1) = gQ N m + (LaurentPolynomial.T (R := ℚ)) (m + 1) * gQ N (m + 1) := by
        simp only [gQ, gauss, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, map_add, map_mul, Polynomial.toLaurent_X_pow]
        push_cast; ring
      rw [hg, Nat.choose_succ_succ', Nat.choose_one_right]
      have a1 : (LaurentPolynomial.T (R := ℚ)) ((s + 1) * ((m + 1 : ℕ) : ℤ) + ((m + m.choose 2 : ℕ) : ℤ)) =
          (LaurentPolynomial.T (R := ℚ)) (s * ((m + 1 : ℕ) : ℤ) + ((m + m.choose 2 : ℕ) : ℤ)) * (LaurentPolynomial.T (R := ℚ)) ((m : ℤ) + 1) := by
        rw [TT]; congr 1; push_cast; ring
      have a2 : (LaurentPolynomial.T (R := ℚ)) s * (LaurentPolynomial.T (R := ℚ)) ((s + 1) * (m : ℤ) + ((m.choose 2 : ℕ) : ℤ)) =
          (LaurentPolynomial.T (R := ℚ)) (s * ((m + 1 : ℕ) : ℤ) + ((m + m.choose 2 : ℕ) : ℤ)) := by
        rw [TT]; congr 1; push_cast; ring
      rw [a1, ← mul_assoc, a2]
      ring

theorem rowPoly_eq (m n : ℕ) : rowPoly m n = (bigG m n).coeff m := by
  rw [rowPoly, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul, ← mul_assoc]
  have : (C ((m.factorial : ℚ)⁻¹) : ℚ[X]) * (m.factorial : ℚ[X]) = 1 := by
    rw [← C_eq_natCast, ← C_mul, inv_mul_cancel₀ (by exact_mod_cast m.factorial_ne_zero), C_1]
  rw [this, one_mul]

theorem homog (P : ℚ[X]) (D : ℕ) (hP : P.natDegree ≤ D) :
    toLaurent (∑ k ∈ range (D + 1), C (P.coeff k) * (1 + X ^ 2) ^ k * X ^ (D - k)) =
      (LaurentPolynomial.T (R := ℚ)) D * φ P := by
  rw [φ, aeval_eq_sum_range' (by omega : P.natDegree < D + 1), map_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ D := by simp at hk; omega
  have h1 : (1 + (LaurentPolynomial.T (R := ℚ)) 1 ^ 2 : (LaurentPolynomial ℚ)) = (LaurentPolynomial.T (R := ℚ)) 1 * ((LaurentPolynomial.T (R := ℚ)) 1 + (LaurentPolynomial.T (R := ℚ)) (-1)) := by
    simp only [mul_add, pow_two, TT]; norm_num; ring
  simp only [map_mul, map_pow, map_add, map_one, Polynomial.toLaurent_X,
    Polynomial.toLaurent_C, LaurentPolynomial.smul_eq_C_mul]
  rw [h1, mul_pow, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
  have : (LaurentPolynomial.T (R := ℚ)) ((k : ℤ) * 1) * (LaurentPolynomial.T (R := ℚ)) (((D - k : ℕ) : ℤ) * 1) = (LaurentPolynomial.T (R := ℚ)) D := by
    rw [TT]; congr 1; push_cast [hk']; ring
  calc _ = LaurentPolynomial.C (P.coeff k) * ((LaurentPolynomial.T (R := ℚ)) 1 + (LaurentPolynomial.T (R := ℚ)) (-1)) ^ k *
        ((LaurentPolynomial.T (R := ℚ)) ((k : ℤ) * 1) * (LaurentPolynomial.T (R := ℚ)) (((D - k : ℕ) : ℤ) * 1)) := by ring
    _ = _ := by rw [this]; ring

/-- The factors `1 + t^2 + 2 t T(k, x/2)` of the product. -/
noncomputable def F (k : ℕ) : Polynomial ℚ[X] := 1 + X ^ 2 + 2 * X * C (chebHalf k)

def Bnd (M j d : ℕ) : Prop :=
  2 * (d : ℤ) ≤ 2 * j * M - j * ((j : ℤ) - 1) ∧ 2 * (d : ℤ) ≤ 2 * ((j : ℤ) + 1) * M - ((j : ℤ) + 1) * j

theorem cheb_coeff (k a : ℕ) (ha : k < a) : (2 * chebHalf k).coeff a = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt ?_ ha
  refine (natDegree_mul_le).trans ?_
  have h1 : (2 : ℚ[X]).natDegree = 0 := natDegree_ofNat 2
  have h2 : (chebHalf k).natDegree ≤ k := by
    refine natDegree_comp_le.trans ?_
    rw [Chebyshev.natDegree_T]
    have : (C (1 / 2 : ℚ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    simp only [Int.natAbs_natCast]
    calc k * (C (1 / 2 : ℚ) * X).natDegree ≤ k * 1 := Nat.mul_le_mul_left _ this
      _ = k := mul_one k
  omega

theorem inv (M : ℕ) : ∀ j d, ((∏ k ∈ Icc 1 M, F k).coeff j).coeff d ≠ 0 → Bnd M j d := by
  induction M with
  | zero =>
    intro j d h
    simp only [zero_lt_one, Icc_eq_empty_of_lt, prod_empty, coeff_one] at h
    split_ifs at h with hj
    · subst hj
      rw [coeff_one] at h
      split_ifs at h with hd
      · subst hd; simp [Bnd]
      · exact absurd rfl h
    · exact absurd (coeff_zero d) h
  | succ M ih =>
    intro j d h
    rw [prod_Icc_succ_top (by omega)] at h
    set Q := ∏ k ∈ Icc 1 M, F k
    have hF : Q * F (M + 1) = Q + Q * X ^ 2 + C (2 * chebHalf (M + 1)) * (Q * X) := by
      simp only [F, C_mul]; simp only [map_ofNat]; ring
    rw [hF] at h
    simp only [coeff_add, coeff_C_mul, coeff_mul_X_pow'] at h
    have key : ∀ a b c : ℚ, a + b + c ≠ 0 → a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
      intro a b c habc
      by_contra hc; push Not at hc; rw [hc.1, hc.2.1, hc.2.2] at habc; simp at habc
    have hj0 : (0 : ℤ) ≤ j := by positivity
    rcases key _ _ _ h with hA | hB | h
    · obtain ⟨b1, b2⟩ := ih j d hA
      constructor <;> push_cast <;> nlinarith
    · split_ifs at hB with hj
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
        rw [show i + 2 - 2 = i by omega] at hB
        obtain ⟨b1, b2⟩ := ih i d hB
        have hi0 : (0 : ℤ) ≤ i := by positivity
        have hd0 : (0 : ℤ) ≤ d := by positivity
        have hi : (i : ℤ) ≤ 2 * M := by nlinarith
        constructor <;> push_cast <;> nlinarith
      · simp at hB
    cases j with
    | zero => simp at h
    | succ i =>
      rw [coeff_mul_X, coeff_mul] at h
      obtain ⟨⟨a, b⟩, hab, hne⟩ := exists_ne_zero_of_sum_ne_zero h
      rw [HasAntidiagonal.mem_antidiagonal] at hab
      have ha : (2 * chebHalf (M + 1)).coeff a ≠ 0 := left_ne_zero_of_mul hne
      have hb : (Q.coeff i).coeff b ≠ 0 := right_ne_zero_of_mul hne
      have ha' : a ≤ M + 1 := by
        by_contra hc; exact ha (cheb_coeff _ _ (by omega))
      obtain ⟨b1, b2⟩ := ih i b hb
      subst hab
      have ha'' : (a : ℤ) ≤ M + 1 := by exact_mod_cast ha'
      constructor <;> push_cast <;> nlinarith

theorem general (m M g : ℕ) (hm : 1 ≤ m) (hg : 2 * (g : ℤ) = 2 * m * M - m * ((m : ℤ) - 1)) :
    ∑ k ∈ range (g + 1), C ((((1 + X) * ∏ k ∈ Icc 1 M, F k).coeff m).coeff k) *
        (1 + X ^ 2) ^ k * X ^ (g - k) = (gauss (2 * M + 1) m).map (Int.castRingHom ℚ) := by
  set P := ((1 + X) * ∏ k ∈ Icc 1 M, F k).coeff m
  have hdeg : P.natDegree ≤ g := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro d hd
    by_contra hne
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hP : P = (∏ k ∈ Icc 1 M, F k).coeff (m' + 1) + (∏ k ∈ Icc 1 M, F k).coeff m' := by
      simp only [P, add_mul, one_mul, coeff_add, coeff_X_mul]
    rw [hP, coeff_add] at hne
    have hd' : (g : ℤ) < d := by exact_mod_cast hd
    by_cases h1 : ((∏ k ∈ Icc 1 M, F k).coeff (m' + 1)).coeff d ≠ 0
    · obtain ⟨b1, b2⟩ := inv M _ _ h1
      push_cast at b1 hg
      nlinarith
    · rw [not_not] at h1
      rw [h1, zero_add] at hne
      obtain ⟨b1, b2⟩ := inv M _ _ hne
      push_cast at b2 hg
      nlinarith
  apply Polynomial.toLaurent_injective
  rw [homog P g hdeg]
  have hmap : φ P = (((1 + X) * ∏ k ∈ Icc 1 M, F k).map φ.toRingHom).coeff m := by
    rw [coeff_map]; rfl
  rw [hmap, Polynomial.map_mul, Polynomial.map_prod]
  simp only [F, factor]
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_X]
  rw [prod_pairs, qbin]
  rw [← mul_assoc, TT]
  have : ((g : ℤ) + (-(M : ℤ) * m + ((m.choose 2 : ℕ) : ℤ))) = 0 := by
    have := two_choose m; linarith
  rw [this, LaurentPolynomial.T_zero, one_mul]
  rfl

end GaussCheb_a267483

open GaussCheb_a267483 OMA.S_oeis_a267483 Polynomial Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a267483.main := by
  intro n
  rw [rowPoly_eq]
  have hM : n + (2 - 2 % 2) / 2 = n + 1 := by norm_num
  have hb : bigG 2 n = (1 + X) * ∏ k ∈ Icc 1 (n + 1), F k := by
    rw [bigG, hM]; rfl
  have hg : g 2 n = 2 * n + 1 := by unfold g; rw [if_neg (by norm_num)]; omega
  rw [hb, hg, show 2 * n + 3 = 2 * (n + 1) + 1 by ring]
  exact general 2 (n + 1) (2 * n + 1) (by norm_num) (by push_cast; ring)

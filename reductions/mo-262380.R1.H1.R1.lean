import OMAReductions.R_mo_262380_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

-- Credit: @wesleyfei1

open Finset Polynomial

/-!
The characteristic-two approach was investigated in desk notes #467276
and #534993. Here it is specialized to the full cyclotomic divisor.

An even-order cyclotomic square divisor forces the square of the cyclotomic
polynomial of its odd part to divide a binary prefix. The product gives
stability modulo this square as soon as the index reaches the odd part.

Frobenius in any prime characteristic gives an independent exclusion:
if the half-order has the form d*p^e with d <= 5, a putative square
divisor reduces to a common factor of 1+X^d, Q_d and its derivative.
The short integral Bezout certificates exclude it in every characteristic.
-/

namespace OMA.R_mo_262380_R1_H1_R1

open OMA.MockTheta

private theorem map_truncation {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (t : ℕ) : ((∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2)).map f = (∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X : (S)[X]) * (1 + X ^ j) ^ 2) := by
  simp only [Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one]

private theorem frobenius_divisibility {p d e : ℕ} [Fact p.Prime]
    {P : ℤ[X]} (hP : P ∣ 1 + X ^ (d * p ^ e)) :
    P.map (Int.castRingHom (ZMod p)) ∣ (1 + X ^ d : (ZMod p)[X]) ^ (p ^ e) := by
  rw [add_pow_char_pow (R := (ZMod p)[X]) _ _ p, one_pow, ← pow_mul]
  simpa using Polynomial.map_dvd (Int.castRingHom (ZMod p)) hP

private theorem frobenius_square_obstruction {p d e t : ℕ} [Fact p.Prime]
    (hd : 0 < d) {P : ℤ[X]} (hP : P.Monic) (hdeg : 0 < P.natDegree)
    (hPfactor : P ∣ 1 + X ^ (d * p ^ e))
    (hsquare : P ^ 2 ∣ (∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X : (ℤ)[X]) * (1 + X ^ j) ^ 2)) :
    ∃ A : (ZMod p)[X], Irreducible A ∧ A ∣ (1 + X ^ d) ∧
      A ^ 2 ∣ (∑ n ∈ range (min t d), ∏ j ∈ Icc 1 n, (X : (ZMod p)[X]) * (1 + X ^ j) ^ 2) := by
  let f := Int.castRingHom (ZMod p)
  have hdegmap : 0 < (P.map f).natDegree := by rwa [hP.natDegree_map]
  obtain ⟨A, hAi, hAP⟩ := Polynomial.exists_irreducible_of_natDegree_pos hdegmap
  have hAfactor : A ∣ (1 + X ^ d : (ZMod p)[X]) :=
    hAi.prime.dvd_of_dvd_pow (hAP.trans (frobenius_divisibility hPfactor))
  have hAq : A ^ 2 ∣ (∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X : (ZMod p)[X]) * (1 + X ^ j) ^ 2) := by
    have hMap := Polynomial.map_dvd f hsquare
    rw [Polynomial.map_pow, map_truncation] at hMap
    exact (pow_dvd_pow_of_dvd hAP 2).trans hMap
  refine ⟨A, hAi, hAfactor, ?_⟩
  by_cases h : t ≤ d
  · simpa [min_eq_left h] using hAq
  · have hs := stable_square hd (by omega : d ≤ t) hAfactor
    simpa [min_eq_right (by omega : d ≤ t)] using dvd_sub hAq hs

private theorem even_cyclotomic_order {m : ℕ} {P : ℤ[X]}
    (hP : P.Monic) (hi : Irreducible P) (hdeg : 0 < P.natDegree)
    (hPfactor : P ∣ 1 + X ^ m) :
    ∃ a u : ℕ, 0 < a ∧ Odd u ∧ u ∣ m ∧ P = cyclotomic (u * 2 ^ a) ℤ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (P.map (algebraMap ℤ ℂ)) (by
    rw [hP.degree_map, degree_eq_natDegree hP.ne_zero]
    exact_mod_cast hdeg.ne')
  have hroot : aeval z P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hz
  have hpower := Polynomial.aeval_dvd (x := z) hPfactor
  rw [hroot, zero_dvd_iff] at hpower
  simp only [map_add, map_one, map_pow, aeval_X] at hpower
  have hmz : z ^ m = -1 := by linear_combination hpower
  have hzperiod : z ^ (2 * m) = 1 := by rw [mul_comm, pow_mul, hmz]; norm_num
  let d := orderOf z
  have hdvd : d ∣ 2 * m := orderOf_dvd_of_pow_eq_one hzperiod
  have hmpos : 0 < m := by
    by_contra! hm
    have hm0 : m = 0 := by omega
    have hfalse : (1 : ℂ) = -1 := by simpa [hm0] using hmz
    norm_num at hfalse
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hprim : IsPrimitiveRoot z d := IsPrimitiveRoot.orderOf z
  obtain ⟨a, u, hu, heq⟩ := Nat.exists_eq_two_pow_mul_odd hdpos.ne'
  have ha : 0 < a := by
    by_contra! ha
    have ha0 : a = 0 := by omega
    have hdodd : Odd d := by simpa [heq, ha0] using hu
    have hdm : d ∣ m := (Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.coprime_two_right.mpr hdodd) hdvd)
    have hzm : z ^ m = 1 := (orderOf_dvd_iff_pow_eq_one).mp hdm
    rw [hmz] at hzm
    norm_num at hzm
  have hud : u ∣ d := by rw [heq]; exact dvd_mul_left _ _
  have hum : u ∣ m := (Nat.coprime_two_right.mpr hu).dvd_of_dvd_mul_left (hud.trans hdvd)
  have hinteg : IsIntegral ℤ z := ⟨P, hP, hroot⟩
  have hminDvd := minpoly.isIntegrallyClosed_dvd hinteg hroot
  have hPeq := eq_of_monic_of_associated (minpoly.monic hinteg) hP
    ((minpoly.irreducible hinteg).associated_of_dvd hi hminDvd)
  refine ⟨a, u, ha, hu, hum, ?_⟩
  rw [← hPeq, ← cyclotomic_eq_minpoly hprim hdpos, heq, mul_comm]

set_option maxHeartbeats 1200000 in
private theorem binary_even_order_obstruction {m t : ℕ} {P : ℤ[X]}
    (hP : P.Monic) (hi : Irreducible P) (hdeg : 0 < P.natDegree)
    (hPfactor : P ∣ 1 + X ^ m) (hsquare : P ^ 2 ∣ (∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X : (ℤ)[X]) * (1 + X ^ j) ^ 2)) :
    ∃ u : ℕ, Odd u ∧ u ∣ m ∧ (cyclotomic u (ZMod 2)) ^ 2 ∣
      (∑ n ∈ range (min t u), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2) := by
  obtain ⟨a, u, ha, hu, hum, rfl⟩ := even_cyclotomic_order hP hi hdeg hPfactor
  have hmap := Polynomial.map_dvd (Int.castRingHom (ZMod 2)) hsquare
  have hnot : ¬ 2 ∣ u := by
    obtain ⟨j, hj⟩ := hu
    omega
  rw [Polynomial.map_pow, map_cyclotomic_int, map_truncation, mul_comm u (2 ^ a),
    cyclotomic_mul_prime_pow_eq (ZMod 2) hnot ha] at hmap
  have hexp : 2 ^ a - 2 ^ (a - 1) ≠ 0 := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [pow_succ]
    simp only [Nat.succ_sub_one]
    have hpos : 0 < (2 : ℕ) ^ b := by positivity
    omega
  have hbase : (cyclotomic u (ZMod 2)) ∣ (cyclotomic u (ZMod 2)) ^ (2 ^ a - 2 ^ (a - 1)) :=
    dvd_pow_self _ hexp
  have hqt := (pow_dvd_pow_of_dvd hbase 2).trans hmap
  refine ⟨u, hu, hum, ?_⟩
  by_cases h : t ≤ u
  · simpa [min_eq_left h] using hqt
  · have hf : cyclotomic u (ZMod 2) ∣ 1 + X ^ u := by
      simpa [CharTwo.sub_eq_add, add_comm] using cyclotomic.dvd_X_pow_sub_one u (ZMod 2)
    have hs := stable_square (show 0 < u by omega) (by omega : u ≤ t) hf
    simpa [min_eq_right (by omega : u ≤ t)] using dvd_sub hqt hs

private theorem truncation_one (R : Type) [CommRing R] :
    (∑ n ∈ range 1, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2) = 1 := by simp

private theorem truncation_two (R : Type) [CommRing R] :
    (∑ n ∈ range 2, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2) = 1 + (X : R[X]) * (1 + X) ^ 2 := by
  change (∑ n ∈ range (1 + 1), ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2) = _
  rw [Finset.sum_range_succ]
  change (∑ n ∈ range 1, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2) + _ = _
  rw [truncation_one, show Icc 1 (1 : ℕ) = {1} by decide]
  simp

private theorem truncation_three (R : Type) [CommRing R] :
    (∑ n ∈ range 3, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2) = 1 + (X : R[X]) * (1 + X) ^ 2 +
      X * (1 + X) ^ 2 * (X * (1 + X ^ 2) ^ 2) := by
  have htwo : Icc 1 (2 : ℕ) = insert 1 {2} := by decide
  change (∑ n ∈ range (2 + 1), ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2) = _
  rw [Finset.sum_range_succ]
  change (∑ n ∈ range 2, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2) + _ = _
  rw [truncation_two, htwo, Finset.prod_insert (by decide)]
  simp

private theorem no_common_factor_small_cofactor {R : Type} [CommRing R] {d : ℕ}
    (hd : 0 < d) (hd3 : d ≤ 3) {A : R[X]}
    (hF : A ∣ 1 + X ^ d) (hQ : A ∣ (∑ n ∈ range d, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2)) : IsUnit A := by
  have hcase : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hcase with rfl | rfl | rfl
  · exact isUnit_iff_dvd_one.mpr (by simpa [truncation_one] using hQ)
  · have hsum : (∑ n ∈ range 2, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2) + 1 =
        (1 + (X : R[X]) ^ 2) * (X + 2) := by rw [truncation_two]; ring
    exact isUnit_iff_dvd_one.mpr ((dvd_add_right hQ).mp
      (hsum.symm ▸ hF.trans (dvd_mul_right _ _)))
  · have hdiff : (∑ n ∈ range 3, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2) - 1 =
        (1 + (X : R[X]) ^ 3) * (X ^ 5 + 2 * X ^ 4 + 3 * X ^ 3 + 3 * X ^ 2 + X) := by
        rw [truncation_three]
        ring
    exact isUnit_iff_dvd_one.mpr ((dvd_sub_left hQ).mp
      (dvd_sub_comm.mp (hdiff.symm ▸ hF.trans (dvd_mul_right _ _))))
private theorem truncation_four (R : Type) [CommRing R] :
    (∑ n ∈ range 4, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2) = (∑ n ∈ range 3, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2) +
      (X : R[X]) * (1 + X) ^ 2 * (X * (1 + X ^ 2) ^ 2) *
        (X * (1 + X ^ 3) ^ 2) := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, Finset.sum_range_succ]
  rw [show Icc 1 (3 : ℕ) = {1, 2, 3} by decide]
  simp [Finset.prod_insert, mul_assoc]

private theorem truncation_five (R : Type) [CommRing R] :
    (∑ n ∈ range 5, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2) = (∑ n ∈ range 4, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2) +
      (X : R[X]) * (1 + X) ^ 2 * (X * (1 + X ^ 2) ^ 2) *
        (X * (1 + X ^ 3) ^ 2) * (X * (1 + X ^ 4) ^ 2) := by
  rw [show (5 : ℕ) = 4 + 1 by rfl, Finset.sum_range_succ]
  rw [show Icc 1 (4 : ℕ) = {1, 2, 3, 4} by decide]
  simp [Finset.prod_insert, mul_assoc]

private theorem unit_of_certificate {R : Type} [CommRing R] {A F Q U V W : R[X]}
    (hF : A ∣ F) (hQ : A ^ 2 ∣ Q)
    (certificate : U * Q + V * derivative Q + W * F = 1) : IsUnit A := by
  have h1 : A ∣ Q := (dvd_pow_self A (by decide : 2 ≠ 0)).trans hQ
  have h2 : A ∣ derivative Q := by
    simpa using pow_sub_one_dvd_derivative_of_pow_dvd hQ
  apply isUnit_iff_dvd_one.mpr
  rw [← certificate]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _))
    (dvd_mul_of_dvd_right hF _)

set_option maxHeartbeats 800000 in
private theorem certificate_four {R : Type} [CommRing R] :
    let x : R[X] := X
    let U := -18*x^3 + 5*x^2 - 6*x - 14
    let V := x - 1
    let a := x^11 + 2*x^10 + 3*x^9 + 6*x^8 + 6*x^7 + 6*x^6 + 7*x^5 +
      3*x^4 + 3*x^3 + 3*x^2 + 2
    let b := 15*x^10 + 28*x^9 + 39*x^8 + 72*x^7 + 62*x^6 + 52*x^5 +
      51*x^4 + x^2 + 2*x - 16
    let W := 18*x^2 - 5*x + 4 - U*a - V*b
    U * (∑ n ∈ range 4, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2) + V * derivative ((∑ n ∈ range 4, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2)) + W * (1 + x^4) = 1 := by
  dsimp only
  rw [truncation_four, truncation_three]
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_one,
    Nat.cast_ofNat, map_ofNat]
  ring

set_option maxHeartbeats 800000 in
private theorem certificate_five {R : Type} [CommRing R] :
    let x : R[X] := X
    let U := -22*x^4 - 7*x^3 + 8*x^2 + 8
    let V : R[X] := -1
    let a := x^19 + 2*x^18 + 3*x^17 + 6*x^16 + 9*x^15 + 11*x^14 + 14*x^13 +
      17*x^12 + 16*x^11 + 16*x^10 + 17*x^9 + 13*x^8 + 11*x^7 + 11*x^6 +
      8*x^5 + 5*x^4 + 5*x^3 + 4*x^2 + x + 1
    let b := 24*x^18 + 46*x^17 + 66*x^16 + 126*x^15 + 180*x^14 +
      204*x^13 + 242*x^12 + 274*x^11 + 226*x^10 + 195*x^9 + 188*x^8 +
      109*x^7 + 62*x^6 + 71*x^5 + 45*x^4 + 10*x^3 + 35*x^2 + 43*x + 1
    let W := 22*x^3 - 15*x^2 - 37*x + 1 - U*a - V*b
    U * (∑ n ∈ range 5, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2) + V * derivative ((∑ n ∈ range 5, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2)) + W * (1 + x^5) = 1 := by
  dsimp only
  rw [truncation_five, truncation_four, truncation_three]
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_one,
    Nat.cast_ofNat, map_ofNat]
  ring

private theorem no_square_small_cofactor {R : Type} [CommRing R] {d : ℕ}
    (hd : 0 < d) (hd5 : d ≤ 5) {A : R[X]}
    (hF : A ∣ 1 + X ^ d) (hQ : A ^ 2 ∣ (∑ n ∈ range d, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2)) : IsUnit A := by
  by_cases hd3 : d ≤ 3
  · exact no_common_factor_small_cofactor hd hd3 hF
      ((dvd_pow_self A (by decide : 2 ≠ 0)).trans hQ)
  rcases (show d = 4 ∨ d = 5 by omega) with rfl | rfl
  · exact unit_of_certificate hF hQ certificate_four
  · exact unit_of_certificate hF hQ certificate_five


/-- The range before the first stabilizing factor, with the degree feasibility condition. -/
def H1 : Prop :=
  ∀ u t : ℕ, Odd u → 7 ≤ u → 5 ≤ t → t < u → 2 * u.totient ≤ t ^ 2 - 1 →
    ¬ (cyclotomic u (ZMod 2)) ^ 2 ∣
      ∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2

/-- The binary sum at the odd-order endpoint, where the square-divisor test stabilizes. -/
def H2 : Prop :=
  ∀ u : ℕ, Odd u → 7 ≤ u →
    ¬ (cyclotomic u (ZMod 2)) ^ 2 ∣
      ∑ n ∈ range u, ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X]) * (1 + X ^ j) ^ 2

theorem main : H1 → H2 → OMA.R_mo_262380_R1.H1 := by
  intro hprefix hendpoint m t ht _ P hP hi hdeg hfactor hsquare
  by_cases exceptional : ∃ p d e : ℕ, p.Prime ∧ 0 < d ∧ d ≤ 5 ∧ m = d * p ^ e
  · obtain ⟨p, d, e, hp, hd, hd5, rfl⟩ := exceptional
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨A, hAi, hAf, hAq⟩ :=
      frobenius_square_obstruction (p := p) hd hP (by omega) hfactor hsquare
    rw [min_eq_right (by omega : d ≤ t)] at hAq
    exact hAi.not_isUnit (no_square_small_cofactor hd hd5 hAf hAq)
  obtain ⟨u, hu, _, hsq⟩ :=
    binary_even_order_obstruction hP hi (by omega) hfactor hsquare
  have huodd : u % 2 = 1 := by
    obtain ⟨j, hj⟩ := hu
    omega
  have hupos : 0 < u := by omega
  have hu7 : 7 ≤ u := by
    by_contra! h
    have hu5 : u ≤ 5 := by omega
    have hf : cyclotomic u (ZMod 2) ∣ 1 + X ^ u := by
      simpa [CharTwo.sub_eq_add, add_comm] using cyclotomic.dvd_X_pow_sub_one u (ZMod 2)
    have hunit := no_square_small_cofactor hupos hu5 hf
      (by rwa [min_eq_right (by omega : u ≤ t)] at hsq)
    have hdeg0 := (cyclotomic.monic u (ZMod 2)).isUnit_iff.mp hunit
    have hphi := congrArg natDegree hdeg0
    rw [natDegree_cyclotomic, natDegree_one] at hphi
    exact (Nat.totient_pos.mpr hupos).ne' hphi
  by_cases h : t < u
  · rw [min_eq_left h.le] at hsq
    have hm := truncation_monic_degree (R := ZMod 2) (k := t) (by omega)
    have hd := natDegree_le_of_dvd hsq hm.monic.ne_zero
    rw [natDegree_pow, natDegree_cyclotomic, hm.natDegree_eq] at hd
    exact hprefix u t hu hu7 ht h hd hsq
  · exact hendpoint u hu hu7 (by rwa [min_eq_right (by omega : u ≤ t)] at hsq)

end OMA.R_mo_262380_R1_H1_R1

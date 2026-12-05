import OMAStatements.S_oeis_a334981

/-!
The alternating harmonic sum at 8647154647 gives a counterexample for the prime 7.
We clear the powers of 7 from its denominators and compute the resulting 7-adic
integer modulo 7^15.
-/

namespace Proof_S_oeis_a334981

open Finset
open scoped BigOperators
open OMA.S_oeis_a334981 (altH)

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private noncomputable def padH (n : ℕ) : ℚ_[7] := (altH n : ℚ)

private theorem padH_succ (n : ℕ) :
    padH (n + 1) = padH n + (-1 : ℚ_[7]) ^ (n + 2) / (↑(n + 1) : ℚ_[7]) := by
  unfold padH altH
  have he : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [he, Finset.sum_insert (by simp)]
  push_cast
  ring

private theorem sign_seven {R : Type*} [Ring R] (a b : ℕ) :
    (-1 : R) ^ (7 * a + b) = (-1 : R) ^ a * (-1 : R) ^ b := by
  rw [show 7 * a + b = 2 * (3 * a) + (a + b) by omega, pow_add, pow_mul,
    neg_one_sq, one_pow, one_mul, pow_add]

private noncomputable def unitTerm (a i : ℕ) : ℤ_[7] :=
  (-1) ^ a * (-1) ^ (i + 2) * (↑(7 * a + (i + 1)) : ℤ_[7]).inv

private theorem coe_unitTerm (a i : ℕ) (hi : i < 6) :
    (unitTerm a i : ℚ_[7]) =
      (-1 : ℚ_[7]) ^ ((7 * a + (i + 1)) + 1) / (↑(7 * a + (i + 1)) : ℚ_[7]) := by
  have hd : ¬ 7 ∣ 7 * a + (i + 1) := by omega
  have hn : ‖(↑(7 * a + (i + 1)) : ℤ_[7])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.prime_seven.coprime_iff_not_dvd).mpr hd)
  have hm := congrArg (fun x : ℤ_[7] => (x : ℚ_[7])) (PadicInt.mul_inv hn)
  simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_one] at hm
  have hz : (↑(7 * a + (i + 1)) : ℚ_[7]) ≠ 0 := by
    exact_mod_cast (by omega : 7 * a + (i + 1) ≠ 0)
  simp only [unitTerm, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_neg, PadicInt.coe_one]
  rw [show (7 * a + (i + 1)) + 1 = 7 * a + (i + 2) by omega, sign_seven]
  apply (eq_div_iff hz).mpr
  rw [mul_assoc, mul_comm _ (↑(7 * a + (i + 1)) : ℚ_[7]), hm, mul_one]

private noncomputable def unitSum (q b : ℕ) : ℤ_[7] :=
  (∑ a ∈ Finset.range q, ∑ i ∈ Finset.range 6, unitTerm a i) +
    ∑ i ∈ Finset.range b, unitTerm q i

private theorem unitSum_nextBlock (q : ℕ) : unitSum (q + 1) 0 = unitSum q 6 := by
  simp only [unitSum, Finset.sum_range_succ (n := q), Finset.sum_range_zero, add_zero]

private theorem unitSum_nextTerm (q b : ℕ) :
    unitSum q (b + 1) = unitSum q b + unitTerm q b := by
  simp only [unitSum, Finset.sum_range_succ (n := b), add_assoc]

/-- The summands at multiples of 7 give the shorter alternating harmonic sum divided by 7. -/
private theorem split (n : ℕ) :
    padH n = padH (n / 7) / 7 + (unitSum (n / 7) (n % 7) : ℚ_[7]) := by
  induction n with
  | zero => simp [padH, altH, unitSum]
  | succ n ih =>
    rw [padH_succ, ih]
    by_cases hb : n % 7 = 6
    · have hq : (n + 1) / 7 = n / 7 + 1 := by omega
      have hr : (n + 1) % 7 = 0 := by omega
      have hn : n + 1 = 7 * (n / 7 + 1) := by omega
      rw [hq, hr, hb, padH_succ, unitSum_nextBlock, hn, Nat.cast_mul]
      rw [show n + 2 = 7 * (n / 7 + 1) + 1 by omega, sign_seven]
      rw [div_mul_eq_div_div_swap]
      ring
    · have hq : (n + 1) / 7 = n / 7 := by omega
      have hr : (n + 1) % 7 = n % 7 + 1 := by omega
      have ht : n % 7 < 6 := by omega
      have hn : 7 * (n / 7) + (n % 7 + 1) = n + 1 := by omega
      rw [hq, hr, unitSum_nextTerm, PadicInt.coe_add,
        coe_unitTerm _ _ ht, hn]
      ring

private noncomputable def scaled (n : ℕ) : ℕ → ℤ_[7]
  | 0 => unitSum (n / 7) (n % 7)
  | d + 1 => 7 ^ (d + 1) * unitSum (n / 7) (n % 7) + scaled (n / 7) d

private theorem scaled_spec (n d : ℕ) (h : n < 7 ^ (d + 1)) :
    (scaled n d : ℚ_[7]) = 7 ^ d * padH n := by
  induction d generalizing n with
  | zero =>
    have hn : n / 7 = 0 := by
      apply Nat.div_eq_of_lt
      simpa using h
    simp only [scaled, pow_zero, one_mul]
    rw [split n, hn]
    simp [padH, altH]
  | succ d ih =>
    have hn : n / 7 < 7 ^ (d + 1) := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 7)).2
      simpa only [pow_succ] using h
    rw [scaled, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, ih _ hn, split n]
    rw [show ((7 : ℤ_[7]) : ℚ_[7]) = 7 by exact PadicInt.coe_natCast 7]
    ring

private def moment {R : Type*} [CommRing R] (q j : ℕ) : R :=
  ∑ a ∈ range q, (-1 : R) ^ a * (a : R) ^ j

/-- Telescoping and the binomial theorem express each alternating power sum using the
sums of lower degree. -/
private theorem moment_identity {R : Type*} [CommRing R] (q j : ℕ) :
    2 * (moment q j : R) + ∑ t ∈ range j, (j.choose t : R) * moment q t =
      (0 : R) ^ j - (-1 : R) ^ q * (q : R) ^ j := by
  have hb (a : ℕ) : ((a : R) + 1) ^ j =
      (a : R) ^ j + ∑ t ∈ range j, (j.choose t : R) * (a : R) ^ t := by
    rw [add_pow, sum_range_succ]
    simp [mul_comm, add_comm]
  have ht : ∑ a ∈ range q, ((-1 : R) ^ a * (a : R) ^ j -
      (-1 : R) ^ (a + 1) * (↑(a + 1) : R) ^ j) =
        (0 : R) ^ j - (-1 : R) ^ q * (q : R) ^ j := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [sum_range_succ, ih]
      ring
  rw [← ht]
  unfold moment
  simp only [mul_sum]
  rw [sum_comm (s := range j), ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp only [Nat.cast_add, Nat.cast_one, hb, pow_succ (-1 : R) a]
  rw [mul_add, mul_sum]
  ring_nf
  rw [sum_neg_distrib, sub_neg_eq_add]

private def moments {R : Type*} [CommRing R] (half : R) (q : ℕ) : ℕ → List R
  | 0 => []
  | j + 1 =>
    let ms := moments half q j
    ms ++ [half * ((0 : R) ^ j - (-1 : R) ^ (q % 2) * (q : R) ^ j -
      ∑ t ∈ range j, (j.choose t : R) * ms.getD t 0)]

private theorem moments_length {R : Type*} [CommRing R] (half : R) (q e : ℕ) :
    (moments half q e).length = e := by
  induction e with
  | zero => rfl
  | succ e ih => simp [moments, ih]

private theorem moments_spec {R : Type*} [CommRing R] (half : R) (hh : half * 2 = 1)
    (q e j : ℕ) (hj : j < e) : (moments half q e).getD j 0 = moment q j := by
  induction e generalizing j with
  | zero => omega
  | succ e ih =>
    rw [moments]
    by_cases h : j < e
    · rw [List.getD_append _ _ _ _ (by rwa [moments_length])]
      exact ih j h
    · have he : j = e := by omega
      subst j
      rw [List.getD_append_right _ _ _ _ (by rw [moments_length]), moments_length]
      simp only [Nat.sub_self, List.getD_cons_zero]
      have hs : (∑ t ∈ range e, (e.choose t : R) * (moments half q e).getD t 0) =
          ∑ t ∈ range e, (e.choose t : R) * moment q t := by
        apply sum_congr rfl
        intro t ht
        rw [ih t (mem_range.mp ht)]
      rw [hs, ← neg_one_pow_eq_pow_mod_two, ← moment_identity q e,
        add_sub_cancel_right, ← mul_assoc, hh, one_mul]

private def coeff (e i j : ℕ) : ZMod (7 ^ e) :=
  (-1) ^ (i + 2) * (-7) ^ j * ((↑(i + 1) : ZMod (7 ^ e))⁻¹) ^ (j + 1)

private def unitResidue (e q b : ℕ) : ZMod (7 ^ e) :=
  let ms := moments ((2 : ZMod (7 ^ e))⁻¹) q e
  ∑ j ∈ range e,
    ((∑ i ∈ range 6, coeff e i j) * ms.getD j 0 +
      (∑ i ∈ range b, coeff e i j) * ((-1) ^ (q % 2) * (q : ZMod (7 ^ e)) ^ j))

/-- Modulo 7^e, the inverse of 7a + r is r⁻¹ times the first e terms of the geometric
series with ratio −7a/r. -/
private theorem map_unitTerm (e a i : ℕ) (hi : i < 6) :
    PadicInt.toZModPow e (unitTerm a i) =
      ∑ j ∈ range e, coeff e i j * ((-1) ^ a * (a : ZMod (7 ^ e)) ^ j) := by
  let ρ : ℤ_[7] →+* ZMod (7 ^ e) := PadicInt.toZModPow e
  let d : ℤ_[7] := ↑(7 * a + (i + 1))
  let r : ZMod (7 ^ e) := ↑(i + 1)
  let z : ZMod (7 ^ e) := (-7) * (a : ZMod (7 ^ e)) * r⁻¹
  have hd : ρ d = 7 * (a : ZMod (7 ^ e)) + r := by
    simp [ρ, d, r, Nat.cast_add, Nat.cast_mul, map_ofNat]
  have hc : Nat.Coprime 7 (7 * a + (i + 1)) :=
    Nat.prime_seven.coprime_iff_not_dvd.mpr (by omega)
  have hm : ρ d * ρ d.inv = 1 := by
    rw [← map_mul, PadicInt.mul_inv (PadicInt.norm_natCast_eq_one_iff.mpr hc), map_one]
  have hr : r * r⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ ((Nat.prime_seven.coprime_iff_not_dvd.mpr
      (by omega : ¬ 7 ∣ i + 1)).symm.pow_right e)
  have hp : (7 : ZMod (7 ^ e)) ^ e = 0 := by
    exact_mod_cast ZMod.natCast_self (7 ^ e)
  have hz : z ^ e = 0 := by
    have he : z = 7 * (-(a : ZMod (7 ^ e)) * r⁻¹) := by
      dsimp [z]
      ring
    rw [he, mul_pow, hp, zero_mul]
  let s : ZMod (7 ^ e) := ∑ j ∈ range e, z ^ j
  have hprod : ρ d * (s * r⁻¹) = 1 := by
    calc
      ρ d * (s * r⁻¹) = s * (ρ d * r⁻¹) := by ac_rfl
      _ = s * (1 - z) := by
        rw [hd, add_mul, hr]
        dsimp [z]
        ring
      _ = 1 := by simp [s, geom_sum_mul_neg, hz]
  have hinv : ρ d.inv = s * r⁻¹ := by
    calc
      ρ d.inv = (ρ d * (s * r⁻¹)) * ρ d.inv := by rw [hprod, one_mul]
      _ = s * r⁻¹ := by rw [mul_right_comm, hm, one_mul]
  change ρ (unitTerm a i) = _
  simp only [unitTerm, map_mul, map_pow, map_neg, map_one]
  change (-1) ^ a * (-1) ^ (i + 2) * ρ d.inv = _
  rw [hinv, ← mul_assoc]
  dsimp only [s]
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  change (-1) ^ a * (-1) ^ (i + 2) * z ^ j * r⁻¹ =
    (-1) ^ (i + 2) * (-7) ^ j * (r⁻¹) ^ (j + 1) * ((-1) ^ a * (a : ZMod (7 ^ e)) ^ j)
  simp only [z, mul_pow, pow_succ (r⁻¹)]
  ring

private theorem map_unitSum (e q b : ℕ) (hb : b ≤ 6) :
    PadicInt.toZModPow e (unitSum q b) = unitResidue e q b := by
  have hc (a c : ℕ) (h : c ≤ 6) :
      (∑ i ∈ range c, PadicInt.toZModPow e (unitTerm a i)) =
        ∑ j ∈ range e, (∑ i ∈ range c, coeff e i j) * ((-1) ^ a * (a : ZMod (7 ^ e)) ^ j) := by
    simp_rw [sum_mul]
    rw [sum_comm (s := range e)]
    apply sum_congr rfl
    intro i hi
    exact map_unitTerm e a i ((mem_range.mp hi).trans_le h)
  have hh : ((2 : ZMod (7 ^ e))⁻¹) * 2 = 1 := by
    rw [mul_comm]
    exact ZMod.coe_mul_inv_eq_one 2 ((by decide : Nat.Coprime 2 7).pow_right e)
  simp only [unitSum, map_add, map_sum, unitResidue]
  simp_rw [hc _ 6 le_rfl, hc q b hb]
  rw [sum_comm (s := range q), ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [moments_spec _ hh q e j (mem_range.mp hj), ← neg_one_pow_eq_pow_mod_two q]
  simp only [moment, mul_sum]

private def scaledResidue (e n : ℕ) : ℕ → ZMod (7 ^ e)
  | 0 => unitResidue e (n / 7) (n % 7)
  | d + 1 => 7 ^ (d + 1) * unitResidue e (n / 7) (n % 7) + scaledResidue e (n / 7) d

private theorem map_scaled (e n d : ℕ) :
    PadicInt.toZModPow e (scaled n d) = scaledResidue e n d := by
  have hb (m : ℕ) : m % 7 ≤ 6 := by omega
  induction d generalizing n with
  | zero => simpa only [scaled, scaledResidue] using map_unitSum e (n / 7) (n % 7) (hb n)
  | succ d ih =>
    simp only [scaled, scaledResidue, map_add, map_mul, map_pow, map_ofNat,
      map_unitSum e _ _ (hb n), ih]

-- The computation uses only the twelve block sums along successive divisions by 7.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem certificate : scaledResidue 15 8647154647 11 = 0 := by
  decide +kernel

private theorem counterexample : (7 : ℤ) ^ 4 ∣ (altH 8647154647).num := by
  let n : ℕ := 8647154647
  have hscaled : (7 : ℤ_[7]) ^ 15 ∣ scaled n 11 := by
    have hm : scaled n 11 ∈ RingHom.ker
        (PadicInt.toZModPow 15 : ℤ_[7] →+* ZMod (7 ^ 15)) := by
      rw [RingHom.mem_ker, map_scaled]
      exact certificate
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hm
    exact hm
  have hmul :
      scaled n 11 * ((altH n).den : ℤ_[7]) =
        (((7 : ℤ) ^ 11 * (altH n).num : ℤ) : ℤ_[7]) := by
    apply Subtype.coe_injective
    simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_intCast,
      scaled_spec n 11 (by decide), Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [mul_assoc]
    congr 1
    unfold padH
    exact_mod_cast (Rat.mul_den_eq_num (altH n))
  have h : (7 : ℤ_[7]) ^ 15 ∣ (((7 : ℤ) ^ 11 * (altH n).num : ℤ) : ℤ_[7]) := by
    rw [← hmul]
    exact dvd_mul_of_dvd_left hscaled _
  have hz := (PadicInt.pow_p_dvd_int_iff (p := 7) 15 _).mp h
  change (7 : ℤ) ^ 15 ∣ (7 : ℤ) ^ 11 * (altH n).num at hz
  rwa [show (7 : ℤ) ^ 15 = 7 ^ 11 * 7 ^ 4 by norm_num,
    mul_dvd_mul_iff_left (by norm_num : (7 : ℤ) ^ 11 ≠ 0)] at hz

end Proof_S_oeis_a334981

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a334981.main) := by
  intro h
  exact h 8647154647 (by decide) 7 (by norm_num) Proof_S_oeis_a334981.counterexample

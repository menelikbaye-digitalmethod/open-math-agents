import OMAStatements.S_oeis_a255912
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.IntUnitsPower
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Euler-number transform is 5 modulo 100

Source: https://oeis.org/A255912 (Paul D. Hanna).

For each finite degree bound, choose an odd multiple of 25 containing the odd
part of a sufficiently large factorial. A finite alternating sum of fourth
powers of odd integers approximates the Euler logarithmic coefficients with
an explicitly divisible error. Its generating function is an integral product
of geometric and linear factors. Factorial divisibility shows that exponentiating
the error changes coefficients only by integral multiples of 100. Finally,
periodic cancellation reduces the product modulo 100 to 25 factors, and a
finite polynomial identity gives (1 + 4 X) / (1 - X).
-/

section

open scoped BigOperators

namespace OEISA255912Proof

abbrev E := OMA.S_oeis_a255912.E
abbrev a := OMA.S_oeis_a255912.a

def ghost (M k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range M, (-1 : ℤ)^j * ((2*j+1 : ℕ) : ℤ)^(4*k)

noncomputable def geometricFactor (j : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (((2*j+1 : ℕ) : ℤ)^4)^n

noncomputable def linearFactor (j : ℕ) : PowerSeries ℤ :=
  1 - PowerSeries.C (((2*j+1 : ℕ) : ℤ)^4) * PowerSeries.X

noncomputable def rationalProduct (M : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range M, if Even j then geometricFactor j else linearFactor j

end OEISA255912Proof

end

section

namespace OEISA255912Proof

/-- The odd part of a factorial large enough for every required finite degree. -/
def oddFactorial (N : ℕ) : ℕ := ordCompl[2] ((4 * N).factorial)

def modulus (N : ℕ) : ℕ := 25 * oddFactorial N

def scale (N : ℕ) : ℕ := 4 * modulus N

theorem oddFactorial_pos (N : ℕ) : 0 < oddFactorial N :=
  Nat.ordCompl_pos 2 (Nat.factorial_ne_zero _)

theorem oddFactorial_odd (N : ℕ) : Odd (oddFactorial N) := by
  apply Nat.not_even_iff_odd.mp
  intro h
  exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.factorial_ne_zero _) h.two_dvd

theorem modulus_pos (N : ℕ) : 0 < modulus N :=
  Nat.mul_pos (by norm_num) (oddFactorial_pos N)

theorem modulus_odd (N : ℕ) : Odd (modulus N) :=
  (show Odd (25 : ℕ) by decide).mul (oddFactorial_odd N)

theorem scale_pos (N : ℕ) : 0 < scale N :=
  Nat.mul_pos (by norm_num) (modulus_pos N)

theorem scale_eq (N : ℕ) : scale N = 100 * oddFactorial N := by
  unfold scale modulus
  ring

theorem oddFactorial_factorization (N : ℕ) :
    2 ^ ((4 * N).factorial.factorization 2) * oddFactorial N = (4 * N).factorial :=
  Nat.ordProj_mul_ordCompl_eq_self _ 2

theorem oddPart_dvd_oddFactorial (N l : ℕ) (hl : 1 ≤ l) (hln : l ≤ 4 * N) :
    ordCompl[2] l ∣ oddFactorial N :=
  Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.dvd_factorial hl hln) 2

theorem index_dvd (N l : ℕ) (hl : 1 ≤ l) (hln : l ≤ 2 * N) :
    l ∣ 2 ^ (2 * l - 2) * modulus N := by
  by_cases hl1 : l = 1
  · simp [hl1]
  have he : l.factorization 2 ≤ 2 * l - 2 := by
    have h := Nat.factorization_lt 2 (show l ≠ 0 by omega)
    omega
  have ho : ordCompl[2] l ∣ modulus N :=
    dvd_mul_of_dvd_right (oddPart_dvd_oddFactorial N l hl (by omega)) 25
  have h := mul_dvd_mul (Nat.pow_dvd_pow 2 he) ho
  simpa only [Nat.ordProj_mul_ordCompl_eq_self] using h

theorem factorial_dvd_scale_aux (N j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ N) :
    j.factorial ∣ 100 ^ (j - 1) * oddFactorial N ^ j := by
  by_cases hj1 : j = 1
  · simp [hj1]
  have he : j.factorial.factorization 2 ≤ 2 * (j - 1) := by
    have h := Nat.factorization_factorial_le_div_pred Nat.prime_two j
    norm_num at h
    omega
  have hp : 2 ^ (j.factorial.factorization 2) ∣ 100 ^ (j - 1) := by
    calc
      2 ^ (j.factorial.factorization 2) ∣ 2 ^ (2 * (j - 1)) := Nat.pow_dvd_pow 2 he
      _ = 4 ^ (j - 1) := by rw [pow_mul]; norm_num
      _ ∣ 100 ^ (j - 1) := pow_dvd_pow_of_dvd (by norm_num : (4 : ℕ) ∣ 100) _
  have ho : ordCompl[2] j.factorial ∣ oddFactorial N ^ j := by
    apply dvd_trans (Nat.ordCompl_dvd_ordCompl_of_dvd
      (Nat.factorial_dvd_factorial (show j ≤ 4 * N by omega)) 2)
    exact dvd_pow_self _ (show j ≠ 0 by omega)
  have h := mul_dvd_mul hp ho
  simpa only [Nat.ordProj_mul_ordCompl_eq_self] using h

theorem factorial_div_scale_pow (N j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ N) :
    ∃ z : ℤ, (scale N : ℚ) ^ j / (j.factorial : ℚ) = 100 * z := by
  obtain ⟨z, hz⟩ := factorial_dvd_scale_aux N j hj hjn
  refine ⟨z, ?_⟩
  have hf : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  apply (div_eq_iff hf).mpr
  have hzq : (100 : ℚ) ^ (j - 1) * (oddFactorial N : ℚ) ^ j = (j.factorial : ℚ) * z := by
    exact_mod_cast hz
  rw [scale_eq, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  have hj' : j = (j - 1) + 1 := by omega
  have hpow : (100 : ℚ) ^ j = 100 * (100 : ℚ) ^ (j - 1) := by
    conv_lhs => rw [hj', pow_succ]
    ring
  calc
    (100 : ℚ) ^ j * (oddFactorial N : ℚ) ^ j =
        100 * ((100 : ℚ) ^ (j - 1) * (oddFactorial N : ℚ) ^ j) := by
          rw [hpow]
          ring
    _ = 100 * ((j.factorial : ℚ) * z) := by rw [hzq]
    _ = _ := by push_cast; ring

theorem binomial_summand_dvd (M k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hd : l ∣ 2 ^ (2 * l - 2) * M) :
    (4 * (M : ℤ) * k) ∣
      ((4 * k).choose (2 * l) : ℤ) * 2 ^ (2 * l - 1) * (M : ℤ) ^ (2 * l) := by
  obtain ⟨z, hz⟩ := hd
  have hz' : (2 : ℤ) ^ (2 * l - 2) * (M : ℤ) = (l : ℤ) * z := by
    exact_mod_cast hz
  have hchoose := Nat.add_one_mul_choose_eq (4 * k - 1) (2 * l - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ 4 * k by omega),
    Nat.sub_add_cancel (show 1 ≤ 2 * l by omega)] at hchoose
  have hc0 : (4 * (k : ℤ)) * ((4 * k - 1).choose (2 * l - 1) : ℤ) =
      ((4 * k).choose (2 * l) : ℤ) * (2 * l) := by
    exact_mod_cast hchoose
  have hc : (l : ℤ) * ((4 * k).choose (2 * l) : ℤ) =
      2 * (k : ℤ) * ((4 * k - 1).choose (2 * l - 1) : ℤ) := by nlinarith
  refine ⟨((4 * k - 1).choose (2 * l - 1) : ℤ) * z * (M : ℤ) ^ (2 * l - 2), ?_⟩
  apply mul_left_cancel₀ (show (l : ℤ) ≠ 0 by omega)
  have he1 : 2 * l - 1 = (2 * l - 2) + 1 := by omega
  have he2 : 2 * l = (2 * l - 2) + 2 := by omega
  calc
    (l : ℤ) * (((4 * k).choose (2 * l) : ℤ) * 2 ^ (2 * l - 1) * (M : ℤ) ^ (2 * l)) =
        ((l : ℤ) * ((4 * k).choose (2 * l) : ℤ)) *
          2 ^ ((2 * l - 2) + 1) * (M : ℤ) ^ ((2 * l - 2) + 2) := by
      rw [← he1, ← he2]
      ring
    _ = (2 * (k : ℤ) * ((4 * k - 1).choose (2 * l - 1) : ℤ)) *
        ((2 : ℤ) ^ (2 * l - 2) * 2) * ((M : ℤ) ^ (2 * l - 2) * (M : ℤ)^2) := by
      rw [hc, pow_succ, pow_add]
    _ = (4 * (M : ℤ) * k) *
        (((4 * k - 1).choose (2 * l - 1) : ℤ) *
          ((2 : ℤ) ^ (2 * l - 2) * M) * (M : ℤ) ^ (2 * l - 2)) := by ring
    _ = _ := by rw [hz']; ring

end OEISA255912Proof

end

section

open scoped BigOperators
open PowerSeries

namespace OEISA255912Proof

theorem coeff_exp_subst_finite (D : PowerSeries ℚ) (hD : coeff 0 D = 0) (n : ℕ) :
    coeff n ((exp ℚ).subst D) =
      ∑ j ∈ Finset.range (n + 1), coeff n (D ^ j) / (j.factorial : ℚ) := by
  have hD' : D.constantCoeff = 0 := by simpa using hD
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hD')]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro j hj
    simp [coeff_exp, smul_eq_mul, div_eq_mul_inv, mul_comm]
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra h
    have hnj : n < j := by omega
    have hz : coeff n (D ^ j) = 0 :=
      coeff_of_lt_order n (lt_of_lt_of_le (by exact_mod_cast hnj)
        (le_order_pow_of_constantCoeff_eq_zero j hD'))
    exact hj (by simp [hz])

noncomputable def scaledIntegerSeries (c : ℕ) (H : PowerSeries ℤ) : PowerSeries ℚ :=
  C (c : ℚ) * PowerSeries.map (Int.castRingHom ℚ) H

theorem coeff_scaledIntegerSeries_pow (c n j : ℕ) (H : PowerSeries ℤ) :
    coeff n ((scaledIntegerSeries c H)^j) =
      (c : ℚ)^j * ((coeff n (H^j) : ℤ) : ℚ) := by
  have hp : (scaledIntegerSeries c H)^j =
      C ((c : ℚ)^j) * PowerSeries.map (Int.castRingHom ℚ) (H^j) := by
    simp only [scaledIntegerSeries, mul_pow, map_pow]
  rw [hp, coeff_C_mul, coeff_map]
  rfl

theorem sum_multiple_hundred {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, ∃ z : ℤ, f i = 100 * (z : ℚ)) :
    ∃ z : ℤ, ∑ i ∈ s, f i = 100 * (z : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z, hz⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨w, hw⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨z + w, ?_⟩
    rw [Finset.sum_insert hi, hz, hw]
    push_cast
    ring

theorem coeff_exp_scaled_sub_one (N n : ℕ) (hn : n ≤ N) (H : PowerSeries ℤ)
    (hH : coeff 0 H = 0) :
    ∃ z : ℤ, coeff n ((exp ℚ).subst (scaledIntegerSeries (scale N) H) - 1) =
      100 * (z : ℚ) := by
  have hD : coeff 0 (scaledIntegerSeries (scale N) H) = 0 := by
    rw [scaledIntegerSeries, coeff_C_mul, coeff_map]
    change (scale N : ℚ) * ((coeff 0 H : ℤ) : ℚ) = 0
    rw [hH]
    simp
  rw [map_sub, coeff_exp_subst_finite _ hD]
  by_cases hn0 : n = 0
  · subst n
    refine ⟨0, ?_⟩
    simp
  · have he : coeff n (1 : PowerSeries ℚ) = 0 := by simp [coeff_one, hn0]
    rw [he, sub_zero]
    apply sum_multiple_hundred
    intro j hj
    have hjn : j ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    by_cases hj0 : j = 0
    · subst j
      exact ⟨0, by simp [he]⟩
    · obtain ⟨z, hz⟩ := factorial_div_scale_pow N j (by omega) (hjn.trans hn)
      refine ⟨z * coeff n (H^j), ?_⟩
      rw [coeff_scaledIntegerSeries_pow]
      calc
        (scale N : ℚ)^j * ((coeff n (H^j) : ℤ) : ℚ) / (j.factorial : ℚ) =
            ((scale N : ℚ)^j / (j.factorial : ℚ)) * ((coeff n (H^j) : ℤ) : ℚ) := by ring
        _ = 100 * (z * coeff n (H^j) : ℤ) := by rw [hz]; push_cast; ring

theorem product_exp_coeff_congr (N n : ℕ) (hn : n ≤ N) (R H : PowerSeries ℤ)
    (hH : coeff 0 H = 0) :
    ∃ z : ℤ,
      coeff n (PowerSeries.map (Int.castRingHom ℚ) R *
        (exp ℚ).subst (scaledIntegerSeries (scale N) H)) =
          ((coeff n R : ℤ) : ℚ) + 100 * (z : ℚ) := by
  have hs : ∃ z : ℤ,
      coeff n (PowerSeries.map (Int.castRingHom ℚ) R *
        ((exp ℚ).subst (scaledIntegerSeries (scale N) H) - 1)) = 100 * (z : ℚ) := by
    rw [coeff_mul]
    apply sum_multiple_hundred
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    obtain ⟨z, hz⟩ := coeff_exp_scaled_sub_one N p.2 (by omega) H hH
    refine ⟨coeff p.1 R * z, ?_⟩
    rw [hz, coeff_map]
    simp only [Int.coe_castRingHom]
    push_cast
    ring
  obtain ⟨z, hz⟩ := hs
  refine ⟨z, ?_⟩
  simp only [mul_sub, mul_one, map_sub, coeff_map, Int.coe_castRingHom] at hz
  linarith

end OEISA255912Proof

end

section

open scoped BigOperators
open Finset PowerSeries

namespace OEISA255912Proof

def signedEuler (n : ℕ) : ℤ := (-1)^n * E n

lemma signedEuler_zero : signedEuler 0 = 1 := by
  simp [signedEuler, E, OMA.S_oeis_a255912.E]

lemma signedEuler_succ (n : ℕ) :
    signedEuler (n+1) = -∑ k ∈ range (n+1),
      ((2*(n+1)).choose (2*k) : ℤ) * signedEuler k := by
  unfold signedEuler
  unfold E
  rw [OMA.S_oeis_a255912.E.eq_2 n]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => (-1:ℤ)^(n+1) *
    ((-1)^(n+1-k+1) * ((2*(n+1)).choose (2*k) : ℤ) * OMA.S_oeis_a255912.E k))]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n+1 := by have := mem_range.mp hk; omega
  have hs : (-1:ℤ)^(n+1) * (-1)^(n+1-k+1) = -((-1)^k) := by
    rw [← pow_add]
    have hidx : n+1+(n+1-k+1) = 2*(n+1-k)+k+1 := by omega
    rw [hidx, pow_add, pow_add, pow_mul]
    norm_num
  calc
    (-1:ℤ)^(n+1) * ((-1)^(n+1-k+1) *
        ((2*(n+1)).choose (2*k) : ℤ) * E k) =
      ((-1)^(n+1) * (-1)^(n+1-k+1)) *
        ((2*(n+1)).choose (2*k) : ℤ) * E k := by ring
    _ = -(((2*(n+1)).choose (2*k) : ℤ) * ((-1)^k * E k)) := by rw [hs]; ring

lemma signedEuler_convolution (n : ℕ) :
    (∑ k ∈ range (n+1), ((2*n).choose (2*k) : ℤ) * signedEuler k) =
      if n=0 then 1 else 0 := by
  cases n with
  | zero => simp [signedEuler_zero]
  | succ n =>
    rw [sum_range_succ]
    simp only [Nat.choose_self, Int.natCast_one, one_mul, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte]
    rw [signedEuler_succ]
    ring

noncomputable def expQ (x : ℚ) : PowerSeries ℚ := rescale x (PowerSeries.exp ℚ)
noncomputable def coshQ : PowerSeries ℚ := C (1/2) * (expQ 1 + expQ (-1))
noncomputable def sechQ : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then (signedEuler (n/2) : ℚ)/(n.factorial : ℚ) else 0
noncomputable def ecoeff (n : ℕ) (f : PowerSeries ℚ) : ℚ :=
  (n.factorial : ℚ) * coeff n f

lemma ecoeff_add (n : ℕ) (f g : PowerSeries ℚ) :
    ecoeff n (f+g) = ecoeff n f + ecoeff n g := by
  simp [ecoeff, mul_add]

lemma ecoeff_C_mul (n : ℕ) (c : ℚ) (f : PowerSeries ℚ) :
    ecoeff n (C c * f) = c * ecoeff n f := by
  simp [ecoeff, coeff_C_mul, mul_left_comm]

lemma ecoeff_expQ (n : ℕ) (x : ℚ) : ecoeff n (expQ x) = x^n := by
  simp [ecoeff, expQ, PowerSeries.coeff_exp]
  field_simp

lemma ecoeff_sech_even (n : ℕ) : ecoeff (2*n) sechQ = (signedEuler n : ℚ) := by
  simp [ecoeff, sechQ, Nat.even_mul, Nat.mul_div_right]
  field_simp

lemma ecoeff_sech_odd (n : ℕ) : ecoeff (2*n+1) sechQ = 0 := by
  simp [ecoeff, sechQ, Nat.even_add, Nat.even_mul]

lemma ecoeff_cosh_even (n : ℕ) : ecoeff (2*n) coshQ = 1 := by
  rw [coshQ, ecoeff_C_mul, ecoeff_add, ecoeff_expQ, ecoeff_expQ]
  norm_num [pow_mul]

lemma ecoeff_cosh_odd (n : ℕ) : ecoeff (2*n+1) coshQ = 0 := by
  rw [coshQ, ecoeff_C_mul, ecoeff_add, ecoeff_expQ, ecoeff_expQ]
  simp [pow_add, pow_mul]

lemma ecoeff_mul (n : ℕ) (f g : PowerSeries ℚ) :
    ecoeff n (f*g) = ∑ k ∈ range (n+1),
      (n.choose k : ℚ) * ecoeff k f * ecoeff (n-k) g := by
  simp only [ecoeff, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hchoose : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n-k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [← hchoose]
  ring

lemma sum_range_pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ k ∈ range (2*n), f k = ∑ k ∈ range n, (f (2*k) + f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ]
    simp only [add_assoc]

lemma cosh_mul_sech : coshQ * sechQ = 1 := by
  apply PowerSeries.ext
  intro m
  apply (mul_left_cancel₀ (show (m.factorial : ℚ) ≠ 0 by positivity))
  change ecoeff m (coshQ*sechQ) = ecoeff m 1
  rw [mul_comm coshQ, ecoeff_mul]
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [sum_range_succ, sum_range_pairs]
    simp only [ecoeff_sech_even, ecoeff_sech_odd, mul_zero, zero_mul, add_zero]
    have hterm : ∀ k ∈ range n,
        ((2*n).choose (2*k) : ℚ) * (signedEuler k : ℚ) * ecoeff (2*n-2*k) coshQ =
        ((2*n).choose (2*k) : ℚ) * (signedEuler k : ℚ) := by
      intro k hk
      rw [show 2*n-2*k = 2*(n-k) by omega, ecoeff_cosh_even, mul_one]
    rw [sum_congr rfl hterm]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, ecoeff_cosh_even 0,
      mul_one]
    rw [show (∑ x ∈ range n, ((2*n).choose (2*x) : ℚ) * (signedEuler x : ℚ)) +
        (signedEuler n : ℚ) = ∑ x ∈ range (n+1),
          ((2*n).choose (2*x) : ℚ) * (signedEuler x : ℚ) by
        rw [sum_range_succ]; simp]
    have hc := congrArg (Int.castRingHom ℚ) (signedEuler_convolution n)
    by_cases hn : n=0
    · simpa [ecoeff, coeff_one, hn] using hc
    · simpa [ecoeff, coeff_one, Nat.mul_eq_zero, hn] using hc
  · rw [show 2*n+1+1 = 2*(n+1) by omega, sum_range_pairs]
    have hterm : ∀ k ∈ range (n+1),
        (((2*n+1).choose (2*k) : ℚ) * ecoeff (2*k) sechQ * ecoeff (2*n+1-2*k) coshQ +
        ((2*n+1).choose (2*k+1) : ℚ) * ecoeff (2*k+1) sechQ * ecoeff (2*n+1-(2*k+1)) coshQ) = 0 := by
      intro k hk
      have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [show 2*n+1-2*k = 2*(n-k)+1 by omega, ecoeff_cosh_odd, ecoeff_sech_odd]
      ring
    rw [sum_eq_zero hterm]
    simp [ecoeff, coeff_one]

lemma expQ_zero : expQ 0 = 1 := by simp [expQ]

lemma expQ_mul (x y : ℚ) : expQ x * expQ y = expQ (x+y) :=
  PowerSeries.exp_mul_exp_eq_exp_add x y

noncomputable def oddExpSum (M : ℕ) : PowerSeries ℚ :=
  ∑ j ∈ range M, C ((-1:ℚ)^j) * expQ (2*j+1)

lemma oddExpSum_identity (M : ℕ) :
    (expQ 1 + expQ (-1)) * oddExpSum M = 1-C ((-1:ℚ)^M)*expQ (2*M) := by
  induction M with
  | zero => simp [oddExpSum, expQ_zero]
  | succ M ih =>
    rw [oddExpSum, sum_range_succ]
    change (expQ 1 + expQ (-1)) *
      (oddExpSum M + C ((-1:ℚ)^M)*expQ (2*M+1)) = _
    rw [mul_add, ih]
    have he : (expQ 1 + expQ (-1)) * (C ((-1:ℚ)^M)*expQ (2*M+1)) =
        C ((-1:ℚ)^M) * (expQ (2*(M+1)) + expQ (2*M)) := by
      calc
        _ = C ((-1:ℚ)^M) * (expQ 1 * expQ (2*M+1) + expQ (-1) * expQ (2*M+1)) := by ring
        _ = _ := by rw [expQ_mul, expQ_mul]; congr 2 <;> congr 1 <;> ring
    rw [he]
    simp only [Nat.cast_add, Nat.cast_one, pow_add, pow_one, mul_neg_one, map_neg]
    ring

lemma oddExpSum_eq (M : ℕ) (hM : Odd M) :
    oddExpSum M = C (1/2) * (1+expQ (2*M)) * sechQ := by
  have h := oddExpSum_identity M
  rw [hM.neg_one_pow] at h
  simp only [map_neg, map_one, neg_one_mul, sub_neg_eq_add] at h
  calc
    oddExpSum M = (coshQ*sechQ) * oddExpSum M := by rw [cosh_mul_sech]; simp
    _ = C (1/2) * ((expQ 1+expQ (-1))*oddExpSum M) * sechQ := by unfold coshQ; ring
    _ = _ := by rw [h]

lemma ecoeff_oddExpSum (M n : ℕ) :
    ecoeff n (oddExpSum M) = ∑ j ∈ range M, (-1:ℚ)^j * (2*j+1)^n := by
  simp only [oddExpSum, ecoeff, map_sum, mul_sum, coeff_C_mul, expQ, coeff_rescale,
    coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
  apply sum_congr rfl
  intro j hj
  field_simp

lemma ecoeff_exp_mul_sech (n : ℕ) (x : ℚ) :
    ecoeff (2*n) (expQ x * sechQ) = ∑ l ∈ range (n+1),
      ((2*n).choose (2*l) : ℚ) * x^(2*l) * (signedEuler (n-l) : ℚ) := by
  rw [mul_comm (expQ x) sechQ, ecoeff_mul, sum_range_succ, sum_range_pairs]
  simp only [ecoeff_sech_even, ecoeff_sech_odd, mul_zero, zero_mul, add_zero]
  have hterm : ∀ k ∈ range n,
      ((2*n).choose (2*k) : ℚ) * (signedEuler k : ℚ) * ecoeff (2*n-2*k) (expQ x) =
      ((2*n).choose (2*k) : ℚ) * (signedEuler k : ℚ) * x^(2*(n-k)) := by
    intro k hk
    rw [show 2*n-2*k=2*(n-k) by omega, ecoeff_expQ]
  rw [sum_congr rfl hterm]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, ecoeff_expQ, pow_zero,
    mul_one]
  have hsplit : (∑ k ∈ range n, ((2*n).choose (2*k) : ℚ) * (signedEuler k : ℚ) * x^(2*(n-k))) +
      (signedEuler n : ℚ) = ∑ k ∈ range (n+1),
        ((2*n).choose (2*k) : ℚ) * (signedEuler k : ℚ) * x^(2*(n-k)) := by
    rw [sum_range_succ]
    simp
  rw [hsplit, ← sum_range_reflect]
  apply sum_congr rfl
  intro l hl
  have hl' : l≤n := Nat.le_of_lt_succ (mem_range.mp hl)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hl']
  have hc : (2*n).choose (2*(n-l)) = (2*n).choose (2*l) := by
    rw [show 2*(n-l)=2*n-2*l by omega, Nat.choose_symm (by omega)]
  rw [hc]
  ring

lemma odd_power_sum_identity (M n : ℕ) (hM : Odd M) :
    (∑ j ∈ range M, (-1:ℚ)^j * (2*j+1)^(2*n)) =
      (signedEuler n : ℚ) + ∑ l ∈ Icc 1 n,
        ((2*n).choose (2*l) : ℚ) * 2^(2*l-1) * (M:ℚ)^(2*l) *
          (signedEuler (n-l) : ℚ) := by
  rw [← ecoeff_oddExpSum, oddExpSum_eq M hM]
  rw [mul_assoc, ecoeff_C_mul, add_mul, one_mul, ecoeff_add,
    ecoeff_sech_even, ecoeff_exp_mul_sech]
  have hsplit : (∑ l ∈ range (n+1), ((2*n).choose (2*l) : ℚ) *
      (2*M)^(2*l) * (signedEuler (n-l) : ℚ)) = (signedEuler n : ℚ) +
      ∑ l ∈ Icc 1 n, ((2*n).choose (2*l) : ℚ) *
        (2*M)^(2*l) * (signedEuler (n-l) : ℚ) := by
    rw [show range (n+1) = Icc 0 n by ext k; simp,
      ← insert_Icc_add_one_left_eq_Icc (show 0≤n by omega)]
    rw [sum_insert (by simp)]
    simp
  rw [hsplit]
  calc
    _ = (signedEuler n : ℚ) + ∑ l ∈ Icc 1 n,
      (1/2) * (((2*n).choose (2*l) : ℚ) * (2*M)^(2*l) * (signedEuler (n-l) : ℚ)) := by
        rw [← mul_sum]; ring
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro l hl
      have hl' : 1≤l := (mem_Icc.mp hl).1
      have hp : (2:ℚ)^(2*l) = 2 * 2^(2*l-1) := by
        rw [← pow_succ', show 2*l-1+1=2*l by omega]
      rw [mul_pow, hp]
      ring

lemma signedEuler_even (n : ℕ) : signedEuler (2*n) = E (2*n) := by
  simp [signedEuler, pow_mul]

lemma ghost_sub_euler (M k : ℕ) (hM : Odd M) :
    ghost M k - E (2*k) = ∑ l ∈ Icc 1 (2*k),
      ((4*k).choose (2*l) : ℤ) * 2^(2*l-1) * (M:ℤ)^(2*l) *
        signedEuler (2*k-l) := by
  have h := odd_power_sum_identity M (2*k) hM
  rw [signedEuler_even] at h
  have hidx : 2*(2*k)=4*k := by omega
  rw [hidx] at h
  have hi : ghost M k = E (2*k) + ∑ l ∈ Icc 1 (2*k),
      ((4*k).choose (2*l) : ℤ) * 2^(2*l-1) * (M:ℤ)^(2*l) *
        signedEuler (2*k-l) := by
    unfold ghost
    exact_mod_cast h
  linarith

lemma ghost_euler_dvd (N k : ℕ) (hk : 1≤k) (hkN : k≤N) :
    (scale N : ℤ) * k ∣ ghost (modulus N) k - E (2*k) := by
  rw [ghost_sub_euler _ _ (modulus_odd N)]
  change (4*(modulus N : ℤ)*k) ∣ _
  apply Finset.dvd_sum
  intro l hl
  have hld := index_dvd N l (mem_Icc.mp hl).1 (by have := (mem_Icc.mp hl).2; omega)
  exact dvd_mul_of_dvd_left (binomial_summand_dvd _ k l hk (mem_Icc.mp hl).1 hld) _

lemma ghost_log_diff (N k : ℕ) (hk : 1≤k) (hkN : k≤N) :
    ∃ z : ℤ, ((ghost (modulus N) k : ℚ) - (E (2*k) : ℚ))/(k:ℚ) =
      (scale N : ℚ) * z := by
  obtain ⟨z, hz⟩ := ghost_euler_dvd N k hk hkN
  refine ⟨z, ?_⟩
  have hk0 : (k:ℚ) ≠ 0 := by positivity
  apply (div_eq_iff hk0).mpr
  have hzq : (ghost (modulus N) k : ℚ) - (E (2*k) : ℚ) =
      (scale N : ℚ) * k * z := by exact_mod_cast hz
  rw [hzq]
  ring

lemma euler_log_diff (N k : ℕ) (hk : 1≤k) (hkN : k≤N) :
    ∃ z : ℤ, ((E (2*k) : ℚ) - (ghost (modulus N) k : ℚ))/(k:ℚ) =
      (scale N : ℚ) * z := by
  obtain ⟨z, hz⟩ := ghost_log_diff N k hk hkN
  refine ⟨-z, ?_⟩
  rw [Int.cast_neg]
  rw [show (E (2*k) : ℚ) - (ghost (modulus N) k : ℚ) =
      -((ghost (modulus N) k : ℚ) - (E (2*k) : ℚ)) by ring, neg_div, hz]
  ring

end OEISA255912Proof

end

section

open scoped BigOperators
open PowerSeries

namespace OEISA255912Proof

theorem coeff_mul_fin {K : Type*} [CommSemiring K] (R S : PowerSeries K) (n : ℕ) :
    coeff n (R * S) = ∑ i : Fin (n + 1), coeff i.val R * coeff (n - i.val) S := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]

theorem derivative_map_int (R : PowerSeries ℤ) :
    derivative ℚ (PowerSeries.map (Int.castRingHom ℚ) R) =
      PowerSeries.map (Int.castRingHom ℚ) (derivative ℤ R) := by
  ext n
  simp [coeff_derivative]

theorem exp_subst_coeff_zero (D : PowerSeries ℚ) (hD : coeff 0 D = 0) :
    coeff 0 ((exp ℚ).subst D) = 1 := by
  have hD' : constantCoeff D = 0 := by simpa only [coeff_zero_eq_constantCoeff] using hD
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hD'),
    finsum_eq_single _ 0]
  · simp
  · intro j hj
    simp only [coeff_zero_eq_constantCoeff, map_pow, hD', zero_pow hj, smul_zero]

theorem product_exp_coeff_eq_a (N : ℕ) (R D : PowerSeries ℚ) (g : ℕ → ℤ)
    (hR0 : coeff 0 R = 1)
    (hR : derivative ℚ R = R * mk (fun n => (g (n + 1) : ℚ)))
    (hD0 : coeff 0 D = 0)
    (hD : ∀ k, 1 ≤ k → k ≤ N →
      coeff k D = ((E (2 * k) : ℚ) - (g k : ℚ)) / (k : ℚ)) :
    ∀ n, n ≤ N → coeff n (R * (exp ℚ).subst D) = a n := by
  let F := R * (exp ℚ).subst D
  let H := mk (fun n => (g (n + 1) : ℚ)) + derivative ℚ D
  have hDsubst : HasSubst D := HasSubst.of_constantCoeff_zero'
    (by simpa only [coeff_zero_eq_constantCoeff] using hD0)
  have hF0 : coeff 0 F = 1 := by
    simp [F, coeff_mul_fin, hR0, exp_subst_coeff_zero D hD0]
  have hF : derivative ℚ F = H * F := by
    dsimp [F, H]
    rw [Derivation.leibniz, derivative_subst hDsubst, derivative_exp, hR]
    simp only [smul_eq_mul]
    ring
  have hH (i : ℕ) (hi : i < N) : coeff i H = (E (2 * (i + 1)) : ℚ) := by
    dsimp [H]
    rw [map_add, coeff_mk, coeff_derivative, hD (i + 1) (by omega) (by omega)]
    push_cast
    field_simp
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero =>
      change coeff 0 F = OMA.S_oeis_a255912.a 0
      rw [OMA.S_oeis_a255912.a]
      exact hF0
    | succ n =>
      change coeff (n + 1) F = OMA.S_oeis_a255912.a (n + 1)
      rw [OMA.S_oeis_a255912.a]
      change coeff (n + 1) F =
        (∑ k : Fin (n + 1), (E (2 * (k.val + 1)) : ℚ) * a (n - k.val)) /
          ((n : ℚ) + 1)
      apply (eq_div_iff (by positivity : (n : ℚ) + 1 ≠ 0)).mpr
      have hc := congrArg (coeff n) hF
      rw [coeff_derivative, coeff_mul_fin H F n] at hc
      calc
        coeff (n + 1) F * ((n : ℚ) + 1) =
            ∑ i : Fin (n + 1), coeff i.val H * coeff (n - i.val) F := hc
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hH i.val (by omega), ih (n - i.val) (by omega) (by omega)]

end OEISA255912Proof

end

section

open scoped BigOperators
open PowerSeries

namespace OEISA255912Proof

noncomputable def geom {R : Type*} [Semiring R] (r : R) : PowerSeries R :=
  PowerSeries.mk fun n => r ^ n

noncomputable def lin {R : Type*} [Ring R] (r : R) : PowerSeries R :=
  1 - PowerSeries.C r * PowerSeries.X

@[simp] theorem coeff_geom {R : Type*} [Semiring R] (r : R) (n : ℕ) :
    PowerSeries.coeff n (geom r) = r ^ n := by simp [geom]

@[simp] theorem constantCoeff_geom {R : Type*} [Semiring R] (r : R) :
    PowerSeries.constantCoeff (geom r) = 1 := by simp [geom]

@[simp] theorem constantCoeff_lin {R : Type*} [Ring R] (r : R) :
    PowerSeries.constantCoeff (lin r) = 1 := by simp [lin]

theorem geom_mul_lin {R : Type*} [CommRing R] (r : R) :
    geom r * lin r = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
      rw [lin, mul_sub, mul_one]
      simp only [map_sub]
      rw [show geom r * (C r * X) = (C r * geom r) * X by ring]
      simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul, pow_succ, mul_comm]

theorem lin_mul_geom {R : Type*} [CommRing R] (r : R) :
    lin r * geom r = 1 := by rw [mul_comm, geom_mul_lin]

theorem derivative_geom {R : Type*} [CommRing R] (r : R) :
    PowerSeries.derivative R (geom r) = C r * geom r ^ 2 := by
  have h := congrArg (PowerSeries.derivative R) (geom_mul_lin r)
  simp only [Derivation.leibniz, lin, map_sub, PowerSeries.derivative_one,
    PowerSeries.derivative_C, PowerSeries.derivative_X, zero_smul, smul_eq_mul,
    mul_one, add_zero, zero_sub] at h
  have h' : PowerSeries.derivative R (geom r) * lin r = C r * geom r := by
    dsimp [lin]
    linear_combination h
  calc
    PowerSeries.derivative R (geom r) =
        (PowerSeries.derivative R (geom r) * lin r) * geom r := by
          rw [mul_assoc, lin_mul_geom, mul_one]
    _ = C r * geom r ^ 2 := by rw [h']; ring

theorem map_geom {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (r : R) :
    PowerSeries.map f (geom r) = geom (f r) := by
  ext n
  simp [geom]

theorem map_lin {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (r : R) :
    PowerSeries.map f (lin r) = lin (f r) := by simp [lin]

def oddBase (j : ℕ) : ℤ := ((2*j+1 : ℕ) : ℤ)^4

noncomputable def factor (j : ℕ) : PowerSeries ℤ :=
  if Even j then geometricFactor j else linearFactor j

theorem geometricFactor_eq (j : ℕ) : geometricFactor j = geom (oddBase j) := rfl
theorem linearFactor_eq (j : ℕ) : linearFactor j = lin (oddBase j) := rfl

@[simp] theorem rationalProduct_coeff_zero (M : ℕ) :
    PowerSeries.coeff 0 (rationalProduct M) = 1 := by
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, rationalProduct, map_prod]
  apply Finset.prod_eq_one
  intro j hj
  split_ifs <;> simp [geometricFactor_eq, linearFactor_eq]

theorem derivative_factor (j : ℕ) :
    PowerSeries.derivative ℤ (factor j) =
      (C ((-1 : ℤ)^j * oddBase j) * geom (oddBase j)) * factor j := by
  by_cases hj : Even j
  · have hs : (-1 : ℤ)^j = 1 := hj.neg_one_pow
    simp only [factor, if_pos hj, geometricFactor_eq, hs, one_mul]
    rw [derivative_geom]
    ring
  · have hs : (-1 : ℤ)^j = -1 := (Nat.not_even_iff_odd.mp hj).neg_one_pow
    simp only [factor, if_neg hj, linearFactor_eq, hs, neg_one_mul, map_neg]
    rw [mul_assoc, geom_mul_lin, mul_one]
    simp [lin, Derivation.leibniz, smul_eq_mul]

noncomputable def ghostSeries (M : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ Finset.range M, C ((-1 : ℤ)^j * oddBase j) * geom (oddBase j)

theorem ghostSeries_coeff (M n : ℕ) :
    PowerSeries.coeff n (ghostSeries M) = ghost M (n+1) := by
  simp only [ghostSeries, map_sum, PowerSeries.coeff_C_mul, coeff_geom, ghost]
  apply Finset.sum_congr rfl
  intro j hj
  rw [oddBase, mul_assoc, ← pow_succ', ← pow_mul]

theorem derivative_rationalProduct (M : ℕ) :
    PowerSeries.derivative ℤ (rationalProduct M) =
      ghostSeries M * rationalProduct M := by
  induction M with
  | zero => simp [rationalProduct, ghostSeries, PowerSeries.derivative_one]
  | succ M ih =>
      have hR : rationalProduct (M+1) = rationalProduct M * factor M := by
        simp [rationalProduct, factor, Finset.prod_range_succ]
      have hG : ghostSeries (M+1) = ghostSeries M +
          C ((-1 : ℤ)^M * oddBase M) * geom (oddBase M) := by
        simp [ghostSeries, Finset.sum_range_succ]
      rw [hR, hG, Derivation.leibniz, ih, derivative_factor]
      simp only [smul_eq_mul]
      ring

theorem rationalProduct_coeff_recurrence (M n : ℕ) :
    (n+1 : ℤ) * PowerSeries.coeff (n+1) (rationalProduct M) =
      ∑ k : Fin (n+1), ghost M (k+1) * PowerSeries.coeff (n-k) (rationalProduct M) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ghost M (k+1) * PowerSeries.coeff (n-k) (rationalProduct M)) (n+1)]
  have h := congrArg (PowerSeries.coeff n) (derivative_rationalProduct M)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [ghostSeries_coeff, Nat.succ_eq_add_one,
    mul_comm] using h

theorem rationalProduct_derivative (M : ℕ) :
    PowerSeries.derivative ℤ (rationalProduct M) =
      rationalProduct M * PowerSeries.mk (fun n => ghost M (n+1)) := by
  rw [derivative_rationalProduct, mul_comm]
  congr 1
  ext n
  simp [ghostSeries_coeff]

end OEISA255912Proof

end

section

open scoped BigOperators
open PowerSeries

namespace OEISA255912Proof

def base100 (j : ℕ) : ZMod 100 := ((2*j+1 : ℕ) : ZMod 100)^4

noncomputable def factor100 (j : ℕ) : PowerSeries (ZMod 100) :=
  if Even j then geom (base100 j) else lin (base100 j)

noncomputable def product100 (M : ℕ) : PowerSeries (ZMod 100) :=
  ∏ j ∈ Finset.range M, factor100 j

theorem map_factor100 (j : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod 100)) (factor j) = factor100 j := by
  by_cases h : Even j <;>
    simp [factor, factor100, h, geometricFactor_eq, linearFactor_eq, map_geom, map_lin,
      oddBase, base100]

theorem map_rationalProduct100 (M : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod 100)) (rationalProduct M) = product100 M := by
  change PowerSeries.map (Int.castRingHom (ZMod 100))
    (∏ j ∈ Finset.range M, factor j) = _
  simp [product100, map_factor100]

theorem base100_add25 (j : ℕ) : base100 (j+25) = base100 j := by
  simp only [base100, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring_nf
  rw [show (6765201 : ZMod 100) = 1 by decide,
    show (1061208 : ZMod 100) = 8 by decide,
    show (62424 : ZMod 100) = 24 by decide,
    show (1632 : ZMod 100) = 32 by decide]

theorem factor100_add50 (j : ℕ) : factor100 (j+50) = factor100 j := by
  have hb : base100 (j+50) = base100 j := by
    rw [show j+50=(j+25)+25 by omega, base100_add25, base100_add25]
  simp [factor100, hb, Nat.even_add, show Even 50 by decide]

theorem factor100_pair (j : ℕ) : factor100 j * factor100 (j+25) = 1 := by
  have hp : Even (j+25) ↔ ¬ Even j := by
    simp [Nat.even_add, show ¬ Even 25 by decide]
  by_cases h : Even j
  · simp [factor100, hp, h, base100_add25, geom_mul_lin]
  · simp [factor100, hp, h, base100_add25, lin_mul_geom]

theorem product100_fifty : product100 50 = 1 := by
  change (∏ j ∈ Finset.range (25+25), factor100 j) = 1
  rw [Finset.prod_range_add, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j hj
  simpa [Nat.add_comm] using factor100_pair j

theorem product100_add_fifty_mul (q m : ℕ) :
    product100 (50*q+m) = product100 (50*q) * product100 m := by
  rw [product100, Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hp : Function.Periodic factor100 50 := factor100_add50
  simpa [Nat.add_comm, Nat.mul_comm] using (hp.nat_mul q) j

theorem product100_fifty_mul (q : ℕ) : product100 (50*q) = 1 := by
  induction q with
  | zero => simp [product100]
  | succ q ih =>
      rw [show 50*(q+1)=50*q+50 by omega, product100_add_fifty_mul, ih,
        product100_fifty, one_mul]

theorem product100_of_odd_dvd (M : ℕ) (hodd : Odd M) (h25 : 25 ∣ M) :
    product100 M = product100 25 := by
  obtain ⟨m,rfl⟩ := h25
  have hm : Odd m := (Nat.odd_mul.mp hodd).2
  obtain ⟨q,hq⟩ := hm
  have he : 25*m=50*q+25 := by omega
  rw [he, product100_add_fifty_mul, product100_fifty_mul, one_mul]

noncomputable def linPoly100 (j : ℕ) : Polynomial (ZMod 100) :=
  1 - Polynomial.C (base100 j) * Polynomial.X

noncomputable def numerator100 (M : ℕ) : Polynomial (ZMod 100) :=
  ∏ j ∈ Finset.range M, if Even j then 1 else linPoly100 j

noncomputable def denominator100 (M : ℕ) : Polynomial (ZMod 100) :=
  ∏ j ∈ Finset.range M, if Even j then linPoly100 j else 1

theorem coe_linPoly100 (j : ℕ) :
    (linPoly100 j : PowerSeries (ZMod 100)) = lin (base100 j) := by
  simp [linPoly100, lin]

theorem denominator100_constantCoeff (M : ℕ) :
    PowerSeries.constantCoeff (denominator100 M : PowerSeries (ZMod 100)) = 1 := by
  induction M with
  | zero => simp [denominator100]
  | succ M ih =>
      simp only [denominator100, Finset.prod_range_succ, Polynomial.coe_mul, map_mul]
      change PowerSeries.constantCoeff (denominator100 M : PowerSeries (ZMod 100)) * _ = 1
      rw [ih]
      by_cases h : Even M <;> simp [h, coe_linPoly100]

theorem denominator100_unit (M : ℕ) :
    IsUnit (denominator100 M : PowerSeries (ZMod 100)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, denominator100_constantCoeff]
  exact isUnit_one

theorem denominator100_mul_product (M : ℕ) :
    (denominator100 M : PowerSeries (ZMod 100)) * product100 M = numerator100 M := by
  induction M with
  | zero => simp [denominator100, numerator100, product100]
  | succ M ih =>
      have hD : denominator100 (M+1) = denominator100 M *
          (if Even M then linPoly100 M else 1) := by
        simp [denominator100, Finset.prod_range_succ]
      have hN : numerator100 (M+1) = numerator100 M *
          (if Even M then 1 else linPoly100 M) := by
        simp [numerator100, Finset.prod_range_succ]
      have hP : product100 (M+1) = product100 M * factor100 M := by
        simp [product100, Finset.prod_range_succ]
      rw [hD, hN, hP, Polynomial.coe_mul, Polynomial.coe_mul]
      by_cases h : Even M
      · simp only [if_pos h, Polynomial.coe_one, factor100, if_pos h, coe_linPoly100,
          mul_one]
        calc
          _ = ((denominator100 M : PowerSeries (ZMod 100)) * product100 M) *
              (lin (base100 M) * geom (base100 M)) := by ring
          _ = _ := by rw [lin_mul_geom, mul_one, ih]
      · simp only [if_neg h, Polynomial.coe_one, factor100, if_neg h, coe_linPoly100,
          mul_one]
        rw [← mul_assoc, ih]

theorem product100_twentyfive
    (certificate : numerator100 25 * (1 - Polynomial.X) =
      denominator100 25 * (1 + 4 * Polynomial.X)) :
    product100 25 = (1 + 4 * X) * geom (1 : ZMod 100) := by
  have hc := congrArg (fun p : Polynomial (ZMod 100) =>
    (p : PowerSeries (ZMod 100))) certificate
  have h4 : ((4 : Polynomial (ZMod 100)) : PowerSeries (ZMod 100)) = 4 :=
    map_ofNat (Polynomial.coeToPowerSeries.ringHom :
      Polynomial (ZMod 100) →+* PowerSeries (ZMod 100)) 4
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X, Polynomial.coe_add, h4] at hc
  have h : product100 25 * (1-X) = (1+4*X) := by
    apply (denominator100_unit 25).mul_left_cancel
    rw [← mul_assoc, denominator100_mul_product]
    exact hc
  calc
    product100 25 = (product100 25 * (1-X)) * geom (1 : ZMod 100) := by
      rw [mul_assoc]
      have hi : (1-X : PowerSeries (ZMod 100)) * geom 1 = 1 := by
        simpa [lin] using lin_mul_geom (1 : ZMod 100)
      rw [hi, mul_one]
    _ = _ := by rw [h]

theorem rationalProduct_coeff_mod100_of_certificate
    (certificate : numerator100 25 * (1 - Polynomial.X) =
      denominator100 25 * (1 + 4 * Polynomial.X))
    (M n : ℕ) (hodd : Odd M) (h25 : 25 ∣ M)
    (hn : 0 < n) : PowerSeries.coeff n (rationalProduct M) % 100 = 5 := by
  have hs := map_rationalProduct100 M
  rw [product100_of_odd_dvd M hodd h25, product100_twentyfive certificate] at hs
  have hc := congrArg (PowerSeries.coeff n) hs
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have he : ((1+4*X) * geom (1 : ZMod 100) : PowerSeries (ZMod 100)) =
      geom 1 + geom 1 * X + geom 1 * X + geom 1 * X + geom 1 * X := by
    ring
  rw [he] at hc
  simp [PowerSeries.coeff_map, coeff_geom, PowerSeries.coeff_succ_mul_X] at hc
  exact (ZMod.intCast_eq_intCast_iff' _ 5 100).mp hc

end OEISA255912Proof

end

section

open scoped BigOperators
open Finset Polynomial

namespace OEISA255912Proof

theorem grouped_products_certificate {R : Type*} [CommMonoid R] (L : ZMod 100 → R) :
    (∏ j ∈ range 25, if Even j then 1 else L (base100 j)) =
        (L 1 ^ 2 * L 21 ^ 2 * L 25 ^ 2 * L 81 ^ 2) * L 41 ^ 4 ∧
    (∏ j ∈ range 25, if Even j then L (base100 j) else 1) =
        (L 1 ^ 2 * L 21 ^ 2 * L 25 ^ 2 * L 81 ^ 2) * (L 25 * L 61 ^ 4) := by
  have hb0 : base100 0 = 1 := by decide
  have he0 : Even (0 : ℕ) := by decide
  have hb1 : base100 1 = 81 := by decide
  have he1 : ¬ Even (1 : ℕ) := by decide
  have hb2 : base100 2 = 25 := by decide
  have he2 : Even (2 : ℕ) := by decide
  have hb3 : base100 3 = 1 := by decide
  have he3 : ¬ Even (3 : ℕ) := by decide
  have hb4 : base100 4 = 61 := by decide
  have he4 : Even (4 : ℕ) := by decide
  have hb5 : base100 5 = 41 := by decide
  have he5 : ¬ Even (5 : ℕ) := by decide
  have hb6 : base100 6 = 61 := by decide
  have he6 : Even (6 : ℕ) := by decide
  have hb7 : base100 7 = 25 := by decide
  have he7 : ¬ Even (7 : ℕ) := by decide
  have hb8 : base100 8 = 21 := by decide
  have he8 : Even (8 : ℕ) := by decide
  have hb9 : base100 9 = 21 := by decide
  have he9 : ¬ Even (9 : ℕ) := by decide
  have hb10 : base100 10 = 81 := by decide
  have he10 : Even (10 : ℕ) := by decide
  have hb11 : base100 11 = 41 := by decide
  have he11 : ¬ Even (11 : ℕ) := by decide
  have hb12 : base100 12 = 25 := by decide
  have he12 : Even (12 : ℕ) := by decide
  have hb13 : base100 13 = 41 := by decide
  have he13 : ¬ Even (13 : ℕ) := by decide
  have hb14 : base100 14 = 81 := by decide
  have he14 : Even (14 : ℕ) := by decide
  have hb15 : base100 15 = 21 := by decide
  have he15 : ¬ Even (15 : ℕ) := by decide
  have hb16 : base100 16 = 21 := by decide
  have he16 : Even (16 : ℕ) := by decide
  have hb17 : base100 17 = 25 := by decide
  have he17 : ¬ Even (17 : ℕ) := by decide
  have hb18 : base100 18 = 61 := by decide
  have he18 : Even (18 : ℕ) := by decide
  have hb19 : base100 19 = 41 := by decide
  have he19 : ¬ Even (19 : ℕ) := by decide
  have hb20 : base100 20 = 61 := by decide
  have he20 : Even (20 : ℕ) := by decide
  have hb21 : base100 21 = 1 := by decide
  have he21 : ¬ Even (21 : ℕ) := by decide
  have hb22 : base100 22 = 25 := by decide
  have he22 : Even (22 : ℕ) := by decide
  have hb23 : base100 23 = 81 := by decide
  have he23 : ¬ Even (23 : ℕ) := by decide
  have hb24 : base100 24 = 1 := by decide
  have he24 : Even (24 : ℕ) := by decide
  constructor <;>
    simp only [prod_range_succ, prod_range_zero, hb0, he0, hb1, he1, hb2, he2, hb3, he3, hb4, he4, hb5, he5, hb6, he6, hb7, he7, hb8, he8, hb9, he9, hb10, he10, hb11, he11, hb12, he12, hb13, he13, hb14, he14, hb15, he15, hb16, he16, hb17, he17, hb18, he18, hb19, he19, hb20, he20, hb21, he21, hb22, he22, hb23, he23, hb24, he24,
      ↓reduceIte, mul_one, one_mul, pow_succ, pow_zero] <;> ac_rfl

theorem small_polynomial_certificate {R : Type*} [CommRing R]
    (x : R) (h100 : (100:R)=0) :
    (1-41*x)^4*(1-x) = (1-25*x)*(1-61*x)^4*(1+4*x) := by
  linear_combination
    (13845841*x^6 + 1971445*x^5 - 275782*x^4 + 10666*x^3 - 171*x^2 + x) * h100

theorem finite_polynomial_certificate :
    numerator100 25 * (1-Polynomial.X) =
      denominator100 25 * (1+4*Polynomial.X) := by
  let L : ZMod 100 → Polynomial (ZMod 100) := fun r => 1-Polynomial.C r*Polynomial.X
  have hgroup := grouped_products_certificate L
  have hn : numerator100 25 =
      (L 1^2*L 21^2*L 25^2*L 81^2)*L 41^4 := by
    exact hgroup.1
  have hd : denominator100 25 =
      (L 1^2*L 21^2*L 25^2*L 81^2)*(L 25*L 61^4) := by
    exact hgroup.2
  have h100 : (100 : Polynomial (ZMod 100))=0 := by
    have h := congrArg (Polynomial.C : ZMod 100 → Polynomial (ZMod 100))
      (show (100:ZMod 100)=0 by decide)
    simpa only [map_ofNat, map_zero] using h
  have hs : L 41^4*(1-Polynomial.X) = (L 25*L 61^4)*(1+4*Polynomial.X) := by
    simpa only [L, map_ofNat] using small_polynomial_certificate (Polynomial.X : Polynomial (ZMod 100)) h100
  rw [hn, hd, mul_assoc, hs, mul_assoc]
  ac_rfl

theorem rationalProduct_coeff_mod100 (M n : ℕ) (hodd : Odd M) (h25 : 25 ∣ M)
    (hn : 0<n) : PowerSeries.coeff n (rationalProduct M) % 100 = 5 :=
  rationalProduct_coeff_mod100_of_certificate finite_polynomial_certificate M n hodd h25 hn

end OEISA255912Proof

end

section

open scoped BigOperators
open PowerSeries

namespace OEISA255912Proof

noncomputable def correctionCoeff (N k : ℕ) : ℤ :=
  if h : 1 ≤ k ∧ k ≤ N then Classical.choose (euler_log_diff N k h.1 h.2) else 0

noncomputable def correctionSeries (N : ℕ) : PowerSeries ℤ :=
  mk (correctionCoeff N)

theorem correctionSeries_coeff_zero (N : ℕ) : coeff 0 (correctionSeries N) = 0 := by
  simp [correctionSeries, correctionCoeff]

theorem correction_log_coeff (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    coeff k (scaledIntegerSeries (scale N) (correctionSeries N)) =
      ((E (2*k) : ℚ) - (ghost (modulus N) k : ℚ))/(k : ℚ) := by
  rw [scaledIntegerSeries, coeff_C_mul, coeff_map]
  change (scale N : ℚ) * ((coeff k (correctionSeries N) : ℤ) : ℚ) = _
  rw [correctionSeries, coeff_mk, correctionCoeff, dif_pos ⟨hk, hkN⟩]
  exact (Classical.choose_spec (euler_log_diff N k hk hkN)).symm

theorem rationalProduct_map_derivative (M : ℕ) :
    derivative ℚ (PowerSeries.map (Int.castRingHom ℚ) (rationalProduct M)) =
      PowerSeries.map (Int.castRingHom ℚ) (rationalProduct M) *
        mk (fun n => (ghost M (n+1) : ℚ)) := by
  rw [derivative_map_int, rationalProduct_derivative, map_mul]
  congr 1

theorem coefficient_integral_congr (n : ℕ) :
    ∃ m : ℤ, a n = (m : ℚ) ∧
      m % 100 = coeff n (rationalProduct (modulus n)) % 100 := by
  let R := rationalProduct (modulus n)
  let H := correctionSeries n
  have hH : coeff 0 H = 0 := correctionSeries_coeff_zero n
  have hD : coeff 0 (scaledIntegerSeries (scale n) H) = 0 := by
    rw [scaledIntegerSeries, coeff_C_mul, coeff_map]
    change (scale n : ℚ) * ((coeff 0 H : ℤ) : ℚ) = 0
    rw [hH]
    simp
  have hR : coeff 0 (PowerSeries.map (Int.castRingHom ℚ) R) = 1 := by
    rw [coeff_map]
    simp [R, rationalProduct_coeff_zero]
  have heq := product_exp_coeff_eq_a n
    (PowerSeries.map (Int.castRingHom ℚ) R) (scaledIntegerSeries (scale n) H)
    (ghost (modulus n)) hR (rationalProduct_map_derivative (modulus n)) hD
    (fun k hk hkN => correction_log_coeff n k hk hkN) n le_rfl
  obtain ⟨z, hz⟩ := product_exp_coeff_congr n n le_rfl R H hH
  refine ⟨coeff n R + 100*z, ?_, ?_⟩
  · rw [← heq, hz]
    push_cast
    rfl
  · simp [Int.add_emod, R]

theorem all_coefficients_mod100 :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, a n = (m : ℚ) ∧ m % 100 = 5 := by
  intro n hn
  obtain ⟨m, hm, hmod⟩ := coefficient_integral_congr n
  refine ⟨m, hm, hmod.trans ?_⟩
  exact rationalProduct_coeff_mod100 (modulus n) n (modulus_odd n)
    (by simp [modulus]) (by omega)

end OEISA255912Proof

end

theorem OMA.solution : type_of% @OMA.S_oeis_a255912.main := by
  exact OEISA255912Proof.all_coefficients_mod100

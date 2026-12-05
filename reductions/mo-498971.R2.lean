import OMAStatements.S_mo_498971
import Mathlib

/-!
# Local multiplicative orders for the Wagstaff Chebyshev test

This follows Alexey Dolotov's Single-Pass reduction, restricted to pairs in
which one prime is 3 modulo 8. For a prime q ≥ 5, compute the order of -2
modulo q and the order of 3 + 2√2 in the quadratic algebra modulo q.
If these orders are p and 4d, the remaining local test is divisibility of
p - 2 by the order of -2 modulo 3d. Each order can be computed modulo q
or 3d. The earlier reduction mo-498971.R1 proves necessity and
splits sufficiency by p modulo 4.

The source for Dolotov's reduction is https://github.com/dolonet/wagstaff-chebyshev.
-/

-- uses note #464075
namespace OMA.R_mo_498971_R2

/-- The prime-power case of the Nagell–Ljunggren equation at base -2.
See Bennett and Levin, Proposition 1, https://arxiv.org/abs/1312.4037. -/
def H1 : Prop := ∀ p r e : ℕ, p.Prime → 5 ≤ p → r.Prime → 2 ≤ e →
    3 * r ^ e ≠ 2 ^ p + 1

/-- Uniqueness of the local prime when one participant is 3 modulo 8. -/
def H2 : Prop := ∀ p r s : ℕ, p.Prime → 5 ≤ p → r.Prime → s.Prime → r % 8 = 3 →
    (∀ q : ℕ, q = r ∨ q = s →
      orderOf (-2 : ZMod q) = p ∧
      ∃ d : ℕ, orderOf (⟨3, 2⟩ : QuadraticAlgebra (ZMod q) 2 0) = 4 * d ∧
        orderOf (-2 : ZMod (3 * d)) ∣ p - 2) → r = s

open Polynomial
open scoped QuadraticAlgebra

/-- Twice the Chebyshev value times the unit power is its squared power plus one. -/
lemma trace_product {A : Type*} [CommRing A] (a b : A)
    (hab : a * b = 1) (hs : a + b = 2 * 3) (m : ℕ) :
    2 * (((Chebyshev.T ℤ (m : ℤ)).eval 3 : ℤ) : A) * a ^ m = a ^ (2 * m) + 1 := by
  have tr : a ^ m + b ^ m = 2 * (((Chebyshev.T ℤ (m : ℤ)).eval 3 : ℤ) : A) := by
    calc
      a ^ m + b ^ m = (dickson 1 (1 : A) m).eval (a + b) :=
        (dickson_one_one_eval_add_inv a b hab m).symm
      _ = (Chebyshev.C A (m : ℤ)).eval (2 * 3) := by
        rw [dickson_one_one_eq_chebyshev_C, hs]
      _ = ((Chebyshev.C A (m : ℤ)).comp (2 * X)).eval 3 := by simp
      _ = 2 * (((Chebyshev.T ℤ (m : ℤ)).eval 3 : ℤ) : A) := by
        rw [Chebyshev.C_comp_two_mul_X]
        have h := Chebyshev.algebraMap_eval_T (R' := A) (3 : ℤ) (m : ℤ)
        simpa using congrArg (fun x : A => 2 * x) h.symm
  rw [← tr, add_mul, ← pow_add, ← mul_pow, mul_comm b a, hab, one_pow, two_mul]

lemma local_trace (q m : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    (q : ℤ) ∣ (Chebyshev.T ℤ (m : ℤ)).eval 3 ↔
      (⟨3, 2⟩ : QuadraticAlgebra (ZMod q) 2 0) ^ (2 * m) = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  let A := QuadraticAlgebra (ZMod q) 2 0
  let a : A := ⟨3, 2⟩
  let b : A := ⟨3, -2⟩
  let z : ℤ := (Chebyshev.T ℤ (m : ℤ)).eval 3
  have hab : a * b = 1 := by ext <;> norm_num [a, b, A]
  have hs : a + b = 2 * 3 := by ext <;> norm_num [a, b, A]
  have h := trace_product a b hab hs m
  change 2 * (z : A) * a ^ m = a ^ (2 * m) + 1 at h
  change (q : ℤ) ∣ z ↔ a ^ (2 * m) = -1
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hz
    have hza : (z : A) = 0 := by
      apply QuadraticAlgebra.ext
      · exact hz
      · rfl
    rw [hza, mul_zero, zero_mul] at h
    linear_combination -h
  · intro ha
    have hzero : 2 * (z : A) = 0 := calc
      2 * (z : A) = (2 * (z : A) * a ^ m) * b ^ m := by
        rw [mul_assoc, ← mul_pow, hab, one_pow, mul_one]
      _ = 0 := by rw [h, ha, neg_add_cancel, zero_mul]
    have hz : (2 : ZMod q) * (z : ZMod q) = 0 := by
      simpa [A] using congrArg QuadraticAlgebra.re hzero
    have h2 : (2 : ZMod q) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
    exact (mul_eq_zero.mp hz).resolve_left h2

/-- At a prime 3 modulo 8, Frobenius conjugates 1 + √2 to 1 - √2. -/
lemma prime_passes (q m : ℕ) (hq : q.Prime) (h8 : q % 8 = 3) (hm : q + 1 = 4 * m) :
    (q : ℤ) ∣ (Chebyshev.T ℤ (m : ℤ)).eval 3 := by
  have : Fact q.Prime := ⟨hq⟩
  let A := QuadraticAlgebra (ZMod q) 2 0
  let t : A := QuadraticAlgebra.omega
  have : CharP A q := charP_of_injective_algebraMap
    (QuadraticAlgebra.algebraMap_injective (R := ZMod q) (a := 2) (b := 0)) q
  have ht : t ^ 2 = 2 := by
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp only [map_ofNat, map_zero, zero_mul, add_zero]
  have h2 : (2 : ZMod q) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have hns : ¬ IsSquare (2 : ZMod q) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have hp : (2 : ZMod q) ^ (q / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one q h2 with h | h
    · exact False.elim (hns ((ZMod.euler_criterion q h2).mpr h))
    · exact h
  have hpA : (2 : A) ^ (q / 2) = -1 := by
    simpa only [map_pow, map_ofNat, map_neg, map_one] using congrArg (algebraMap (ZMod q) A) hp
  have htq : t ^ q = -t := calc
    t ^ q = t ^ (2 * (q / 2) + 1) := by congr 1; omega
    _ = -t := by rw [pow_succ, pow_mul, ht, hpA, neg_one_mul]
  have hf : (1 + t) ^ q = 1 - t := by
    rw [add_pow_char, one_pow, htq, sub_eq_add_neg]
  have hnorm : (1 + t) ^ (q + 1) = -1 := by
    rw [pow_succ, hf]
    linear_combination -ht
  have hunit : (1 + t) ^ 2 = (⟨3, 2⟩ : A) := by
    ext <;> norm_num [pow_two, t, A]
  apply (local_trace q m hq (by omega)).mpr
  rw [← hunit, ← pow_mul, ← hnorm]
  congr 1
  omega

lemma neg_two_power (t k : ℕ) (hk : Odd k) :
    (-2 : ZMod t) ^ k = 1 ↔ t ∣ 2 ^ k + 1 := by
  rw [hk.neg_pow, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -h

lemma times_three (k : ℕ) (hk : Odd k) : 3 * ((2 ^ k + 1) / 3) = 2 ^ k + 1 := by
  apply Nat.mul_div_cancel'
  apply (neg_two_power 3 k hk).mp
  rw [show (-2 : ZMod 3) = 1 by decide, one_pow]

/-- For p > 3, cancelling the factor 3 removes it altogether. -/
lemma three_not_dvd {p N : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ho : Odd p)
    (hN : 3 * N = 2 ^ p + 1) : ¬ 3 ∣ N := by
  rintro ⟨k, hk⟩
  have h9 : 9 ∣ 2 ^ p + 1 := ⟨k, by omega⟩
  have h := orderOf_dvd_of_pow_eq_one ((neg_two_power 9 p ho).mpr h9)
  have h3 : orderOf (-2 : ZMod 9) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  rw [h3] at h
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
  omega

lemma order_quarter {M : Type*} [Monoid M] {a : M} {m : ℕ}
    (hfull : a ^ (4 * m) = 1) (hhalf : a ^ (2 * m) ≠ 1) :
    ∃ d : ℕ, orderOf a = 4 * d ∧ d ∣ m := by
  obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one hfull
  have hnot : ¬ orderOf a ∣ 2 * m := fun h => hhalf (orderOf_dvd_iff_pow_eq_one.mp h)
  have hcOdd : Odd c := by
    rcases Nat.even_or_odd c with ⟨k, hk⟩ | ho
    · exfalso
      apply hnot
      refine ⟨k, ?_⟩
      rw [hk, Nat.mul_add] at hc
      omega
    · exact ho
  have hcop : Nat.Coprime 4 c := by
    simpa using hcOdd.coprime_two_left.pow_left 2
  have h4 : 4 ∣ orderOf a := hcop.dvd_of_dvd_mul_right (by rw [← hc]; exact dvd_mul_right _ _)
  obtain ⟨d, hd⟩ := h4
  refine ⟨d, hd, c, ?_⟩
  rw [hd, Nat.mul_assoc] at hc
  omega

lemma base_order {p N q : ℕ} (hp : p.Prime) (hpo : Odd p) (hq : q.Prime)
    (hq3 : q ≠ 3) (hN : 3 * N = 2 ^ p + 1) :
    q ∣ N ↔ orderOf (-2 : ZMod q) = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [orderOf_eq_prime_iff, neg_two_power _ _ hpo, ← hN]
  have hnot : ¬ q ∣ 3 := fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)
  constructor
  · intro hd
    refine ⟨dvd_mul_of_dvd_right hd 3, ?_⟩
    intro h
    have hz : (3 : ZMod q) = 0 := by linear_combination -h
    exact hnot ((ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast hz))
  · exact fun h => (hq.dvd_mul.mp h.1).resolve_left hnot

lemma factor_residue {p q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hpo : Odd p)
    (horder : orderOf (-2 : ZMod q) = p) : q % 8 = 1 ∨ q % 8 = 3 := by
  have : Fact q.Prime := ⟨hq⟩
  have hbase : (-2 : ZMod q) ^ p = 1 := horder ▸ pow_orderOf_eq_one _
  apply (ZMod.exists_sq_eq_neg_two_iff hq2).mp
  obtain ⟨k, hk⟩ := hpo
  refine ⟨(-2 : ZMod q) ^ (k + 1), ?_⟩
  rw [← pow_add, show k + 1 + (k + 1) = p + 1 by omega, pow_succ, hbase, one_mul]

/-- The unique norm-one involution is -1, even when the quadratic algebra splits. -/
lemma half_order {q d : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hd : 0 < d)
    (ho : orderOf (⟨3, 2⟩ : QuadraticAlgebra (ZMod q) 2 0) = 4 * d) :
    (⟨3, 2⟩ : QuadraticAlgebra (ZMod q) 2 0) ^ (2 * d) = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  let A := QuadraticAlgebra (ZMod q) 2 0
  let a : A := ⟨3, 2⟩
  let x := a ^ (2 * d)
  have hfull : a ^ (4 * d) = 1 := ho ▸ pow_orderOf_eq_one _
  have hxx : x * x = 1 := by
    change a ^ (2 * d) * a ^ (2 * d) = 1
    rw [← pow_add, show 2 * d + 2 * d = 4 * d by omega, hfull]
  have hnot : x ≠ 1 := by
    intro he
    have hdvd : orderOf a ∣ 2 * d := orderOf_dvd_of_pow_eq_one he
    change orderOf a = 4 * d at ho
    rw [ho] at hdvd
    have := Nat.le_of_dvd (by omega : 0 < 2 * d) hdvd
    omega
  have hn : a * star a = 1 := by ext <;> norm_num [a, A]
  have hxn : x * star x = 1 := by
    change a ^ (2 * d) * star (a ^ (2 * d)) = 1
    rw [star_pow, ← mul_pow, hn, one_pow]
  have hfixed : star x = x := calc
    star x = (x * x) * star x := by rw [hxx, one_mul]
    _ = x := by rw [mul_assoc, hxn, mul_one]
  have him : -x.im = x.im := congrArg QuadraticAlgebra.im hfixed
  have h2 : (2 : ZMod q) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have him0 : x.im = 0 := (mul_eq_zero.mp
    (show (2 : ZMod q) * x.im = 0 by linear_combination -him)).resolve_left h2
  have hre : x.re ^ 2 = 1 := by
    simpa only [A, QuadraticAlgebra.re_mul, him0, mul_zero, add_zero,
      QuadraticAlgebra.re_one, pow_two] using congrArg QuadraticAlgebra.re hxx
  change x = -1
  rcases sq_eq_one_iff.mp hre with h | h
  · exact False.elim (hnot (QuadraticAlgebra.ext h him0))
  · exact QuadraticAlgebra.ext h (by simpa [A] using him0)

/-- An exact local test using two orders and the small exponent p - 2. -/
lemma local_orders {p m q : ℕ} (hindex : Odd (p - 2)) (hmo : Odd m)
    (hq : q.Prime) (hq2 : q ≠ 2) (hm : 3 * m = 2 ^ (p - 2) + 1) :
    (q : ℤ) ∣ (Chebyshev.T ℤ (m : ℤ)).eval 3 ↔
      ∃ d : ℕ, orderOf (⟨3, 2⟩ : QuadraticAlgebra (ZMod q) 2 0) = 4 * d ∧
        orderOf (-2 : ZMod (3 * d)) ∣ p - 2 := by
  have : Fact q.Prime := ⟨hq⟩
  let A := QuadraticAlgebra (ZMod q) 2 0
  let a : A := ⟨3, 2⟩
  rw [local_trace q m hq hq2]
  change a ^ (2 * m) = -1 ↔ ∃ d : ℕ, orderOf a = 4 * d ∧ _
  have hdvd (d : ℕ) : orderOf (-2 : ZMod (3 * d)) ∣ p - 2 ↔ d ∣ m := by
    rw [orderOf_dvd_iff_pow_eq_one, neg_two_power _ _ hindex, ← hm]
    exact Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)
  constructor
  · intro hhalf
    have hfull : a ^ (4 * m) = 1 := by
      rw [show 4 * m = 2 * m * 2 by omega, pow_mul, hhalf]; ring
    have hnot : a ^ (2 * m) ≠ 1 := by
      intro h
      have he : (-1 : A) = 1 := hhalf.symm.trans h
      have hqeq : (-1 : ZMod q) = 1 := by simpa [A] using congrArg QuadraticAlgebra.re he
      exact (Ring.neg_one_ne_one_of_char_ne_two (by rwa [ZMod.ringChar_zmod_n])) hqeq
    obtain ⟨d, hd, hdm⟩ := order_quarter hfull hnot
    exact ⟨d, hd, (hdvd d).mpr hdm⟩
  · rintro ⟨d, hd, hlocal⟩
    obtain ⟨c, hc⟩ := (hdvd d).mp hlocal
    rw [hc, Nat.odd_mul] at hmo
    have hdpos : 0 < d := by obtain ⟨k, hk⟩ := hmo.1; omega
    have hneg := half_order hq hq2 hdpos hd
    rw [hc, ← Nat.mul_assoc, pow_mul, hneg, hmo.2.neg_one_pow]

lemma prime_three_mod_four (N : ℕ) : N % 4 = 3 → ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q % 4 = 3 := by
  induction N using Nat.recOnMul with
  | zero => norm_num
  | one => norm_num
  | prime q hq => exact fun h => ⟨q, hq, dvd_rfl, h⟩
  | mul a b iha ihb =>
    intro h
    have tab : ∀ i j : Fin 4, (i.val * j.val) % 4 = 3 → i.val = 3 ∨ j.val = 3 := by decide
    rcases tab ⟨a % 4, Nat.mod_lt _ (by decide)⟩ ⟨b % 4, Nat.mod_lt _ (by decide)⟩
      (by simpa only [← Nat.mul_mod] using h) with ha | hb
    · obtain ⟨q, hq, hd, h4⟩ := iha ha
      exact ⟨q, hq, dvd_mul_of_dvd_left hd _, h4⟩
    · obtain ⟨q, hq, hd, h4⟩ := ihb hb
      exact ⟨q, hq, dvd_mul_of_dvd_right hd _, h4⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_498971.main := by
  intro powers pairs p hp hpo
  let N := (2 ^ p + 1) / 3
  let m := (2 ^ (p - 2) + 1) / 3
  change N.Prime ↔ (N : ℤ) ∣ (Chebyshev.T ℤ (m : ℤ)).eval 3
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k, hk⟩ := hpo
    omega
  have hindex : Odd (p - 2) := by
    obtain ⟨k, hk⟩ := hpo
    exact ⟨k - 1, by omega⟩
  have hN : 3 * N = 2 ^ p + 1 := times_three p hpo
  have hm : 3 * m = 2 ^ (p - 2) + 1 := times_three (p - 2) hindex
  have hd8 : 8 ∣ 2 ^ p := (show 2 ^ 3 ∣ 2 ^ p from pow_dvd_pow 2 hp3)
  have h8 : N % 8 = 3 := by omega
  have hfour : N + 1 = 4 * m := by
    have h : 2 ^ p = 2 ^ (p - 2) * 4 := calc
      2 ^ p = 2 ^ ((p - 2) + 2) := by congr 1; omega
      _ = _ := by rw [pow_add]; norm_num
    omega
  refine ⟨fun h => prime_passes N m h h8 hfour, ?_⟩
  intro pass
  by_cases h5 : 5 ≤ p
  · have no3 := three_not_dvd hp h5 hpo hN
    have hmo : Odd m := Nat.odd_iff.mpr (by omega)
    have facts (q : ℕ) (hq : q.Prime) (hd : q ∣ N) :
        (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (-2 : ZMod q) = p ∧
        ∃ d : ℕ, orderOf (⟨3, 2⟩ : QuadraticAlgebra (ZMod q) 2 0) = 4 * d ∧
          orderOf (-2 : ZMod (3 * d)) ∣ p - 2 := by
      have hq2 : q ≠ 2 := by rintro rfl; omega
      have ho := (base_order hp hpo hq (by rintro rfl; exact no3 hd) hN).mp hd
      have hqZ : (q : ℤ) ∣ (N : ℤ) := by exact_mod_cast hd
      exact ⟨factor_residue hq hq2 hpo ho, ho, (local_orders hindex hmo hq hq2 hm).mp
        (hqZ.trans pass)⟩
    obtain ⟨r, hr, hrd, hr4⟩ := prime_three_mod_four N (by omega)
    have hr8 : r % 8 = 3 := by rcases (facts r hr hrd).1 with h | h <;> omega
    have hpp : IsPrimePow N := isPrimePow_iff_unique_prime_dvd.mpr
      ⟨r, ⟨hr, hrd⟩, by
        rintro s ⟨hs, hsd⟩
        apply Eq.symm
        apply pairs p r s hp h5 hr hs hr8
        rintro q (rfl | rfl)
        · exact (facts q hr hrd).2
        · exact (facts q hs hsd).2⟩
    obtain ⟨q, e, hq, he, hpow⟩ := (isPrimePow_nat_iff N).mp hpp
    by_cases h1 : e = 1
    · simpa [← hpow, h1] using hq
    · exact False.elim (powers p q e hp h5 hq (by omega) (hpow ▸ hN))
  · have he : p = 3 := by
      obtain ⟨k, hk⟩ := hpo
      omega
    subst p
    decide

end OMA.R_mo_498971_R2

import OMAReductions.R_oeis_a250405_R1
import Mathlib

/-!
# A250405, reduction R1, hypothesis H1: `T 4294967295`

`k = 2 ^ 32 - 1 = 3 * 5 * 17 * 257 * 65537` (the five Fermat primes `2 ^ (2 ^ j) + 1`).

1. `g i = 3 ^ b0 * 5 ^ b1 * 17 ^ b2 * 257 ^ b3 * 65537 ^ b4`, where `b0 .. b4` are the binary
   digits of `i`. By multiplicativity of the totient on these coprime factors and
   `φ (2 ^ (2 ^ j) + 1) = 2 ^ (2 ^ j)`, we get `φ (g i) = 2 ^ i` for `i < 32`; in particular
   `g` is injective on `range 32`.
2. Each `g i` divides `k`, so `(range 32).image g ⊆ divisors k`; this image has 32 elements,
   and `divisors k = divisors 3 * ... * divisors 65537` has at most `2 ^ 5 = 32` elements
   (`Nat.divisors_mul`, `Finset.card_mul_le`). Hence `divisors k = (range 32).image g`.
3. So the multiset `(divisors k).map φ` is `(range 32).map (2 ^ ·)`, which is
   `properDivisors (2 ^ 32)` by `Nat.properDivisors_prime_pow`.
-/

open Pointwise

/-- The divisor of `2 ^ 32 - 1` indexed by the binary digits of `i`. -/
def a250405_g (i : ℕ) : ℕ :=
  3 ^ (i % 2) * 5 ^ (i / 2 % 2) * 17 ^ (i / 4 % 2) * 257 ^ (i / 8 % 2) * 65537 ^ (i / 16 % 2)

/-- Totient of `p ^ b` for a prime `p = 2 ^ m + 1` and `b ≤ 1`. -/
theorem a250405_tot_pow (p m b : ℕ) (hp : p.Prime) (hpm : p = 2 ^ m + 1) (hb : b < 2) :
    Nat.totient (p ^ b) = 2 ^ (m * b) := by
  interval_cases b
  · simp
  · rw [pow_one, mul_one, Nat.totient_prime hp, hpm, Nat.add_sub_cancel]

/-- `φ (g i) = 2 ^ i` for `i < 32`. -/
theorem a250405_tot_g (i : ℕ) (hi : i < 32) : Nat.totient (a250405_g i) = 2 ^ i := by
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p257 : Nat.Prime 257 := by norm_num
  have p65537 : Nat.Prime 65537 := by norm_num
  have c1 : Nat.Coprime (3 ^ (i % 2)) (5 ^ (i / 2 % 2)) := Nat.Coprime.pow _ _ (by norm_num)
  have c2 : Nat.Coprime (3 ^ (i % 2) * 5 ^ (i / 2 % 2)) (17 ^ (i / 4 % 2)) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow _ _ (by norm_num)) (Nat.Coprime.pow _ _ (by norm_num))
  have c3 : Nat.Coprime (3 ^ (i % 2) * 5 ^ (i / 2 % 2) * 17 ^ (i / 4 % 2))
      (257 ^ (i / 8 % 2)) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow _ _ (by norm_num))
      (Nat.Coprime.pow _ _ (by norm_num))) (Nat.Coprime.pow _ _ (by norm_num))
  have c4 : Nat.Coprime (3 ^ (i % 2) * 5 ^ (i / 2 % 2) * 17 ^ (i / 4 % 2) * 257 ^ (i / 8 % 2))
      (65537 ^ (i / 16 % 2)) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (Nat.Coprime.pow _ _ (by norm_num))
          (Nat.Coprime.pow _ _ (by norm_num)))
        (Nat.Coprime.pow _ _ (by norm_num)))
      (Nat.Coprime.pow _ _ (by norm_num))
  unfold a250405_g
  rw [Nat.totient_mul c4, Nat.totient_mul c3, Nat.totient_mul c2, Nat.totient_mul c1,
    a250405_tot_pow 3 1 _ p3 (by norm_num) (Nat.mod_lt _ (by norm_num)),
    a250405_tot_pow 5 2 _ p5 (by norm_num) (Nat.mod_lt _ (by norm_num)),
    a250405_tot_pow 17 4 _ p17 (by norm_num) (Nat.mod_lt _ (by norm_num)),
    a250405_tot_pow 257 8 _ p257 (by norm_num) (Nat.mod_lt _ (by norm_num)),
    a250405_tot_pow 65537 16 _ p65537 (by norm_num) (Nat.mod_lt _ (by norm_num)),
    ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

/-- Each `g i` divides `2 ^ 32 - 1`. -/
theorem a250405_g_dvd (i : ℕ) : a250405_g i ∣ 4294967295 := by
  have h : (4294967295 : ℕ) = 3 ^ 1 * 5 ^ 1 * 17 ^ 1 * 257 ^ 1 * 65537 ^ 1 := by norm_num
  rw [h]
  unfold a250405_g
  refine mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul ?_ ?_) ?_) ?_) ?_ <;>
    exact pow_dvd_pow _ (by omega)

/-- `g` is injective on `range 32`. -/
theorem a250405_injOn : Set.InjOn a250405_g (Finset.range 32 : Set ℕ) := by
  intro i hi j hj hij
  have hi' : i < 32 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
  have hj' : j < 32 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
  have h2 : 2 ^ i = 2 ^ j := by
    rw [← a250405_tot_g i hi', ← a250405_tot_g j hj', hij]
  exact Nat.pow_right_injective (le_refl 2) h2

/-- Card bound for pointwise products. -/
theorem a250405_card_mul_le (s t : Finset ℕ) (a b : ℕ) (hs : s.card ≤ a) (ht : t.card ≤ b) :
    (s * t).card ≤ a * b :=
  Finset.card_mul_le.trans (Nat.mul_le_mul hs ht)

/-- A prime has at most two divisors. -/
theorem a250405_card_div_prime (p : ℕ) (hp : p.Prime) : (Nat.divisors p).card ≤ 2 := by
  rw [Nat.Prime.divisors hp]
  exact Finset.card_le_two

/-- The divisors of `2 ^ 32 - 1` are exactly the `g i`, `i < 32`. -/
theorem a250405_divisors :
    Nat.divisors 4294967295 = (Finset.range 32).image a250405_g := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨i, -, rfl⟩ := hd
    rw [Nat.mem_divisors]
    exact ⟨a250405_g_dvd i, by norm_num⟩
  · rw [Finset.card_image_of_injOn a250405_injOn, Finset.card_range]
    have h : (4294967295 : ℕ) = 3 * 5 * 17 * 257 * 65537 := by norm_num
    rw [h, Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul]
    exact a250405_card_mul_le _ _ 16 2
      (a250405_card_mul_le _ _ 8 2
        (a250405_card_mul_le _ _ 4 2
          (a250405_card_mul_le _ _ 2 2
            (a250405_card_div_prime 3 (by norm_num))
            (a250405_card_div_prime 5 (by norm_num)))
          (a250405_card_div_prime 17 (by norm_num)))
        (a250405_card_div_prime 257 (by norm_num)))
      (a250405_card_div_prime 65537 (by norm_num))

theorem OMA.solution : OMA.R_oeis_a250405_R1.H1 := by
  unfold OMA.R_oeis_a250405_R1.H1 OMA.S_oeis_a250405.T
  refine ⟨by norm_num, ?_⟩
  rw [a250405_divisors, Finset.image_val_of_injOn a250405_injOn, Multiset.map_map,
    show (4294967295 + 1 : ℕ) = 2 ^ 32 by norm_num,
    Nat.properDivisors_prime_pow Nat.prime_two, Finset.map_val]
  apply Multiset.map_congr rfl
  intro x hx
  exact a250405_tot_g x (Finset.mem_range.mp hx)

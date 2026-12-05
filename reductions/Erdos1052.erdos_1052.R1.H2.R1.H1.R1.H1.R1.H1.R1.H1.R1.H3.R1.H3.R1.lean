import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-!
# Further Fermat-level exclusions when 3 is the only repeated odd prime

For a unitary perfect number with the 3-part equal to 3^5, write its two-adic
valuation as 2^t times an odd number. The published prime divisors of the
Fermat numbers at the listed levels supply mandatory primes in the balance.
Squared successors, repeated suppliers, or the total exponent of 3 contradict
that balance. The primality and divisibility certificates are checked in Lean.

For levels 33–35, a prime Fermat factor would give an additional collision,
so the remaining low-level hypothesis may assume the Fermat number is composite.

Prime factors are listed by [Fermat Search](https://www.fermatsearch.org/factors/faclist.php).
-/

namespace OMAProof.FurtherFermatExclusions

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.UnitaryFermatLevels

private lemma prime_of_lucas_list (n g : ℕ) (f : List (ℕ × ℕ))
    (hf : n-1 = (f.map fun x => x.1 ^ x.2).prod)
    (hunit : (g : ZMod n)^(n-1) = 1)
    (hcert : ∀ x ∈ f, x.1.Prime ∧ (g : ZMod n)^((n-1)/x.1) ≠ 1) :
    n.Prime := by
  refine lucas_primality n (g : ZMod n) hunit ?_
  intro q hq hd
  rw [hf] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hxprime, hxpow⟩ := hcert x hx
  have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqr)
  rwa [he]

private lemma iter_sq_mod (p k : ℕ) :
    (fun r => r ^ 2 % p)^[k] (2 % p) = 2 ^ (2 ^ k) % p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

private lemma dvd_fermat_of_iter (p t : ℕ)
    (h : (fun r => r ^ 2 % p)^[t] (2 % p) + 1 = p) : p ∣ Nat.fermatNumber t := by
  unfold Nat.fermatNumber
  rw [iter_sq_mod] at h
  have split := Nat.div_add_mod (2 ^ (2 ^ t)) p
  refine ⟨2 ^ (2 ^ t) / p + 1, ?_⟩
  rw [mul_add, mul_one]
  omega

private theorem prime_219055085875300925441 : Nat.Prime 219055085875300925441 := by
  refine prime_of_lucas_list 219055085875300925441 3 [(2, 61), (5, 1), (19, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 19 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_11689 : Nat.Prime 11689 := by
  refine prime_of_lucas_list 11689 7 [(2, 3), (3, 1), (487, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 487 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_7855009 : Nat.Prime 7855009 := by
  refine prime_of_lucas_list 7855009 11 [(2, 5), (3, 1), (7, 1), (11689, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 7 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_11689, by reduce_mod_char; decide +kernel⟩

private theorem prime_4057181540151185357230047233 : Nat.Prime 4057181540151185357230047233 := by
  refine prime_of_lucas_list 4057181540151185357230047233 3 [(2, 66), (7, 1), (7855009, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 7 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_7855009, by reduce_mod_char; decide +kernel⟩

private theorem prime_12857380619375557476353 : Nat.Prime 12857380619375557476353 := by
  refine prime_of_lucas_list 12857380619375557476353 3 [(2, 64), (17, 1), (41, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 17 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 41 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_1168093 : Nat.Prime 1168093 := by
  refine prime_of_lucas_list 1168093 2 [(2, 2), (3, 2), (71, 1), (457, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 71 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 457 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_1044275143 : Nat.Prime 1044275143 := by
  refine prime_of_lucas_list 1044275143 13 [(2, 1), (3, 1), (149, 1), (1168093, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 149 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_1168093, by reduce_mod_char; decide +kernel⟩

private theorem prime_148287070307 : Nat.Prime 148287070307 := by
  refine prime_of_lucas_list 148287070307 2 [(2, 1), (71, 1), (1044275143, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 71 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_1044275143, by reduce_mod_char; decide +kernel⟩

private theorem prime_92737 : Nat.Prime 92737 := by
  refine prime_of_lucas_list 92737 5 [(2, 6), (3, 2), (7, 1), (23, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 7 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 23 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_649657 : Nat.Prime 649657 := by
  refine prime_of_lucas_list 649657 5 [(2, 3), (3, 2), (7, 1), (1289, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 7 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 1289 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_9097024474706080249 : Nat.Prime 9097024474706080249 := by
  refine prime_of_lucas_list 9097024474706080249 22 [(2, 3), (3, 2), (7, 2), (127, 1), (337, 1), (92737, 1), (649657, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 7 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 127 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 337 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_92737, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_649657, by reduce_mod_char; decide +kernel⟩

private theorem prime_1328165573307087716353 : Nat.Prime 1328165573307087716353 := by
  refine prime_of_lucas_list 1328165573307087716353 7 [(2, 67), (3, 2)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_79333 : Nat.Prime 79333 := by
  refine prime_of_lucas_list 79333 5 [(2, 2), (3, 1), (11, 1), (601, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 11 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 601 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_8627 : Nat.Prime 8627 := by
  refine prime_of_lucas_list 8627 2 [(2, 1), (19, 1), (227, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 19 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 227 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_172541 : Nat.Prime 172541 := by
  refine prime_of_lucas_list 172541 7 [(2, 2), (5, 1), (8627, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_8627, by reduce_mod_char; decide +kernel⟩

private theorem prime_1380329 : Nat.Prime 1380329 := by
  refine prime_of_lucas_list 1380329 3 [(2, 3), (172541, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_172541, by reduce_mod_char; decide +kernel⟩

private theorem prime_3023 : Nat.Prime 3023 := by
  refine prime_of_lucas_list 3023 5 [(2, 1), (1511, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 1511 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_6047 : Nat.Prime 6047 := by
  refine prime_of_lucas_list 6047 5 [(2, 1), (3023, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_3023, by reduce_mod_char; decide +kernel⟩

private theorem prime_411197 : Nat.Prime 411197 := by
  refine prime_of_lucas_list 411197 2 [(2, 2), (17, 1), (6047, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 17 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_6047, by reduce_mod_char; decide +kernel⟩

private theorem prime_60034763 : Nat.Prime 60034763 := by
  refine prime_of_lucas_list 60034763 2 [(2, 1), (73, 1), (411197, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 73 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_411197, by reduce_mod_char; decide +kernel⟩

private theorem prime_39444871068016097947 : Nat.Prime 39444871068016097947 := by
  refine prime_of_lucas_list 39444871068016097947 3 [(2, 1), (3, 1), (79333, 1), (1380329, 1), (60034763, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_79333, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_1380329, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_60034763, by reduce_mod_char; decide +kernel⟩

private theorem prime_33247 : Nat.Prime 33247 := by
  refine prime_of_lucas_list 33247 5 [(2, 1), (3, 2), (1847, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 1847 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_2634732075339197803231444993 : Nat.Prime 2634732075339197803231444993 := by
  refine prime_of_lucas_list 2634732075339197803231444993 11 [(2, 67), (3, 1), (179, 1), (33247, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 179 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_33247, by reduce_mod_char; decide +kernel⟩

private theorem prime_40433 : Nat.Prime 40433 := by
  refine prime_of_lucas_list 40433 5 [(2, 4), (7, 1), (19, 2)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 7 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 19 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_397591 : Nat.Prime 397591 := by
  refine prime_of_lucas_list 397591 6 [(2, 1), (3, 1), (5, 1), (29, 1), (457, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 29 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 457 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_4771093 : Nat.Prime 4771093 := by
  refine prime_of_lucas_list 4771093 5 [(2, 2), (3, 1), (397591, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_397591, by reduce_mod_char; decide +kernel⟩

private theorem prime_4231 : Nat.Prime 4231 := by
  refine prime_of_lucas_list 4231 3 [(2, 1), (3, 2), (5, 1), (47, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 47 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_4027913 : Nat.Prime 4027913 := by
  refine prime_of_lucas_list 4027913 3 [(2, 3), (7, 1), (17, 1), (4231, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 7 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 17 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_4231, by reduce_mod_char; decide +kernel⟩

private theorem prime_5687413157 : Nat.Prime 5687413157 := by
  refine prime_of_lucas_list 5687413157 2 [(2, 2), (353, 1), (4027913, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 353 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_4027913, by reduce_mod_char; decide +kernel⟩

private theorem prime_2297714915429 : Nat.Prime 2297714915429 := by
  refine prime_of_lucas_list 2297714915429 2 [(2, 2), (101, 1), (5687413157, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 101 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_5687413157, by reduce_mod_char; decide +kernel⟩

private theorem prime_357393347081793620781479724788482049 : Nat.Prime 357393347081793620781479724788482049 := by
  refine prime_of_lucas_list 357393347081793620781479724788482049 3 [(2, 68), (17, 1), (31, 1), (2297714915429, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 17 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 31 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_2297714915429, by reduce_mod_char; decide +kernel⟩

private theorem prime_4457323664018586376077313 : Nat.Prime 4457323664018586376077313 := by
  refine prime_of_lucas_list 4457323664018586376077313 5 [(2, 69), (3, 2), (839, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 839 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_39679 : Nat.Prime 39679 := by
  refine prime_of_lucas_list 39679 6 [(2, 1), (3, 1), (17, 1), (389, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 17 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 389 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_148079 : Nat.Prime 148079 := by
  refine prime_of_lucas_list 148079 7 [(2, 1), (7, 2), (1511, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 7 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 1511 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_19614248183 : Nat.Prime 19614248183 := by
  refine prime_of_lucas_list 19614248183 5 [(2, 1), (103, 1), (643, 1), (148079, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 103 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 643 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_148079, by reduce_mod_char; decide +kernel⟩

private theorem prime_597714242805701377 : Nat.Prime 597714242805701377 := by
  refine prime_of_lucas_list 597714242805701377 5 [(2, 8), (3, 1), (39679, 1), (19614248183, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_39679, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_19614248183, by reduce_mod_char; decide +kernel⟩

private theorem prime_6450752615599935361908737 : Nat.Prime 6450752615599935361908737 := by
  refine prime_of_lucas_list 6450752615599935361908737 3 [(2, 73), (683, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 683 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_6863 : Nat.Prime 6863 := by
  refine prime_of_lucas_list 6863 5 [(2, 1), (47, 1), (73, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 47 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 73 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_247069 : Nat.Prime 247069 := by
  refine prime_of_lucas_list 247069 2 [(2, 2), (3, 2), (6863, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_6863, by reduce_mod_char; decide +kernel⟩

private theorem prime_5435519 : Nat.Prime 5435519 := by
  refine prime_of_lucas_list 5435519 11 [(2, 1), (11, 1), (247069, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 11 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_247069, by reduce_mod_char; decide +kernel⟩

private theorem prime_64901 : Nat.Prime 64901 := by
  refine prime_of_lucas_list 64901 2 [(2, 2), (5, 2), (11, 1), (59, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 11 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 59 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_129803 : Nat.Prime 129803 := by
  refine prime_of_lucas_list 129803 2 [(2, 1), (64901, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_64901, by reduce_mod_char; decide +kernel⟩

private theorem prime_1443765874709062348345951911937 : Nat.Prime 1443765874709062348345951911937 := by
  refine prime_of_lucas_list 1443765874709062348345951911937 15 [(2, 74), (3, 4), (31, 1), (61, 1), (499, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 31 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 61 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 499 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_188894659314785808547841 : Nat.Prime 188894659314785808547841 := by
  refine prime_of_lucas_list 188894659314785808547841 3 [(2, 75), (5, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_20399 : Nat.Prime 20399 := by
  refine prime_of_lucas_list 20399 7 [(2, 1), (7, 1), (31, 1), (47, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 7 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 31 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 47 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_520961043404985083798310879233 : Nat.Prime 520961043404985083798310879233 := by
  refine prime_of_lucas_list 520961043404985083798310879233 3 [(2, 77), (13, 2), (20399, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 13 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_20399, by reduce_mod_char; decide +kernel⟩

private theorem prime_142591 : Nat.Prime 142591 := by
  refine prime_of_lucas_list 142591 3 [(2, 1), (3, 1), (5, 1), (7, 2), (97, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 7 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 97 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_5827 : Nat.Prime 5827 := by
  refine prime_of_lucas_list 5827 2 [(2, 1), (3, 1), (971, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 971 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_64633 : Nat.Prime 64633 := by
  refine prime_of_lucas_list 64633 5 [(2, 3), (3, 1), (2693, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 2693 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_8014493 : Nat.Prime 8014493 := by
  refine prime_of_lucas_list 8014493 2 [(2, 2), (31, 1), (64633, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 31 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_64633, by reduce_mod_char; decide +kernel⟩

private theorem prime_69210067953703 : Nat.Prime 69210067953703 := by
  refine prime_of_lucas_list 69210067953703 3 [(2, 1), (3, 1), (13, 1), (19, 1), (5827, 1), (8014493, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 13 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 19 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_5827, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_8014493, by reduce_mod_char; decide +kernel⟩

private theorem prime_96807997810649793469 : Nat.Prime 96807997810649793469 := by
  refine prime_of_lucas_list 96807997810649793469 2 [(2, 2), (3, 1), (41, 1), (2843, 1), (69210067953703, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 41 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 2843 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_69210067953703, by reduce_mod_char; decide +kernel⟩

private theorem prime_138039492158183647005381791 : Nat.Prime 138039492158183647005381791 := by
  refine prime_of_lucas_list 138039492158183647005381791 13 [(2, 1), (5, 1), (142591, 1), (96807997810649793469, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_142591, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_96807997810649793469, by reduce_mod_char; decide +kernel⟩

private theorem prime_256896736668108699625062401 : Nat.Prime 256896736668108699625062401 := by
  refine prime_of_lucas_list 256896736668108699625062401 3 [(2, 79), (5, 2), (17, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 17 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_5241902353849032101525979137 : Nat.Prime 5241902353849032101525979137 := by
  refine prime_of_lucas_list 5241902353849032101525979137 3 [(2, 84), (271, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 271 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_4229 : Nat.Prime 4229 := by
  refine prime_of_lucas_list 4229 2 [(2, 2), (7, 1), (151, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 7 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 151 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_16679177 : Nat.Prime 16679177 := by
  refine prime_of_lucas_list 16679177 3 [(2, 3), (17, 1), (29, 1), (4229, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 17 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 29 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_4229, by reduce_mod_char; decide +kernel⟩

private theorem prime_333583541 : Nat.Prime 333583541 := by
  refine prime_of_lucas_list 333583541 2 [(2, 2), (5, 1), (16679177, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_16679177, by reduce_mod_char; decide +kernel⟩

private theorem prime_122758743089 : Nat.Prime 122758743089 := by
  refine prime_of_lucas_list 122758743089 3 [(2, 4), (23, 1), (333583541, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 23 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_333583541, by reduce_mod_char; decide +kernel⟩

private theorem prime_246947940268608417020015902258307792897 : Nat.Prime 246947940268608417020015902258307792897 := by
  refine prime_of_lucas_list 246947940268608417020015902258307792897 3 [(2, 87), (13, 1), (122758743089, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 13 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_122758743089, by reduce_mod_char; decide +kernel⟩

private theorem prime_7151 : Nat.Prime 7151 := by
  refine prime_of_lucas_list 7151 7 [(2, 1), (5, 2), (11, 1), (13, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 11 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 13 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_6922169 : Nat.Prime 6922169 := by
  refine prime_of_lucas_list 6922169 3 [(2, 3), (11, 2), (7151, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 11 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_7151, by reduce_mod_char; decide +kernel⟩

private theorem prime_927570647 : Nat.Prime 927570647 := by
  refine prime_of_lucas_list 927570647 5 [(2, 1), (67, 1), (6922169, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 67 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_6922169, by reduce_mod_char; decide +kernel⟩

private theorem prime_7420565177 : Nat.Prime 7420565177 := by
  refine prime_of_lucas_list 7420565177 3 [(2, 3), (927570647, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_927570647, by reduce_mod_char; decide +kernel⟩

private theorem prime_549121823099 : Nat.Prime 549121823099 := by
  refine prime_of_lucas_list 549121823099 2 [(2, 1), (37, 1), (7420565177, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 37 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_7420565177, by reduce_mod_char; decide +kernel⟩

private theorem prime_4133 : Nat.Prime 4133 := by
  refine prime_of_lucas_list 4133 2 [(2, 2), (1033, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 1033 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_24799 : Nat.Prime 24799 := by
  refine prime_of_lucas_list 24799 6 [(2, 1), (3, 1), (4133, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_4133, by reduce_mod_char; decide +kernel⟩

private theorem prime_35809 : Nat.Prime 35809 := by
  refine prime_of_lucas_list 35809 13 [(2, 5), (3, 1), (373, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 373 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_470881 : Nat.Prime 470881 := by
  refine prime_of_lucas_list 470881 7 [(2, 5), (3, 3), (5, 1), (109, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 109 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_31078147 : Nat.Prime 31078147 := by
  refine prime_of_lucas_list 31078147 2 [(2, 1), (3, 1), (11, 1), (470881, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 11 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_470881, by reduce_mod_char; decide +kernel⟩

private theorem prime_2925414054537594563 : Nat.Prime 2925414054537594563 := by
  refine prime_of_lucas_list 2925414054537594563 2 [(2, 1), (53, 1), (24799, 1), (35809, 1), (31078147, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 53 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_24799, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_35809, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_31078147, by reduce_mod_char; decide +kernel⟩

private theorem prime_957162559180652779147348458365534081 : Nat.Prime 957162559180652779147348458365534081 := by
  refine prime_of_lucas_list 957162559180652779147348458365534081 6 [(2, 7), (5, 1), (7, 2), (19, 1), (549121823099, 1), (2925414054537594563, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 7 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 19 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_549121823099, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_2925414054537594563, by reduce_mod_char; decide +kernel⟩

private theorem prime_276593 : Nat.Prime 276593 := by
  refine prime_of_lucas_list 276593 3 [(2, 4), (59, 1), (293, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 59 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 293 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_6195449970597928748332522715641578258433 : Nat.Prime 6195449970597928748332522715641578258433 := by
  refine prime_of_lucas_list 6195449970597928748332522715641578258433 5 [(2, 88), (3, 3), (17, 1), (19, 1), (43, 1), (193, 1), (276593, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 17 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 19 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 43 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 193 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_276593, by reduce_mod_char; decide +kernel⟩

private theorem prime_181456507 : Nat.Prime 181456507 := by
  refine prime_of_lucas_list 181456507 3 [(2, 1), (3, 2), (7, 2), (11, 1), (59, 1), (317, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 7 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 11 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 59 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 317 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_148481934042154969241780501829489000449 : Nat.Prime 148481934042154969241780501829489000449 := by
  refine prime_of_lucas_list 148481934042154969241780501829489000449 3 [(2, 90), (661, 1), (181456507, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 661 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_181456507, by reduce_mod_char; decide +kernel⟩

private theorem prime_59467 : Nat.Prime 59467 := by
  refine prime_of_lucas_list 59467 2 [(2, 1), (3, 1), (11, 1), (17, 1), (53, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 11 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 17 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 53 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_557205791 : Nat.Prime 557205791 := by
  refine prime_of_lucas_list 557205791 7 [(2, 1), (5, 1), (937, 1), (59467, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 937 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_59467, by reduce_mod_char; decide +kernel⟩

private theorem prime_985016348367230226078056532654006730753 : Nat.Prime 985016348367230226078056532654006730753 := by
  refine prime_of_lucas_list 985016348367230226078056532654006730753 5 [(2, 92), (3, 1), (7, 1), (17, 1), (557205791, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 7 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 17 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_557205791, by reduce_mod_char; decide +kernel⟩

private lemma level_58_219055085875300925441 : 219055085875300925441 ∣ Nat.fermatNumber 58 :=
  dvd_fermat_of_iter 219055085875300925441 58 (by decide +kernel)

private lemma level_61_4057181540151185357230047233 : 4057181540151185357230047233 ∣ Nat.fermatNumber 61 :=
  dvd_fermat_of_iter 4057181540151185357230047233 61 (by decide +kernel)

private lemma level_62_12857380619375557476353 : 12857380619375557476353 ∣ Nat.fermatNumber 62 :=
  dvd_fermat_of_iter 12857380619375557476353 62 (by decide +kernel)

private lemma level_63_1328165573307087716353 : 1328165573307087716353 ∣ Nat.fermatNumber 63 :=
  dvd_fermat_of_iter 1328165573307087716353 63 (by decide +kernel)

private lemma level_64_2634732075339197803231444993 : 2634732075339197803231444993 ∣ Nat.fermatNumber 64 :=
  dvd_fermat_of_iter 2634732075339197803231444993 64 (by decide +kernel)

private lemma level_65_357393347081793620781479724788482049 : 357393347081793620781479724788482049 ∣ Nat.fermatNumber 65 :=
  dvd_fermat_of_iter 357393347081793620781479724788482049 65 (by decide +kernel)

private lemma level_66_4457323664018586376077313 : 4457323664018586376077313 ∣ Nat.fermatNumber 66 :=
  dvd_fermat_of_iter 4457323664018586376077313 66 (by decide +kernel)

private lemma level_71_6450752615599935361908737 : 6450752615599935361908737 ∣ Nat.fermatNumber 71 :=
  dvd_fermat_of_iter 6450752615599935361908737 71 (by decide +kernel)

private lemma level_72_1443765874709062348345951911937 : 1443765874709062348345951911937 ∣ Nat.fermatNumber 72 :=
  dvd_fermat_of_iter 1443765874709062348345951911937 72 (by decide +kernel)

private lemma level_73_188894659314785808547841 : 188894659314785808547841 ∣ Nat.fermatNumber 73 :=
  dvd_fermat_of_iter 188894659314785808547841 73 (by decide +kernel)

private lemma level_75_520961043404985083798310879233 : 520961043404985083798310879233 ∣ Nat.fermatNumber 75 :=
  dvd_fermat_of_iter 520961043404985083798310879233 75 (by decide +kernel)

private lemma level_77_256896736668108699625062401 : 256896736668108699625062401 ∣ Nat.fermatNumber 77 :=
  dvd_fermat_of_iter 256896736668108699625062401 77 (by decide +kernel)

private lemma level_81_5241902353849032101525979137 : 5241902353849032101525979137 ∣ Nat.fermatNumber 81 :=
  dvd_fermat_of_iter 5241902353849032101525979137 81 (by decide +kernel)

private lemma level_83_246947940268608417020015902258307792897 : 246947940268608417020015902258307792897 ∣ Nat.fermatNumber 83 :=
  dvd_fermat_of_iter 246947940268608417020015902258307792897 83 (by decide +kernel)

private lemma level_86_6195449970597928748332522715641578258433 : 6195449970597928748332522715641578258433 ∣ Nat.fermatNumber 86 :=
  dvd_fermat_of_iter 6195449970597928748332522715641578258433 86 (by decide +kernel)

private lemma level_88_148481934042154969241780501829489000449 : 148481934042154969241780501829489000449 ∣ Nat.fermatNumber 88 :=
  dvd_fermat_of_iter 148481934042154969241780501829489000449 88 (by decide +kernel)

private lemma level_90_985016348367230226078056532654006730753 : 985016348367230226078056532654006730753 ∣ Nat.fermatNumber 90 :=
  dvd_fermat_of_iter 985016348367230226078056532654006730753 90 (by decide +kernel)


private lemma three_kernel (q : ℕ) (hq : q.Prime) (hd : q ∣ 3^5) :
    q ∈ ({3} : Finset ℕ) :=
  Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hd))

private lemma fermat_dvd_seed (t u : ℕ) (hu : Odd u) :
    Nat.fermatNumber t ∣ 2 ^ (2 ^ t * u) + 1 := by
  rw [Nat.fermatNumber, pow_mul]
  simpa using hu.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ (2 ^ t)) 1

private lemma no_three_pow_six {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (bal : (2^a+1)*(1+3^5)*∏ p ∈ P, (p+1) =
      2^(a+1)*3^5*∏ p ∈ P, p) :
    ¬ 3^6 ∣ ∏ p ∈ P, (p+1) := by
  intro hd
  have h := hd.mul_left ((2^a+1)*(1+3^5))
  rw [bal, mul_comm (2^(a+1)) (3^5 : ℕ), mul_assoc, show (3 : ℕ)^6 = 3^5 * 3 by rfl] at h
  have hdiv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3^5) h
  rcases Nat.prime_three.dvd_mul.mp hdiv with htwo | hprod
  · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow htwo)
  · obtain ⟨p, hp, he⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hprod
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp he
    exact h3P (heq ▸ hp)

/-- The displayed Fermat levels are incompatible with the balance. -/
theorem exclude_levels {t u : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P) (hu : Odd u)
    (bal : (2^(2^t*u)+1)*(1+3^5)*∏ p ∈ P, (p+1) =
      2^(2^t*u+1)*3^5*∏ p ∈ P, p) (ht : t ∈ ({58, 61, 62, 63, 64, 65, 66, 71, 72, 73, 75, 77, 81, 83, 86, 88, 90} : Finset ℕ)) : False := by
  obtain ⟨next, root, dup, _, _, square, _, fixed⟩ := facts hP three_kernel bal
  have seed {r : ℕ} (hp : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3)
      (hd : r ∣ Nat.fermatNumber t) : r ∈ P :=
    root r hp h2 (Finset.notMem_singleton.mpr h3) (hd.trans (fermat_dvd_seed t u hu))
  have carry {r s : ℕ} (hp : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3)
      (hs : s ∈ P) (hd : r ∣ s+1) : r ∈ P :=
    next r hp h2 (Finset.notMem_singleton.mpr h3) s hs hd
  have collide {r s s' : ℕ} (hp : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3)
      (hs : s ∈ P) (hs' : s' ∈ P) (hne : s ≠ s')
      (hd : r ∣ s+1) (hd' : r ∣ s'+1) : False :=
    hne (dup r hp h2 (Finset.notMem_singleton.mpr h3) s hs s' hs' hd hd')
  have squared {r s : ℕ} (hp : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3)
      (hs : s ∈ P) (hd : r*r ∣ s+1) : False :=
    square r hp h2 (Finset.notMem_singleton.mpr h3) s hs hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have mem_219055085875300925441 := seed prime_219055085875300925441 (by decide) (by decide)
      level_58_219055085875300925441
    have mem_1667 := carry (show Nat.Prime 1667 by norm_num) (by decide) (by decide) mem_219055085875300925441 (by decide)
    exact collide (show Nat.Prime 139 by norm_num) (by decide) (by decide)
      mem_219055085875300925441 mem_1667 (by decide) (by decide) (by decide)
  · have mem_4057181540151185357230047233 := seed prime_4057181540151185357230047233 (by decide) (by decide)
      level_61_4057181540151185357230047233
    have mem_97 := carry (show Nat.Prime 97 by norm_num) (by decide) (by decide) mem_4057181540151185357230047233 (by decide)
    exact squared (show Nat.Prime 7 by norm_num) (by decide) (by decide) mem_97 (by decide)
  · have mem_12857380619375557476353 := seed prime_12857380619375557476353 (by decide) (by decide)
      level_62_12857380619375557476353
    have mem_148287070307 := carry prime_148287070307 (by decide) (by decide) mem_12857380619375557476353 (by decide)
    exact collide (show Nat.Prime 13 by norm_num) (by decide) (by decide)
      mem_12857380619375557476353 mem_148287070307 (by decide) (by decide) (by decide)
  · have mem_1328165573307087716353 := seed prime_1328165573307087716353 (by decide) (by decide)
      level_63_1328165573307087716353
    have mem_9097024474706080249 := carry prime_9097024474706080249 (by decide) (by decide) mem_1328165573307087716353 (by decide)
    exact squared (show Nat.Prime 5 by norm_num) (by decide) (by decide) mem_9097024474706080249 (by decide)
  · have mem_2634732075339197803231444993 := seed prime_2634732075339197803231444993 (by decide) (by decide)
      level_64_2634732075339197803231444993
    have mem_39444871068016097947 := carry prime_39444871068016097947 (by decide) (by decide) mem_2634732075339197803231444993 (by decide)
    have mem_4771093 := carry prime_4771093 (by decide) (by decide) mem_2634732075339197803231444993 (by decide)
    have mem_40433 := carry prime_40433 (by decide) (by decide) mem_4771093 (by decide)
    exact collide (show Nat.Prime 23 by norm_num) (by decide) (by decide)
      mem_39444871068016097947 mem_40433 (by decide) (by decide) (by decide)
  · have mem_357393347081793620781479724788482049 := seed prime_357393347081793620781479724788482049 (by decide) (by decide)
      level_65_357393347081793620781479724788482049
    exact squared (show Nat.Prime 5 by norm_num) (by decide) (by decide) mem_357393347081793620781479724788482049 (by decide)
  · have mem_4457323664018586376077313 := seed prime_4457323664018586376077313 (by decide) (by decide)
      level_66_4457323664018586376077313
    have mem_597714242805701377 := carry prime_597714242805701377 (by decide) (by decide) mem_4457323664018586376077313 (by decide)
    exact collide (show Nat.Prime 7 by norm_num) (by decide) (by decide)
      mem_4457323664018586376077313 mem_597714242805701377 (by decide) (by decide) (by decide)
  · have mem_6450752615599935361908737 := seed prime_6450752615599935361908737 (by decide) (by decide)
      level_71_6450752615599935361908737
    have mem_19 := carry (show Nat.Prime 19 by norm_num) (by decide) (by decide) mem_6450752615599935361908737 (by decide)
    have mem_5435519 := carry prime_5435519 (by decide) (by decide) mem_6450752615599935361908737 (by decide)
    exact collide (show Nat.Prime 5 by norm_num) (by decide) (by decide)
      mem_19 mem_5435519 (by decide) (by decide) (by decide)
  · have mem_1443765874709062348345951911937 := seed prime_1443765874709062348345951911937 (by decide) (by decide)
      level_72_1443765874709062348345951911937
    have mem_129803 := carry prime_129803 (by decide) (by decide) mem_1443765874709062348345951911937 (by decide)
    have mem_29 := carry (show Nat.Prime 29 by norm_num) (by decide) (by decide) mem_129803 (by decide)
    have mem_5 := carry (show Nat.Prime 5 by norm_num) (by decide) (by decide) mem_29 (by decide)
    have mem_373 := carry (show Nat.Prime 373 by norm_num) (by decide) (by decide) mem_129803 (by decide)
    have mem_11 := carry (show Nat.Prime 11 by norm_num) (by decide) (by decide) mem_373 (by decide)
    have mem_17 := carry (show Nat.Prime 17 by norm_num) (by decide) (by decide) mem_373 (by decide)
    have hsub : ({129803, 29, 5, 11, 17} : Finset ℕ) ⊆ P := by
      simp [Finset.insert_subset_iff, mem_129803, mem_29, mem_5, mem_11, mem_17]
    have hsmall : 3^6 ∣ ∏ z ∈ ({129803, 29, 5, 11, 17} : Finset ℕ), (z+1) := by
      norm_num [Finset.prod_insert]
    exact no_three_pow_six hP h3P bal
      (hsmall.trans (Finset.prod_dvd_prod_of_subset _ _ (fun z => z+1) hsub))
  · have mem_188894659314785808547841 := seed prime_188894659314785808547841 (by decide) (by decide)
      level_73_188894659314785808547841
    exact squared (show Nat.Prime 7 by norm_num) (by decide) (by decide) mem_188894659314785808547841 (by decide)
  · have mem_520961043404985083798310879233 := seed prime_520961043404985083798310879233 (by decide) (by decide)
      level_75_520961043404985083798310879233
    have mem_17 := carry (show Nat.Prime 17 by norm_num) (by decide) (by decide) mem_520961043404985083798310879233 (by decide)
    have mem_138039492158183647005381791 := carry prime_138039492158183647005381791 (by decide) (by decide) mem_520961043404985083798310879233 (by decide)
    have hsub : ({520961043404985083798310879233, 17, 138039492158183647005381791} : Finset ℕ) ⊆ P := by
      simp [Finset.insert_subset_iff, mem_520961043404985083798310879233, mem_17, mem_138039492158183647005381791]
    have hsmall : 3^6 ∣ ∏ z ∈ ({520961043404985083798310879233, 17, 138039492158183647005381791} : Finset ℕ), (z+1) := by
      norm_num [Finset.prod_insert]
    exact no_three_pow_six hP h3P bal
      (hsmall.trans (Finset.prod_dvd_prod_of_subset _ _ (fun z => z+1) hsub))
  · have mem_256896736668108699625062401 := seed prime_256896736668108699625062401 (by decide) (by decide)
      level_77_256896736668108699625062401
    exact squared (show Nat.Prime 11 by norm_num) (by decide) (by decide) mem_256896736668108699625062401 (by decide)
  · have mem_5241902353849032101525979137 := seed prime_5241902353849032101525979137 (by decide) (by decide)
      level_81_5241902353849032101525979137
    have mem_13 := carry (show Nat.Prime 13 by norm_num) (by decide) (by decide) mem_5241902353849032101525979137 (by decide)
    exact collide (show Nat.Prime 7 by norm_num) (by decide) (by decide)
      mem_5241902353849032101525979137 mem_13 (by decide) (by decide) (by decide)
  · have mem_246947940268608417020015902258307792897 := seed prime_246947940268608417020015902258307792897 (by decide) (by decide)
      level_83_246947940268608417020015902258307792897
    have mem_957162559180652779147348458365534081 := carry prime_957162559180652779147348458365534081 (by decide) (by decide) mem_246947940268608417020015902258307792897 (by decide)
    have mem_43 := carry (show Nat.Prime 43 by norm_num) (by decide) (by decide) mem_246947940268608417020015902258307792897 (by decide)
    have mem_11 := carry (show Nat.Prime 11 by norm_num) (by decide) (by decide) mem_43 (by decide)
    have mem_17 := carry (show Nat.Prime 17 by norm_num) (by decide) (by decide) mem_957162559180652779147348458365534081 (by decide)
    have mem_347 := carry (show Nat.Prime 347 by norm_num) (by decide) (by decide) mem_957162559180652779147348458365534081 (by decide)
    have hsub : ({246947940268608417020015902258307792897, 957162559180652779147348458365534081, 11, 17, 347} : Finset ℕ) ⊆ P := by
      simp [Finset.insert_subset_iff, mem_246947940268608417020015902258307792897, mem_957162559180652779147348458365534081, mem_11, mem_17, mem_347]
    have hsmall : 3^6 ∣ ∏ z ∈ ({246947940268608417020015902258307792897, 957162559180652779147348458365534081, 11, 17, 347} : Finset ℕ), (z+1) := by
      norm_num [Finset.prod_insert]
    exact no_three_pow_six hP h3P bal
      (hsmall.trans (Finset.prod_dvd_prod_of_subset _ _ (fun z => z+1) hsub))
  · have mem_6195449970597928748332522715641578258433 := seed prime_6195449970597928748332522715641578258433 (by decide) (by decide)
      level_86_6195449970597928748332522715641578258433
    exact fixed 61 (by decide) (by decide) (by decide) (by decide) _ mem_6195449970597928748332522715641578258433 (by decide)
  · have mem_148481934042154969241780501829489000449 := seed prime_148481934042154969241780501829489000449 (by decide) (by decide)
      level_88_148481934042154969241780501829489000449
    exact squared (show Nat.Prime 5 by norm_num) (by decide) (by decide) mem_148481934042154969241780501829489000449 (by decide)
  · have mem_985016348367230226078056532654006730753 := seed prime_985016348367230226078056532654006730753 (by decide) (by decide)
      level_90_985016348367230226078056532654006730753
    exact squared (show Nat.Prime 23 by norm_num) (by decide) (by decide) mem_985016348367230226078056532654006730753 (by decide)

end OMAProof.FurtherFermatExclusions

namespace OMAProof.LowFermatPrimeTail

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.UnitaryFermatLevels

private lemma dvd_fermat_succ (p t : ℕ)
    (h : (2 : ZMod p) ^ ((2 : ℕ)^t-1) + 1 = 0) :
    p ∣ Nat.fermatNumber t + 1 := by
  have hd : p ∣ (2 : ℕ) ^ ((2 : ℕ)^t-1) + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    exact_mod_cast h
  have hs : (2 : ℕ) ^ t - 1 + 1 = 2^t := by
    exact Nat.sub_add_cancel (Nat.one_le_two_pow)
  unfold Nat.fermatNumber
  rw [← hs, pow_succ]
  have he : (2 : ℕ)^((2 : ℕ)^t-1)*2+1+1 = ((2 : ℕ)^((2 : ℕ)^t-1)+1)*2 := by
    ring
  rw [he]
  exact hd.mul_right 2

private lemma three_kernel (q : ℕ) (hq : q.Prime) (hd : q ∣ 3^5) :
    q ∈ ({3} : Finset ℕ) :=
  Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hd))

/-- At the three lowest unsettled levels a Fermat seed is composite in this balance. -/
theorem composite_at_first_three {t u : ℕ} {P : Finset ℕ}
    (ht : t ∈ ({33, 34, 35} : Finset ℕ)) (hu : Odd u)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2^(2^t*u)+1)*(1+3^5)*∏ p ∈ P, (p+1) =
      2^(2^t*u+1)*3^5*∏ p ∈ P, p) :
    ¬ (Nat.fermatNumber t).Prime := by
  intro hp
  have ht1 : 1 ≤ t := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    omega
  have h5 : 5 ≤ Nat.fermatNumber t := by
    simpa only [Nat.fermatNumber_one] using Nat.fermatNumber_mono ht1
  have hseed : Nat.fermatNumber t ∣ 2^(2^t*u)+1 := by
    rw [Nat.fermatNumber, pow_mul]
    simpa using hu.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ (2 ^ t)) 1
  obtain ⟨next, root, dup, _, _, _, _, fixed⟩ := facts hP three_kernel bal
  have hmem := root (Nat.fermatNumber t) hp (by omega)
    (Finset.notMem_singleton.mpr (by omega)) hseed
  have transfer {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3)
      (hd : q ∣ Nat.fermatNumber t+1) : q ∈ P :=
    next q hq h2 (Finset.notMem_singleton.mpr h3) _ hmem hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · have h1 := transfer (show Nat.Prime 179 by norm_num) (by decide) (by decide)
      (dvd_fermat_succ 179 33 (by reduce_mod_char))
    have h2 := transfer (show Nat.Prime 59809 by norm_num) (by decide) (by decide)
      (dvd_fermat_succ 59809 33 (by reduce_mod_char))
    exact (by decide : 179 ≠ 59809) (dup 5 (by decide) (by decide) (by decide)
      _ h1 _ h2 (by decide) (by decide))
  · have h := transfer (show Nat.Prime 349529 by norm_num) (by decide) (by decide)
      (dvd_fermat_succ 349529 34 (by reduce_mod_char))
    exact fixed 61 (by decide) (by decide) (by decide) (by decide) _ h (by decide)
  · have h1 := transfer (show Nat.Prime 17609 by norm_num) (by decide) (by decide)
      (dvd_fermat_succ 17609 35 (by reduce_mod_char))
    have h2 := transfer (show Nat.Prime 105649 by norm_num) (by decide) (by decide)
      (dvd_fermat_succ 105649 35 (by reduce_mod_char))
    exact (by decide : 17609 ≠ 105649) (dup 5 (by decide) (by decide) (by decide)
      _ h1 _ h2 (by decide) (by decide))

end OMAProof.LowFermatPrimeTail

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.UnitaryFermatLevels

private lemma prime_of_lucas_list (n g : ℕ) (f : List (ℕ × ℕ))
    (hf : n-1 = (f.map fun x => x.1 ^ x.2).prod)
    (hunit : (g : ZMod n)^(n-1) = 1)
    (hcert : ∀ x ∈ f, x.1.Prime ∧ (g : ZMod n)^((n-1)/x.1) ≠ 1) :
    n.Prime := by
  refine lucas_primality n (g : ZMod n) hunit ?_
  intro q hq hd
  rw [hf] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hxprime, hxpow⟩ := hcert x hx
  have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqr)
  rwa [he]

private lemma iter_sq_mod (p k : ℕ) :
    (fun r => r ^ 2 % p)^[k] (2 % p) = 2 ^ (2 ^ k) % p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

private lemma dvd_fermat_of_iter (p t : ℕ)
    (h : (fun r => r ^ 2 % p)^[t] (2 % p) + 1 = p) : p ∣ Nat.fermatNumber t := by
  unfold Nat.fermatNumber
  rw [iter_sq_mod] at h
  have split := Nat.div_add_mod (2 ^ (2 ^ t)) p
  refine ⟨2 ^ (2 ^ t) / p + 1, ?_⟩
  rw [mul_add, mul_one]
  omega

private theorem prime_2748779069441 : Nat.Prime 2748779069441 := by
  refine prime_of_lucas_list 2748779069441 3 [(2, 39), (5, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_1033434552359452673 : Nat.Prime 1033434552359452673 := by
  refine prime_of_lucas_list 1033434552359452673 3 [(2, 38), (11, 1), (13, 1), (61, 1), (431, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_701179711390136401921 : Nat.Prime 701179711390136401921 := by
  refine prime_of_lucas_list 701179711390136401921 37 [(2, 39), (3, 2), (5, 1), (7, 1), (67, 1), (223, 1), (271, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_2917004348489729 : Nat.Prime 2917004348489729 := by
  refine prime_of_lucas_list 2917004348489729 3 [(2, 40), (7, 1), (379, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_6597069766657 : Nat.Prime 6597069766657 := by
  refine prime_of_lucas_list 6597069766657 5 [(2, 41), (3, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_46179488366593 : Nat.Prime 46179488366593 := by
  refine prime_of_lucas_list 46179488366593 11 [(2, 41), (3, 1), (7, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_216569 : Nat.Prime 216569 := by
  refine prime_of_lucas_list 216569 3 [(2, 3), (11, 1), (23, 1), (107, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_3221017 : Nat.Prime 3221017 := by
  refine prime_of_lucas_list 3221017 5 [(2, 3), (3, 1), (103, 1), (1303, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_6300047635658008393597059073 : Nat.Prime 6300047635658008393597059073 := by
  refine prime_of_lucas_list 6300047635658008393597059073 11 [(2, 41), (3, 1), (37, 2), (216569, 1), (3221017, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_216569, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_3221017, by reduce_mod_char; decide +kernel⟩

private theorem prime_3581 : Nat.Prime 3581 := by
  refine prime_of_lucas_list 3581 2 [(2, 2), (5, 1), (179, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_20756044900397 : Nat.Prime 20756044900397 := by
  refine prime_of_lucas_list 20756044900397 2 [(2, 2), (13, 1), (151, 1), (877, 1), (1487, 1), (2027, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_326895348124320718380574179329 : Nat.Prime 326895348124320718380574179329 := by
  refine prime_of_lucas_list 326895348124320718380574179329 3 [(2, 42), (3581, 1), (20756044900397, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_3581, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_20756044900397, by reduce_mod_char; decide +kernel⟩

private theorem prime_274823737 : Nat.Prime 274823737 := by
  refine prime_of_lucas_list 274823737 5 [(2, 3), (3, 1), (11, 1), (877, 1), (1187, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_3916660235220715932328394753 : Nat.Prime 3916660235220715932328394753 := by
  refine prime_of_lucas_list 3916660235220715932328394753 3 [(2, 45), (11, 1), (23, 1), (1601, 1), (274823737, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_274823737, by reduce_mod_char; decide +kernel⟩

private theorem prime_1529992420282859521 : Nat.Prime 1529992420282859521 := by
  refine prime_of_lucas_list 1529992420282859521 11 [(2, 45), (3, 1), (5, 1), (13, 1), (223, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_5034929 : Nat.Prime 5034929 := by
  refine prime_of_lucas_list 5034929 6 [(2, 4), (109, 1), (2887, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_161117729 : Nat.Prime 161117729 := by
  refine prime_of_lucas_list 161117729 3 [(2, 5), (5034929, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_5034929, by reduce_mod_char; decide +kernel⟩

private theorem prime_1288941833 : Nat.Prime 1288941833 := by
  refine prime_of_lucas_list 1288941833 3 [(2, 3), (161117729, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_161117729, by reduce_mod_char; decide +kernel⟩

private theorem prime_7482850493766970889994241 : Nat.Prime 7482850493766970889994241 := by
  refine prime_of_lucas_list 7482850493766970889994241 21 [(2, 45), (3, 1), (5, 1), (11, 1), (1288941833, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_1288941833, by reduce_mod_char; decide +kernel⟩

private theorem prime_281778433 : Nat.Prime 281778433 := by
  refine prime_of_lucas_list 281778433 5 [(2, 8), (3, 1), (13, 3), (167, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_2408911986953445595315961857 : Nat.Prime 2408911986953445595315961857 := by
  refine prime_of_lucas_list 2408911986953445595315961857 11 [(2, 50), (3, 1), (2531, 1), (281778433, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_281778433, by reduce_mod_char; decide +kernel⟩

private theorem prime_124673 : Nat.Prime 124673 := by
  refine prime_of_lucas_list 124673 3 [(2, 8), (487, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_1635211069 : Nat.Prime 1635211069 := by
  refine prime_of_lucas_list 1635211069 2 [(2, 2), (3, 1), (1093, 1), (124673, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_124673, by reduce_mod_char; decide +kernel⟩

private theorem prime_1475547810493913550438096961537 : Nat.Prime 1475547810493913550438096961537 := by
  refine prime_of_lucas_list 1475547810493913550438096961537 11 [(2, 54), (3, 1), (59, 1), (283, 1), (1635211069, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_1635211069, by reduce_mod_char; decide +kernel⟩

private theorem prime_4179340454199820289 : Nat.Prime 4179340454199820289 := by
  refine prime_of_lucas_list 4179340454199820289 3 [(2, 57), (29, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_139837 : Nat.Prime 139837 := by
  refine prime_of_lucas_list 139837 2 [(2, 2), (3, 1), (43, 1), (271, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_21534899 : Nat.Prime 21534899 := by
  refine prime_of_lucas_list 21534899 2 [(2, 1), (7, 1), (11, 1), (139837, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_139837, by reduce_mod_char; decide +kernel⟩

private theorem prime_43069799 : Nat.Prime 43069799 := by
  refine prime_of_lucas_list 43069799 11 [(2, 1), (21534899, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_21534899, by reduce_mod_char; decide +kernel⟩

private theorem prime_46004029 : Nat.Prime 46004029 := by
  refine prime_of_lucas_list 46004029 2 [(2, 2), (3, 1), (7, 1), (257, 1), (2131, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_4877 : Nat.Prime 4877 := by
  refine prime_of_lucas_list 4877 2 [(2, 2), (23, 1), (53, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_733985329951 : Nat.Prime 733985329951 := by
  refine prime_of_lucas_list 733985329951 3 [(2, 1), (3, 3), (5, 2), (23, 1), (37, 1), (131, 1), (4877, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_4877, by reduce_mod_char; decide +kernel⟩

private theorem prime_69545110012857251 : Nat.Prime 69545110012857251 := by
  refine prime_of_lucas_list 69545110012857251 2 [(2, 1), (5, 3), (379, 1), (733985329951, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_733985329951, by reduce_mod_char; decide +kernel⟩

private theorem prime_23339 : Nat.Prime 23339 := by
  refine prime_of_lucas_list 23339 2 [(2, 1), (7, 1), (1667, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_1204455993476722797657980929 : Nat.Prime 1204455993476722797657980929 := by
  refine prime_of_lucas_list 1204455993476722797657980929 7 [(2, 49), (3, 1), (2531, 1), (281778433, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_281778433, by reduce_mod_char; decide +kernel⟩

private theorem prime_4793 : Nat.Prime 4793 := by
  refine prime_of_lucas_list 4793 3 [(2, 3), (599, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_603919 : Nat.Prime 603919 := by
  refine prime_of_lucas_list 603919 3 [(2, 1), (3, 2), (7, 1), (4793, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_4793, by reduce_mod_char; decide +kernel⟩

private theorem prime_11299 : Nat.Prime 11299 := by
  refine prime_of_lucas_list 11299 3 [(2, 1), (3, 1), (7, 1), (269, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private lemma level_36_2748779069441 : 2748779069441 ∣ Nat.fermatNumber 36 :=
  dvd_fermat_of_iter 2748779069441 36 (by decide +kernel)

private lemma level_36_1033434552359452673 : 1033434552359452673 ∣ Nat.fermatNumber 36 :=
  dvd_fermat_of_iter 1033434552359452673 36 (by decide +kernel)

private lemma level_37_701179711390136401921 : 701179711390136401921 ∣ Nat.fermatNumber 37 :=
  dvd_fermat_of_iter 701179711390136401921 37 (by decide +kernel)

private lemma level_38_2917004348489729 : 2917004348489729 ∣ Nat.fermatNumber 38 :=
  dvd_fermat_of_iter 2917004348489729 38 (by decide +kernel)

private lemma level_38_6597069766657 : 6597069766657 ∣ Nat.fermatNumber 38 :=
  dvd_fermat_of_iter 6597069766657 38 (by decide +kernel)

private lemma level_39_46179488366593 : 46179488366593 ∣ Nat.fermatNumber 39 :=
  dvd_fermat_of_iter 46179488366593 39 (by decide +kernel)

private lemma level_39_6300047635658008393597059073 : 6300047635658008393597059073 ∣ Nat.fermatNumber 39 :=
  dvd_fermat_of_iter 6300047635658008393597059073 39 (by decide +kernel)

private lemma level_40_326895348124320718380574179329 : 326895348124320718380574179329 ∣ Nat.fermatNumber 40 :=
  dvd_fermat_of_iter 326895348124320718380574179329 40 (by decide +kernel)

private lemma level_42_3916660235220715932328394753 : 3916660235220715932328394753 ∣ Nat.fermatNumber 42 :=
  dvd_fermat_of_iter 3916660235220715932328394753 42 (by decide +kernel)

private lemma level_42_1529992420282859521 : 1529992420282859521 ∣ Nat.fermatNumber 42 :=
  dvd_fermat_of_iter 1529992420282859521 42 (by decide +kernel)

private lemma level_43_7482850493766970889994241 : 7482850493766970889994241 ∣ Nat.fermatNumber 43 :=
  dvd_fermat_of_iter 7482850493766970889994241 43 (by decide +kernel)

private lemma level_48_2408911986953445595315961857 : 2408911986953445595315961857 ∣ Nat.fermatNumber 48 :=
  dvd_fermat_of_iter 2408911986953445595315961857 48 (by decide +kernel)

private lemma level_52_1475547810493913550438096961537 : 1475547810493913550438096961537 ∣ Nat.fermatNumber 52 :=
  dvd_fermat_of_iter 1475547810493913550438096961537 52 (by decide +kernel)

private lemma level_55_4179340454199820289 : 4179340454199820289 ∣ Nat.fermatNumber 55 :=
  dvd_fermat_of_iter 4179340454199820289 55 (by decide +kernel)

private lemma three_kernel (q : ℕ) (hq : q.Prime) (hd : q ∣ 3^5) :
    q ∈ ({3} : Finset ℕ) :=
  Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hd))

private lemma fermat_dvd_seed (t u : ℕ) (hu : Odd u) :
    Nat.fermatNumber t ∣ 2 ^ (2 ^ t * u) + 1 := by
  rw [Nat.fermatNumber, pow_mul]
  simpa using hu.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ (2 ^ t)) 1

private lemma no_three_pow_six {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (bal : (2^a+1)*(1+3^5)*∏ p ∈ P, (p+1) =
      2^(a+1)*3^5*∏ p ∈ P, p) :
    ¬ 3^6 ∣ ∏ p ∈ P, (p+1) := by
  intro hd
  have h := hd.mul_left ((2^a+1)*(1+3^5))
  rw [bal, mul_comm (2^(a+1)) (3^5 : ℕ), mul_assoc, show (3 : ℕ)^6 = 3^5 * 3 by rfl] at h
  have hdiv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3^5) h
  rcases Nat.prime_three.dvd_mul.mp hdiv with htwo | hprod
  · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow htwo)
  · obtain ⟨p, hp, he⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hprod
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp he
    exact h3P (heq ▸ hp)

/-- The displayed Fermat levels are incompatible with the balance. -/
private theorem exclude_levels {t u : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P) (hu : Odd u)
    (bal : (2^(2^t*u)+1)*(1+3^5)*∏ p ∈ P, (p+1) =
      2^(2^t*u+1)*3^5*∏ p ∈ P, p) (ht : t ∈ ({36, 37, 38, 39, 40, 42, 43, 48, 52, 55} : Finset ℕ)) : False := by
  obtain ⟨next, root, dup, _, _, square, _, fixed⟩ := facts hP three_kernel bal
  have seed {r : ℕ} (hp : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3)
      (hd : r ∣ Nat.fermatNumber t) : r ∈ P :=
    root r hp h2 (Finset.notMem_singleton.mpr h3) (hd.trans (fermat_dvd_seed t u hu))
  have carry {r s : ℕ} (hp : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3)
      (hs : s ∈ P) (hd : r ∣ s+1) : r ∈ P :=
    next r hp h2 (Finset.notMem_singleton.mpr h3) s hs hd
  have collide {r s s' : ℕ} (hp : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3)
      (hs : s ∈ P) (hs' : s' ∈ P) (hne : s ≠ s')
      (hd : r ∣ s+1) (hd' : r ∣ s'+1) : False :=
    hne (dup r hp h2 (Finset.notMem_singleton.mpr h3) s hs s' hs' hd hd')
  have squared {r s : ℕ} (hp : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3)
      (hs : s ∈ P) (hd : r*r ∣ s+1) : False :=
    square r hp h2 (Finset.notMem_singleton.mpr h3) s hs hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have p := seed prime_2748779069441 (by decide) (by decide) level_36_2748779069441
    have q := seed prime_1033434552359452673 (by decide) (by decide) level_36_1033434552359452673
    exact collide (show Nat.Prime 23 by decide) (by decide) (by decide)
      p q (by decide) (by decide) (by decide)
  · have p := seed prime_701179711390136401921 (by decide) (by decide)
      level_37_701179711390136401921
    have q := carry prime_43069799 (by decide) (by decide) p (by decide)
    exact squared (show Nat.Prime 5 by decide) (by decide) (by decide) q (by decide)
  · have p := seed prime_2917004348489729 (by decide) (by decide) level_38_2917004348489729
    have q := seed prime_6597069766657 (by decide) (by decide) level_38_6597069766657
    have r := carry prime_46004029 (by decide) (by decide) q (by decide)
    exact collide (show Nat.Prime 5 by decide) (by decide) (by decide)
      p r (by decide) (by decide) (by decide)
  · have p := seed prime_46179488366593 (by decide) (by decide) level_39_46179488366593
    have q := seed prime_6300047635658008393597059073 (by decide) (by decide)
      level_39_6300047635658008393597059073
    exact collide (show Nat.Prime 11 by decide) (by decide) (by decide)
      p q (by decide) (by decide) (by decide)
  · have p := seed prime_326895348124320718380574179329 (by decide) (by decide)
      level_40_326895348124320718380574179329
    exact fixed 61 (by decide) (by decide) (by decide) (by decide) _ p (by decide)
  · have p := seed prime_3916660235220715932328394753 (by decide) (by decide)
      level_42_3916660235220715932328394753
    have q := seed prime_1529992420282859521 (by decide) (by decide) level_42_1529992420282859521
    have r := carry (show Nat.Prime 11 by decide) (by decide) (by decide) q (by decide)
    have s := carry prime_69545110012857251 (by decide) (by decide) q (by decide)
    have hsub : ({3916660235220715932328394753, 11, 69545110012857251} : Finset ℕ) ⊆ P := by
      simp [Finset.insert_subset_iff, p, r, s]
    have hsmall : 3^6 ∣ ∏ z ∈ ({3916660235220715932328394753, 11, 69545110012857251} : Finset ℕ),
        (z+1) := by
      norm_num [Finset.prod_insert]
    exact no_three_pow_six hP h3P bal
      (hsmall.trans (Finset.prod_dvd_prod_of_subset _ _ (fun z => z+1) hsub))
  · have p := seed prime_7482850493766970889994241 (by decide) (by decide)
      level_43_7482850493766970889994241
    have q := carry prime_23339 (by decide) (by decide) p (by decide)
    have r := carry (show Nat.Prime 389 by norm_num) (by decide) (by decide) q (by decide)
    exact collide (show Nat.Prime 5 by decide) (by decide) (by decide)
      q r (by decide) (by decide) (by decide)
  · have p := seed prime_2408911986953445595315961857 (by decide) (by decide)
      level_48_2408911986953445595315961857
    have q := carry prime_1204455993476722797657980929 (by decide) (by decide) p (by decide)
    have r := carry prime_603919 (by decide) (by decide) q (by decide)
    exact collide (show Nat.Prime 5 by decide) (by decide) (by decide)
      q r (by decide) (by decide) (by decide)
  · have p := seed prime_1475547810493913550438096961537 (by decide) (by decide)
      level_52_1475547810493913550438096961537
    exact squared (show Nat.Prime 7 by decide) (by decide) (by decide) p (by decide)
  · have p := seed prime_4179340454199820289 (by decide) (by decide) level_55_4179340454199820289
    have q := carry prime_11299 (by decide) (by decide) p (by decide)
    exact collide (show Nat.Prime 5 by decide) (by decide) (by decide)
      p q (by decide) (by decide) (by decide)

/-- Bound the two-adic exponent at level 41 and the composite cases at levels 33–35. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    let t := padicValNat 2 (padicValNat 2 n)
    (t = 41 ∨ (t ∈ ({33, 34, 35} : Finset ℕ) ∧ ¬ (Nat.fermatNumber t).Prime)) →
    padicValNat 2 n ≤ A

/-- Bound the two-adic exponent at the remaining levels at least 44. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 2^44 ∣ padicValNat 2 n →
    padicValNat 2 (padicValNat 2 n) ∉
      (({48, 52, 55} : Finset ℕ) ∪
        {58, 61, 62, 63, 64, 65, 66, 71, 72, 73, 75, 77, 81, 83, 86, 88, 90}) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  rintro ⟨A₁, low⟩ ⟨A₂, high⟩
  refine ⟨max A₁ A₂, fun n h hiff he hd => ?_⟩
  classical
  let a := padicValNat 2 n
  let t := padicValNat 2 a
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have a_pos : 0 < a := one_le_padicValNat_of_dvd hn0
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h)
  have ht33 : 33 ≤ t := (padicValNat_dvd_iff_le a_pos.ne').mp hd
  obtain ⟨u, hmul⟩ := (pow_padicValNat_dvd : 2^t ∣ a)
  have hu : Odd u := by
    obtain hEven | hOdd := Nat.even_or_odd u
    · have hd2 : 2 ∣ u := even_iff_two_dvd.mp hEven
      have hbad : 2^(t+1) ∣ a := by
        rw [pow_succ, hmul]
        exact Nat.mul_dvd_mul_left _ hd2
      exact (pow_succ_padicValNat_not_dvd a_pos.ne' hbad).elim
    · exact hOdd
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun htwo =>
      hr3 ((hiff r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    omega
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  obtain ⟨hP, balance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h three (by decide) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at balance
  change (2^a+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(a+1)*3^5*∏ p ∈ P, p at balance
  rw [hmul] at balance
  have h3P : 3 ∉ P := by simp [P]
  have blocked : t ∉ ({36, 37, 38, 39, 40, 42, 43, 48, 52, 55} : Finset ℕ) :=
    exclude_levels hP h3P hu balance
  by_cases hhigh : 44 ≤ t
  · have h44 : 2^44 ∣ a := (padicValNat_dvd_iff_le a_pos.ne').mpr hhigh
    have hlo : t ∉ ({48, 52, 55} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at blocked ⊢
      tauto
    have hextra : t ∉ ({58, 61, 62, 63, 64, 65, 66, 71, 72, 73, 75, 77, 81, 83, 86, 88, 90} : Finset ℕ) :=
      OMAProof.FurtherFermatExclusions.exclude_levels hP h3P hu balance
    have hne : t ∉ (({48, 52, 55} : Finset ℕ) ∪
        {58, 61, 62, 63, 64, 65, 66, 71, 72, 73, 75, 77, 81, 83, 86, 88, 90}) := by
      simpa only [Finset.mem_union, not_or] using And.intro hlo hextra
    exact (high n h hiff he h44 hne).trans (le_max_right _ _)
  · have hsmall : t = 41 ∨ t ∈ ({33, 34, 35} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at blocked ⊢
      omega
    refine (low n h hiff he ?_).trans (le_max_left _ _)
    rcases hsmall with ht41 | hthree
    · exact Or.inl ht41
    · exact Or.inr ⟨hthree,
        OMAProof.LowFermatPrimeTail.composite_at_first_three hthree hu hP balance⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1

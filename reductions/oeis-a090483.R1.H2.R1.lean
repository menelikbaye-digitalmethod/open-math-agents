import OMAReductions.R_oeis_a090483_R1
import Mathlib

/-!
Explicit primes and their two neighboring factorizations give every allowed
divisor-count sum through 200. For a larger odd sum, an odd divisor count must
come from a square. A prime greater than three cannot be one below a square,
so the prime must instead be one above an even square. Larger witness
primes are verified by Lucas certificates using the factorizations.
-/

namespace OMA.R_oeis_a090483_R1_H2_R1

open Finset OMA.S_oeis_a090483

private theorem zmod_pow_foldl {m b : ℕ} : ∀ (bits : List Bool) (acc e : ℕ),
    (b : ZMod m) ^ e = (acc : ZMod m) →
    (b : ZMod m) ^ (bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) e) =
      ((bits.foldl (fun x bit => if bit then (x * x % m) * (b % m) % m else x * x % m) acc : ℕ) :
        ZMod m)
  | [], _, _, h => h
  | false :: bs, acc, e, h => by
    simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    refine zmod_pow_foldl bs (acc * acc % m) (2 * e) ?_
    rw [show 2 * e = e + e by omega, pow_add, h, ZMod.natCast_mod, Nat.cast_mul]
  | true :: bs, acc, e, h => by
    simp only [List.foldl_cons, ↓reduceIte]
    refine zmod_pow_foldl bs ((acc * acc % m) * (b % m) % m) (2 * e + 1) ?_
    rw [show 2 * e + 1 = e + e + 1 by omega, pow_succ, pow_add, h]
    simp only [ZMod.natCast_mod, Nat.cast_mul]

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := fun h' =>
  h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h'))

private theorem zmod_pow_chunk {p a e1 r1 e2 r2 : ℕ} (bits : List Bool)
    (h : (a : ZMod p) ^ e1 = (r1 : ZMod p))
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) e1 = e2)
    (hr : bits.foldl (fun x bit => if bit then (x * x % p) * (a % p) % p else x * x % p) r1 = r2) :
    (a : ZMod p) ^ e2 = (r2 : ZMod p) := by
  have h' := zmod_pow_foldl (m := p) (b := a) bits r1 e1 h
  rwa [he, hr] at h'

private def bitsOf (e width : ℕ) : List Bool :=
  (List.range width).reverse.map (fun j => e.testBit j)

private def modCheck (p g e width : ℕ) : ℕ :=
  (bitsOf e width).foldl
    (fun x bit => if bit then (x * x % p) * (g % p) % p else x * x % p) 1

private theorem checked_power {p g e r : ℕ} (width : ℕ)
    (he : (bitsOf e width).foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0 = e)
    (hr : modCheck p g e width = r) : (g : ZMod p) ^ e = (r : ZMod p) :=
  zmod_pow_chunk (e1 := 0) (r1 := 1) (bitsOf e width) (by simp) he hr

private theorem checked_power_one {p g e : ℕ} (width : ℕ)
    (he : (bitsOf e width).foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0 = e)
    (hr : modCheck p g e width = 1) : (g : ZMod p) ^ e = 1 :=
  by simpa using checked_power width he hr

private theorem checked_power_not_one {p g e r : ℕ} (width : ℕ)
    (he : (bitsOf e width).foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0 = e)
    (hr : modCheck p g e width = r) (h : r % p ≠ 1 % p) : (g : ZMod p) ^ e ≠ 1 := by
  rw [checked_power width he hr]
  exact zmod_ne_one h

private def exponentBits (e width : ℕ) : ℕ :=
  (bitsOf e width).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0

private def modularLucasStep (n g width : ℕ) (factor : ℕ × ℕ) : Bool :=
  let e := (n-1) / factor.1
  decide (exponentBits e width = e ∧ modCheck n g e width % n ≠ 1 % n)

private theorem ordinary_prime_in_factor_list {q : ℕ} (prime : q.Prime) (digits : List (ℕ × ℕ))
    (h : q ∣ (digits.map fun r => r.1 ^ r.2).prod) :
    ∃ r ∈ digits, q ∣ r.1 := by
  induction digits with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at h
    exact (prime.not_dvd_one h).elim
  | cons r tail ih =>
    simp only [List.map_cons, List.prod_cons] at h
    rcases prime.dvd_mul.mp h with first | rest
    · exact ⟨r, List.mem_cons_self, prime.dvd_of_dvd_pow first⟩
    · obtain ⟨s, hs, hd⟩ := ih rest
      exact ⟨s, List.mem_cons_of_mem r hs, hd⟩

private theorem verified_lucas_list {n g : ℕ} (width : ℕ) (digits : List (ℕ × ℕ))
    (product : (digits.map fun r => r.1 ^ r.2).prod = n - 1)
    (primes : ∀ r ∈ digits, Nat.Prime r.1)
    (exponent : exponentBits (n - 1) width = n - 1)
    (one : modCheck n g (n - 1) width = 1)
    (steps : digits.all (modularLucasStep n g width) = true) :
    n.Prime := by
  apply lucas_primality n (g : ZMod n) (checked_power_one width exponent one)
  intro q qp qd
  rw [← product] at qd
  obtain ⟨r, hr, hd⟩ := ordinary_prime_in_factor_list qp digits qd
  have equals := (Nat.prime_dvd_prime_iff_eq qp (primes r hr)).mp hd
  subst q
  have reduced := List.all_eq_true.mp steps r hr
  simp only [modularLucasStep, decide_eq_true_eq] at reduced
  exact checked_power_not_one width reduced.1 rfl reduced.2

private theorem divisor_count_prime_power {p : ℕ} (prime : p.Prime) (e : ℕ) : tau (p^e) = e+1 := by
  unfold tau
  rw [Nat.divisors_prime_pow prime, Finset.card_map, Finset.card_range]

private def valueOf (factors : List (ℕ × ℕ)) : ℕ := (factors.map (fun (p,e) => p^e)).prod
private def countOf (factors : List (ℕ × ℕ)) : ℕ := (factors.map (fun x => x.2+1)).prod

private theorem prime_power_coprime_tail {p : ℕ} (prime : p.Prime)
    (factors : List (ℕ × ℕ)) (all : ∀ x ∈ factors, x.1.Prime ∧ p ≠ x.1) : p.Coprime (valueOf factors) := by
  induction factors with
  | nil => simp [valueOf]
  | cons x tail ih =>
    obtain ⟨xPrime, ne⟩ := all x (by simp)
    have cop : p.Coprime x.1 := prime.coprime_iff_not_dvd.mpr fun div =>
      ne ((Nat.prime_dvd_prime_iff_eq prime xPrime).mp div)
    exact (cop.pow_right x.2).mul_right (ih fun y mem => all y (by simp [mem]))

private theorem check_factors (factors : List (ℕ × ℕ)) (all : ∀ x ∈ factors, x.1.Prime)
    (distinct : (factors.map Prod.fst).Nodup) : tau (valueOf factors) = countOf factors := by
  induction factors with
  | nil => decide +kernel
  | cons x tail ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    have xPrime := all x (by simp)
    have cop := prime_power_coprime_tail xPrime tail (fun y hy =>
      ⟨all y (by simp [hy]), fun eq => distinct.1 (List.mem_map.mpr ⟨y,hy,eq.symm⟩)⟩)
    change (x.1^x.2 * valueOf tail).divisors.card = (x.2+1) * countOf tail
    rw [(cop.pow_left x.2).card_divisors_mul, show (x.1^x.2).divisors.card = x.2+1
      from divisor_count_prime_power xPrime _, show (valueOf tail).divisors.card = countOf tail
      from ih (fun y hy => all y (by simp [hy])) distinct.2]

private theorem checked_neighbor (p n : ℕ) (minus plus : List (ℕ × ℕ)) (prime : p.Prime)
    (minusPrime : ∀ x ∈ minus, x.1.Prime) (plusPrime : ∀ x ∈ plus, x.1.Prime)
    (cert : (minus.map Prod.fst).Nodup ∧ (plus.map Prod.fst).Nodup ∧
      valueOf minus = p-1 ∧ valueOf plus = p+1 ∧ countOf minus + countOf plus = n) :
    ∃ q : ℕ, q.Prime ∧ tau (q-1) + tau (q+1) = n := by
  refine ⟨p,prime,?_⟩
  rw [← cert.2.2.1, ← cert.2.2.2.1, check_factors minus minusPrime cert.1,
    check_factors plus plusPrime cert.2.1, cert.2.2.2.2]

private theorem odd_count_square {n : ℕ} (n0 : n ≠ 0) (odd : Odd (tau n)) : ∃ k : ℕ, n = k^2 := by
  have oddProduct : Odd (∏ p ∈ n.primeFactors, (n.factorization p + 1)) := by
    rw [← Nat.card_divisors n0]
    exact odd
  have evenFactors (p : ℕ) (member : p ∈ n.primeFactors) : Even (n.factorization p) := by
    by_contra oddFactor
    obtain ⟨k,eq⟩ := Nat.not_even_iff_odd.mp oddFactor
    have even : 2 ∣ n.factorization p+1 := ⟨k+1, by omega⟩
    have product := even.trans (Finset.dvd_prod_of_mem (fun q => n.factorization q+1) member)
    exact (Nat.not_even_iff_odd.mpr oddProduct) (even_iff_two_dvd.mpr product)
  refine ⟨∏ p ∈ n.primeFactors, p^(n.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  calc
    n = ∏ p ∈ n.primeFactors, p^n.factorization p := Nat.prod_primeFactors_pow_factorization n0
    _ = _ := Finset.prod_congr rfl fun p hp => by
      rw [← pow_mul]
      obtain ⟨k,eq⟩ := evenFactors p hp
      congr 1
      omega

private theorem successor_not_square {p s : ℕ} (prime : p.Prime) (large : 3 < p) : p+1 ≠ s^2 := by
  intro eq
  have s0 : s ≠ 0 := by rintro rfl; norm_num at eq
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero s0
  have product : p = k*(k+2) := by
    rw [Nat.succ_eq_add_one] at eq
    nlinarith
  rcases prime.eq_one_or_self_of_dvd k ⟨k+2,product⟩ with same | same
  · subst k
    omega
  · rw [same] at product
    nlinarith

private theorem odd_witness_shape {p : ℕ} (prime : p.Prime)
    (large : 3 < p) (odd : Odd (tau (p-1) + tau (p+1))) :
    ∃ k : ℕ, Even k ∧ p = k^2+1 := by
  have evenPlus : Even (tau (p+1)) := by
    by_contra notEven
    obtain ⟨k,eq⟩ := odd_count_square (by omega) (Nat.not_even_iff_odd.mp notEven)
    exact successor_not_square prime large eq
  have oddMinus : Odd (tau (p-1)) := by
    obtain ⟨u,hu⟩ := evenPlus
    obtain ⟨v,hv⟩ := odd
    refine Nat.odd_iff.mpr ?_
    omega
  obtain ⟨k,eq⟩ := odd_count_square (by omega) oddMinus
  refine ⟨k, ?_, by omega⟩
  have oddP : Odd p := (prime.eq_two_or_odd').resolve_left (by omega)
  have evenSquare : Even (k^2) := by
    obtain ⟨t,ht⟩ := oddP
    exact ⟨t, by omega⟩
  by_contra notEven
  have oddK := Nat.not_even_iff_odd.mp notEven
  have oddSquare : Odd (k^2) := by rw [pow_two]; exact Nat.odd_mul.mpr ⟨oddK,oddK⟩
  exact (Nat.not_even_iff_odd.mpr oddSquare) evenSquare

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_287297 : Nat.Prime 287297 := by
  refine verified_lucas_list (g := 3) 19 [(2, 6), (67, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_1008017 : Nat.Prime 1008017 := by
  refine verified_lucas_list (g := 3) 20 [(2, 4), (251, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_215297 : Nat.Prime 215297 := by
  refine verified_lucas_list (g := 3) 18 [(2, 8), (29, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_6885377 : Nat.Prime 6885377 := by
  refine verified_lucas_list (g := 3) 23 [(2, 12), (41, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_127507 : Nat.Prime 127507 := by
  refine verified_lucas_list (g := 19) 17 [(2, 1), (3, 1), (79, 1), (269, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_240101 : Nat.Prime 240101 := by
  refine verified_lucas_list (g := 3) 18 [(2, 2), (5, 2), (7, 4)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_1020101 : Nat.Prime 1020101 := by
  refine verified_lucas_list (g := 2) 20 [(2, 2), (5, 2), (101, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_20214017 : Nat.Prime 20214017 := by
  refine verified_lucas_list (g := 3) 25 [(2, 8), (281, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_1336337 : Nat.Prime 1336337 := by
  refine verified_lucas_list (g := 3) 21 [(2, 4), (17, 4)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_739601 : Nat.Prime 739601 := by
  refine verified_lucas_list (g := 3) 20 [(2, 4), (5, 2), (43, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_331777 : Nat.Prime 331777 := by
  refine verified_lucas_list (g := 5) 19 [(2, 12), (3, 4)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_577601 : Nat.Prime 577601 := by
  refine verified_lucas_list (g := 3) 20 [(2, 6), (5, 2), (19, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_614657 : Nat.Prime 614657 := by
  refine verified_lucas_list (g := 3) 20 [(2, 8), (7, 4)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_55591937 : Nat.Prime 55591937 := by
  refine verified_lucas_list (g := 3) 26 [(2, 10), (233, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_665857 : Nat.Prime 665857 := by
  refine verified_lucas_list (g := 5) 20 [(2, 8), (3, 2), (17, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_100673 : Nat.Prime 100673 := by
  refine verified_lucas_list (g := 3) 17 [(2, 6), (11, 2), (13, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_5856401 : Nat.Prime 5856401 := by
  refine verified_lucas_list (g := 7) 23 [(2, 4), (5, 2), (11, 4)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_10758401 : Nat.Prime 10758401 := by
  refine verified_lucas_list (g := 3) 24 [(2, 8), (5, 2), (41, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_597689 : Nat.Prime 597689 := by
  refine verified_lucas_list (g := 3) 20 [(2, 3), (7, 1), (13, 1), (821, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_4343057 : Nat.Prime 4343057 := by
  refine verified_lucas_list (g := 3) 23 [(2, 4), (521, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_828101 : Nat.Prime 828101 := by
  refine verified_lucas_list (g := 2) 20 [(2, 2), (5, 2), (7, 2), (13, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_22090001 : Nat.Prime 22090001 := by
  refine verified_lucas_list (g := 3) 25 [(2, 4), (5, 4), (47, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_40195601 : Nat.Prime 40195601 := by
  refine verified_lucas_list (g := 3) 26 [(2, 4), (5, 2), (317, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_106721 : Nat.Prime 106721 := by
  refine verified_lucas_list (g := 3) 17 [(2, 5), (5, 1), (23, 1), (29, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_32080897 : Nat.Prime 32080897 := by
  refine verified_lucas_list (g := 10) 25 [(2, 10), (3, 2), (59, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_16040449 : Nat.Prime 16040449 := by
  refine verified_lucas_list (g := 7) 24 [(2, 9), (3, 2), (59, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_4884101 : Nat.Prime 4884101 := by
  refine verified_lucas_list (g := 3) 23 [(2, 2), (5, 2), (13, 2), (17, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_3326977 : Nat.Prime 3326977 := by
  refine verified_lucas_list (g := 5) 22 [(2, 10), (3, 2), (19, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_876097 : Nat.Prime 876097 := by
  refine verified_lucas_list (g := 5) 20 [(2, 6), (3, 4), (13, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_438049 : Nat.Prime 438049 := by
  refine verified_lucas_list (g := 14) 19 [(2, 5), (3, 4), (13, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_173249 : Nat.Prime 173249 := by
  refine verified_lucas_list (g := 3) 18 [(2, 6), (2707, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_14318657 : Nat.Prime 14318657 := by
  refine verified_lucas_list (g := 3) 24 [(2, 6), (11, 2), (43, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_476101 : Nat.Prime 476101 := by
  refine verified_lucas_list (g := 6) 19 [(2, 2), (3, 2), (5, 2), (23, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_5904901 : Nat.Prime 5904901 := by
  refine verified_lucas_list (g := 2) 23 [(2, 2), (3, 10), (5, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_40960001 : Nat.Prime 40960001 := by
  refine verified_lucas_list (g := 3) 26 [(2, 16), (5, 4)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_208657 : Nat.Prime 208657 := by
  refine verified_lucas_list (g := 5) 18 [(2, 4), (3, 4), (7, 1), (23, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_118269961217 : Nat.Prime 118269961217 := by
  refine verified_lucas_list (g := 3) 37 [(2, 10), (11, 2), (977, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_3509911 : Nat.Prime 3509911 := by
  refine verified_lucas_list (g := 15) 22 [(2, 1), (3, 2), (5, 1), (59, 1), (661, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_730061489 : Nat.Prime 730061489 := by
  refine verified_lucas_list (g := 3) 30 [(2, 4), (13, 1), (3509911, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3509911

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_6230017 : Nat.Prime 6230017 := by
  refine verified_lucas_list (g := 10) 23 [(2, 12), (3, 2), (13, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_3115009 : Nat.Prime 3115009 := by
  refine verified_lucas_list (g := 11) 22 [(2, 11), (3, 2), (13, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_179999 : Nat.Prime 179999 := by
  refine verified_lucas_list (g := 7) 18 [(2, 1), (7, 1), (13, 1), (23, 1), (43, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_6071297 : Nat.Prime 6071297 := by
  refine verified_lucas_list (g := 3) 23 [(2, 10), (7, 2), (11, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_81432577 : Nat.Prime 81432577 := by
  refine verified_lucas_list (g := 5) 27 [(2, 12), (3, 2), (47, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_199374401 : Nat.Prime 199374401 := by
  refine verified_lucas_list (g := 3) 28 [(2, 6), (5, 2), (353, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_1822501 : Nat.Prime 1822501 := by
  refine verified_lucas_list (g := 6) 21 [(2, 2), (3, 6), (5, 4)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_155231 : Nat.Prime 155231 := by
  refine verified_lucas_list (g := 19) 18 [(2, 1), (5, 1), (19, 2), (43, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_310463 : Nat.Prime 310463 := by
  refine verified_lucas_list (g := 5) 19 [(2, 1), (155231, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · exact prime_155231

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_4326401 : Nat.Prime 4326401 := by
  refine verified_lucas_list (g := 3) 23 [(2, 10), (5, 2), (13, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_921601 : Nat.Prime 921601 := by
  refine verified_lucas_list (g := 11) 20 [(2, 12), (3, 2), (5, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_100799 : Nat.Prime 100799 := by
  refine verified_lucas_list (g := 17) 17 [(2, 1), (101, 1), (499, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_3413363777 : Nat.Prime 3413363777 := by
  refine verified_lucas_list (g := 3) 32 [(2, 6), (67, 2), (109, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_14440001 : Nat.Prime 14440001 := by
  refine verified_lucas_list (g := 3) 24 [(2, 6), (5, 4), (19, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_649151 : Nat.Prime 649151 := by
  refine verified_lucas_list (g := 19) 20 [(2, 1), (5, 2), (12983, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_1299601 : Nat.Prime 1299601 := by
  refine verified_lucas_list (g := 11) 21 [(2, 4), (3, 2), (5, 2), (19, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_649801 : Nat.Prime 649801 := by
  refine verified_lucas_list (g := 7) 20 [(2, 3), (3, 2), (5, 2), (19, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_353429 : Nat.Prime 353429 := by
  refine verified_lucas_list (g := 2) 19 [(2, 2), (149, 1), (593, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_168065297 : Nat.Prime 168065297 := by
  refine verified_lucas_list (g := 3) 28 [(2, 4), (7, 2), (463, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_446401 : Nat.Prime 446401 := by
  refine verified_lucas_list (g := 13) 19 [(2, 6), (3, 2), (5, 2), (31, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_176401 : Nat.Prime 176401 := by
  refine verified_lucas_list (g := 23) 18 [(2, 4), (3, 2), (5, 2), (7, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_225721 : Nat.Prime 225721 := by
  refine verified_lucas_list (g := 17) 18 [(2, 3), (3, 3), (5, 1), (11, 1), (19, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_22886657 : Nat.Prime 22886657 := by
  refine verified_lucas_list (g := 3) 25 [(2, 8), (13, 2), (23, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_388961 : Nat.Prime 388961 := by
  refine verified_lucas_list (g := 3) 19 [(2, 5), (5, 1), (11, 1), (13, 1), (17, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_94556177 : Nat.Prime 94556177 := by
  refine verified_lucas_list (g := 3) 27 [(2, 4), (11, 2), (13, 2), (17, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_5253121 : Nat.Prime 5253121 := by
  refine verified_lucas_list (g := 21) 23 [(2, 11), (3, 3), (5, 1), (19, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_110879 : Nat.Prime 110879 := by
  refine verified_lucas_list (g := 13) 17 [(2, 1), (55439, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_33918977 : Nat.Prime 33918977 := by
  refine verified_lucas_list (g := 3) 26 [(2, 12), (7, 2), (13, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_164587 : Nat.Prime 164587 := by
  refine verified_lucas_list (g := 2) 18 [(2, 1), (3, 1), (27431, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_658349 : Nat.Prime 658349 := by
  refine verified_lucas_list (g := 2) 20 [(2, 2), (164587, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · exact prime_164587

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_3459601 : Nat.Prime 3459601 := by
  refine verified_lucas_list (g := 13) 22 [(2, 4), (3, 2), (5, 2), (31, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_180181 : Nat.Prime 180181 := by
  refine verified_lucas_list (g := 6) 18 [(2, 2), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_228191237 : Nat.Prime 228191237 := by
  refine verified_lucas_list (g := 3) 28 [(2, 2), (7, 2), (13, 2), (83, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_547559 : Nat.Prime 547559 := by
  refine verified_lucas_list (g := 11) 20 [(2, 1), (11, 1), (24889, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_1095119 : Nat.Prime 1095119 := by
  refine verified_lucas_list (g := 7) 21 [(2, 1), (547559, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · exact prime_547559

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_1166401 : Nat.Prime 1166401 := by
  refine verified_lucas_list (g := 7) 21 [(2, 6), (3, 6), (5, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_138599 : Nat.Prime 138599 := by
  refine verified_lucas_list (g := 23) 18 [(2, 1), (23, 2), (131, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_2647719937 : Nat.Prime 2647719937 := by
  refine verified_lucas_list (g := 5) 32 [(2, 16), (3, 2), (67, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_1323859969 : Nat.Prime 1323859969 := by
  refine verified_lucas_list (g := 7) 31 [(2, 15), (3, 2), (67, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_356399 : Nat.Prime 356399 := by
  refine verified_lucas_list (g := 7) 19 [(2, 1), (7, 1), (25457, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_5664401 : Nat.Prime 5664401 := by
  refine verified_lucas_list (g := 3) 23 [(2, 4), (5, 2), (7, 2), (17, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_151201 : Nat.Prime 151201 := by
  refine verified_lucas_list (g := 17) 18 [(2, 5), (3, 3), (5, 2), (7, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_170459137 : Nat.Prime 170459137 := by
  refine verified_lucas_list (g := 10) 28 [(2, 16), (3, 2), (17, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_165173 : Nat.Prime 165173 := by
  refine verified_lucas_list (g := 2) 18 [(2, 2), (7, 1), (17, 1), (347, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_330347 : Nat.Prime 330347 := by
  refine verified_lucas_list (g := 2) 19 [(2, 1), (165173, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · norm_num
  · exact prime_165173

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_1982083 : Nat.Prime 1982083 := by
  refine verified_lucas_list (g := 2) 21 [(2, 1), (3, 1), (330347, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_330347

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_305761 : Nat.Prime 305761 := by
  refine verified_lucas_list (g := 29) 19 [(2, 5), (3, 1), (5, 1), (7, 2), (13, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_145540097 : Nat.Prime 145540097 := by
  refine verified_lucas_list (g := 3) 28 [(2, 10), (13, 2), (29, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_314161 : Nat.Prime 314161 := by
  refine verified_lucas_list (g := 37) 19 [(2, 4), (3, 1), (5, 1), (7, 1), (11, 1), (17, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_157081 : Nat.Prime 157081 := by
  refine verified_lucas_list (g := 26) 18 [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (17, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_1172377601 : Nat.Prime 1172377601 := by
  refine verified_lucas_list (g := 3) 31 [(2, 12), (5, 2), (107, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_287281 : Nat.Prime 287281 := by
  refine verified_lucas_list (g := 13) 19 [(2, 4), (3, 3), (5, 1), (7, 1), (19, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_7485697 : Nat.Prime 7485697 := by
  refine verified_lucas_list (g := 5) 23 [(2, 8), (3, 4), (19, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_166319 : Nat.Prime 166319 := by
  refine verified_lucas_list (g := 23) 18 [(2, 1), (137, 1), (607, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_261921857 : Nat.Prime 261921857 := by
  refine verified_lucas_list (g := 3) 28 [(2, 6), (7, 2), (17, 4)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_748801 : Nat.Prime 748801 := by
  refine verified_lucas_list (g := 29) 20 [(2, 8), (3, 2), (5, 2), (13, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_5361168401 : Nat.Prime 5361168401 := by
  refine verified_lucas_list (g := 3) 33 [(2, 4), (5, 2), (7, 2), (523, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_825049 : Nat.Prime 825049 := by
  refine verified_lucas_list (g := 17) 20 [(2, 3), (3, 2), (7, 1), (1637, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_436801 : Nat.Prime 436801 := by
  refine verified_lucas_list (g := 11) 19 [(2, 6), (3, 1), (5, 2), (7, 1), (13, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_218401 : Nat.Prime 218401 := by
  refine verified_lucas_list (g := 22) 18 [(2, 5), (3, 1), (5, 2), (7, 1), (13, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_2073601 : Nat.Prime 2073601 := by
  refine verified_lucas_list (g := 7) 21 [(2, 10), (3, 4), (5, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_226799 : Nat.Prime 226799 := by
  refine verified_lucas_list (g := 11) 18 [(2, 1), (11, 1), (13, 2), (61, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_97219601 : Nat.Prime 97219601 := by
  refine verified_lucas_list (g := 6) 27 [(2, 4), (5, 2), (17, 2), (29, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_262079 : Nat.Prime 262079 := by
  refine verified_lucas_list (g := 11) 18 [(2, 1), (59, 1), (2221, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_263218177 : Nat.Prime 263218177 := by
  refine verified_lucas_list (g := 7) 28 [(2, 10), (3, 2), (13, 4)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_633599 : Nat.Prime 633599 := by
  refine verified_lucas_list (g := 7) 20 [(2, 1), (7, 1), (167, 1), (271, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_285474817 : Nat.Prime 285474817 := by
  refine verified_lucas_list (g := 7) 29 [(2, 18), (3, 2), (11, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_411347 : Nat.Prime 411347 := by
  refine verified_lucas_list (g := 2) 19 [(2, 1), (13, 2), (1217, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_935999 : Nat.Prime 935999 := by
  refine verified_lucas_list (g := 7) 20 [(2, 1), (7, 2), (9551, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_22127617 : Nat.Prime 22127617 := by
  refine verified_lucas_list (g := 5) 25 [(2, 10), (3, 2), (7, 4)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_2984689 : Nat.Prime 2984689 := by
  refine verified_lucas_list (g := 13) 22 [(2, 4), (3, 4), (7, 2), (47, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_7290001 : Nat.Prime 7290001 := by
  refine verified_lucas_list (g := 14) 23 [(2, 4), (3, 6), (5, 4)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_383041 : Nat.Prime 383041 := by
  refine verified_lucas_list (g := 11) 19 [(2, 6), (3, 2), (5, 1), (7, 1), (19, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_1574502401 : Nat.Prime 1574502401 := by
  refine verified_lucas_list (g := 3) 31 [(2, 16), (5, 2), (31, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_573299 : Nat.Prime 573299 := by
  refine verified_lucas_list (g := 6) 20 [(2, 1), (11, 2), (23, 1), (103, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_5511577601 : Nat.Prime 5511577601 := by
  refine verified_lucas_list (g := 3) 33 [(2, 18), (5, 2), (29, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_22404787 : Nat.Prime 22404787 := by
  refine verified_lucas_list (g := 5) 25 [(2, 1), (3, 1), (1117, 1), (3343, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_388081 : Nat.Prime 388081 := by
  refine verified_lucas_list (g := 39) 19 [(2, 4), (3, 2), (5, 1), (7, 2), (11, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_615040001 : Nat.Prime 615040001 := by
  refine verified_lucas_list (g := 3) 30 [(2, 10), (5, 4), (31, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_3297601 : Nat.Prime 3297601 := by
  refine verified_lucas_list (g := 7) 22 [(2, 6), (3, 2), (5, 2), (229, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_2936989637 : Nat.Prime 2936989637 := by
  refine verified_lucas_list (g := 2) 32 [(2, 2), (7, 6), (79, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_892079 : Nat.Prime 892079 := by
  refine verified_lucas_list (g := 11) 20 [(2, 1), (11, 1), (23, 1), (41, 1), (43, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_7617601 : Nat.Prime 7617601 := by
  refine verified_lucas_list (g := 7) 23 [(2, 6), (3, 2), (5, 2), (23, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_3808801 : Nat.Prime 3808801 := by
  refine verified_lucas_list (g := 7) 22 [(2, 5), (3, 2), (5, 2), (23, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_1216799 : Nat.Prime 1216799 := by
  refine verified_lucas_list (g := 11) 21 [(2, 1), (11, 1), (19, 1), (41, 1), (71, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_3343614977 : Nat.Prime 3343614977 := by
  refine verified_lucas_list (g := 3) 32 [(2, 10), (13, 2), (139, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_327599 : Nat.Prime 327599 := by
  refine verified_lucas_list (g := 19) 19 [(2, 1), (19, 1), (37, 1), (233, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_1742401 : Nat.Prime 1742401 := by
  refine verified_lucas_list (g := 7) 21 [(2, 6), (3, 2), (5, 2), (11, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_825551 : Nat.Prime 825551 := by
  refine verified_lucas_list (g := 17) 20 [(2, 1), (5, 2), (11, 1), (19, 1), (79, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_194323601 : Nat.Prime 194323601 := by
  refine verified_lucas_list (g := 3) 28 [(2, 4), (5, 2), (17, 2), (41, 2)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem prime_332641 : Nat.Prime 332641 := by
  refine verified_lucas_list (g := 19) 19 [(2, 5), (3, 3), (5, 1), (7, 1), (11, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro row member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem witness_3 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 3 :=
  checked_neighbor 2 3 [] [(3,1)] (by norm_num)
    (by simp)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst x
      norm_num)
    (by decide +kernel)

private theorem witness_5 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 5 :=
  checked_neighbor 3 5 [(2,1)] [(2,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst x
      norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst x
      norm_num)
    (by decide +kernel)

private theorem witness_7 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 7 :=
  checked_neighbor 5 7 [(2,2)] [(2,1), (3,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst x
      norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_8 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 8 :=
  checked_neighbor 7 8 [(2,1), (3,1)] [(2,3)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst x
      norm_num)
    (by decide +kernel)

private theorem witness_10 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 10 :=
  checked_neighbor 11 10 [(2,1), (5,1)] [(2,2), (3,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_11 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 11 :=
  checked_neighbor 17 11 [(2,4)] [(2,1), (3,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst x
      norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_12 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 12 :=
  checked_neighbor 19 12 [(2,1), (3,2)] [(2,2), (5,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_13 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 13 :=
  checked_neighbor 37 13 [(2,2), (3,2)] [(2,1), (19,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_14 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 14 :=
  checked_neighbor 29 14 [(2,2), (7,1)] [(2,1), (3,1), (5,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_16 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 16 :=
  checked_neighbor 41 16 [(2,3), (5,1)] [(2,1), (3,1), (7,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_17 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 17 :=
  checked_neighbor 101 17 [(2,2), (5,2)] [(2,1), (3,1), (17,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_18 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 18 :=
  checked_neighbor 79 18 [(2,1), (3,1), (13,1)] [(2,4), (5,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_20 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 20 :=
  checked_neighbor 71 20 [(2,1), (5,1), (7,1)] [(2,3), (3,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_21 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 21 :=
  checked_neighbor 197 21 [(2,2), (7,2)] [(2,1), (3,2), (11,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_22 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 22 :=
  checked_neighbor 179 22 [(2,1), (89,1)] [(2,2), (3,2), (5,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_23 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 23 :=
  checked_neighbor 401 23 [(2,4), (5,2)] [(2,1), (3,1), (67,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_24 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 24 :=
  checked_neighbor 199 24 [(2,1), (3,2), (11,1)] [(2,3), (5,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_25 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 25 :=
  checked_neighbor 2917 25 [(2,2), (3,6)] [(2,1), (1459,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_26 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 26 :=
  checked_neighbor 181 26 [(2,2), (3,2), (5,1)] [(2,1), (7,1), (13,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_27 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 27 :=
  checked_neighbor 577 27 [(2,6), (3,2)] [(2,1), (17,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_28 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 28 :=
  checked_neighbor 239 28 [(2,1), (7,1), (17,1)] [(2,4), (3,1), (5,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_29 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 29 :=
  checked_neighbor 3137 29 [(2,6), (7,2)] [(2,1), (3,1), (523,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_30 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 30 :=
  checked_neighbor 883 30 [(2,1), (3,2), (7,2)] [(2,2), (13,1), (17,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_31 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 31 :=
  checked_neighbor 4357 31 [(2,2), (3,2), (11,2)] [(2,1), (2179,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_32 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 32 :=
  checked_neighbor 419 32 [(2,1), (11,1), (19,1)] [(2,2), (3,1), (5,1), (7,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_33 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 33 :=
  checked_neighbor 1297 33 [(2,4), (3,4)] [(2,1), (11,1), (59,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_34 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 34 :=
  checked_neighbor 701 34 [(2,2), (5,2), (7,1)] [(2,1), (3,3), (13,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_35 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 35 :=
  checked_neighbor 12101 35 [(2,2), (5,2), (11,2)] [(2,1), (3,1), (2017,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_36 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 36 :=
  checked_neighbor 839 36 [(2,1), (419,1)] [(2,3), (3,1), (5,1), (7,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_37 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 37 :=
  checked_neighbor 62501 37 [(2,2), (5,6)] [(2,1), (3,1), (11,1), (947,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_38 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 38 :=
  checked_neighbor 881 38 [(2,4), (5,1), (11,1)] [(2,1), (3,2), (7,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_39 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 39 :=
  checked_neighbor 30977 39 [(2,8), (11,2)] [(2,1), (3,2), (1721,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_40 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 40 :=
  checked_neighbor 1429 40 [(2,2), (3,1), (7,1), (17,1)] [(2,1), (5,1), (11,1), (13,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_41 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 41 :=
  checked_neighbor 21317 41 [(2,2), (73,2)] [(2,1), (3,1), (11,1), (17,1), (19,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_42 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 42 :=
  checked_neighbor 2351 42 [(2,1), (5,2), (47,1)] [(2,4), (3,1), (7,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_43 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 43 :=
  checked_neighbor 16901 43 [(2,2), (5,2), (13,2)] [(2,1), (3,3), (313,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_44 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 44 :=
  checked_neighbor 1259 44 [(2,1), (17,1), (37,1)] [(2,2), (3,2), (5,1), (7,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_45 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 45 :=
  checked_neighbor 287297 45 [(2,6), (67,2)] [(2,1), (3,2), (11,1), (1451,1)] prime_287297
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_46 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 46 :=
  checked_neighbor 1871 46 [(2,1), (5,1), (11,1), (17,1)] [(2,4), (3,2), (13,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_47 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 47 :=
  checked_neighbor 1008017 47 [(2,4), (251,2)] [(2,1), (3,3), (11,1), (1697,1)] prime_1008017
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_48 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 48 :=
  checked_neighbor 2161 48 [(2,4), (3,3), (5,1)] [(2,1), (23,1), (47,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_49 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 49 :=
  checked_neighbor 7057 49 [(2,4), (3,2), (7,2)] [(2,1), (3529,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_50 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 50 :=
  checked_neighbor 4049 50 [(2,4), (11,1), (23,1)] [(2,1), (3,4), (5,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_51 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 51 :=
  checked_neighbor 215297 51 [(2,8), (29,2)] [(2,1), (3,5), (443,1)] prime_215297
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_52 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 52 :=
  checked_neighbor 3079 52 [(2,1), (3,4), (19,1)] [(2,3), (5,1), (7,1), (11,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_53 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 53 :=
  checked_neighbor 15877 53 [(2,2), (3,4), (7,2)] [(2,1), (17,1), (467,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_54 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 54 :=
  checked_neighbor 3361 54 [(2,5), (3,1), (5,1), (7,1)] [(2,1), (41,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_55 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 55 :=
  checked_neighbor 6885377 55 [(2,12), (41,2)] [(2,1), (3,3), (127507,1)] prime_6885377
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_127507)
    (by decide +kernel)

private theorem witness_56 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 56 :=
  checked_neighbor 2521 56 [(2,3), (3,2), (5,1), (7,1)] [(2,1), (13,1), (97,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_57 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 57 :=
  checked_neighbor 240101 57 [(2,2), (5,2), (7,4)] [(2,1), (3,2), (13339,1)] prime_240101
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_58 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 58 :=
  checked_neighbor 6481 58 [(2,4), (3,4), (5,1)] [(2,1), (7,1), (463,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_59 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 59 :=
  checked_neighbor 1020101 59 [(2,2), (5,2), (101,2)] [(2,1), (3,1), (17,1), (73,1), (137,1)] prime_1020101
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_60 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 60 :=
  checked_neighbor 4159 60 [(2,1), (3,3), (7,1), (11,1)] [(2,6), (5,1), (13,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_61 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 61 :=
  checked_neighbor 33857 61 [(2,6), (23,2)] [(2,1), (3,4), (11,1), (19,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_62 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 62 :=
  checked_neighbor 6299 62 [(2,1), (47,1), (67,1)] [(2,2), (3,2), (5,2), (7,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_63 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 63 :=
  checked_neighbor 20214017 63 [(2,8), (281,2)] [(2,1), (3,2), (11,2), (9281,1)] prime_20214017
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_64 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 64 :=
  checked_neighbor 5279 64 [(2,1), (7,1), (13,1), (29,1)] [(2,5), (3,1), (5,1), (11,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_65 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 65 :=
  checked_neighbor 1336337 65 [(2,4), (17,4)] [(2,1), (3,4), (73,1), (113,1)] prime_1336337
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_66 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 66 :=
  checked_neighbor 11551 66 [(2,1), (3,1), (5,2), (7,1), (11,1)] [(2,5), (19,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_67 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 67 :=
  checked_neighbor 69697 67 [(2,6), (3,2), (11,2)] [(2,1), (34849,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_68 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 68 :=
  checked_neighbor 5039 68 [(2,1), (11,1), (229,1)] [(2,4), (3,2), (5,1), (7,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_69 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 69 :=
  checked_neighbor 739601 69 [(2,4), (5,2), (43,2)] [(2,1), (3,2), (17,1), (2417,1)] prime_739601
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_70 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 70 :=
  checked_neighbor 20789 70 [(2,2), (5197,1)] [(2,1), (3,3), (5,1), (7,1), (11,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_71 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 71 :=
  checked_neighbor 14401 71 [(2,6), (3,2), (5,2)] [(2,1), (19,1), (379,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_72 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 72 :=
  checked_neighbor 7561 72 [(2,3), (3,3), (5,1), (7,1)] [(2,1), (19,1), (199,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_73 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 73 :=
  checked_neighbor 331777 73 [(2,12), (3,4)] [(2,1), (19,1), (8731,1)] prime_331777
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_74 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 74 :=
  checked_neighbor 25919 74 [(2,1), (12959,1)] [(2,6), (3,4), (5,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_75 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 75 :=
  checked_neighbor 577601 75 [(2,6), (5,2), (19,2)] [(2,1), (3,2), (32089,1)] prime_577601
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_76 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 76 :=
  checked_neighbor 10079 76 [(2,1), (5039,1)] [(2,5), (3,2), (5,1), (7,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_77 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 77 :=
  checked_neighbor 614657 77 [(2,8), (7,4)] [(2,1), (3,1), (11,1), (67,1), (139,1)] prime_614657
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_78 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 78 :=
  checked_neighbor 16561 78 [(2,4), (3,2), (5,1), (23,1)] [(2,1), (7,2), (13,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_79 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 79 :=
  checked_neighbor 78401 79 [(2,6), (5,2), (7,2)] [(2,1), (3,1), (73,1), (179,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_80 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 80 :=
  checked_neighbor 13441 80 [(2,7), (3,1), (5,1), (7,1)] [(2,1), (11,1), (13,1), (47,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_81 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 81 :=
  checked_neighbor 55591937 81 [(2,10), (233,2)] [(2,1), (3,2), (17,1), (139,1), (1307,1)] prime_55591937
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_82 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 82 :=
  checked_neighbor 38611 82 [(2,1), (3,3), (5,1), (11,1), (13,1)] [(2,2), (7,2), (197,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_83 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 83 :=
  checked_neighbor 32401 83 [(2,4), (3,4), (5,2)] [(2,1), (17,1), (953,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_84 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 84 :=
  checked_neighbor 13859 84 [(2,1), (13,2), (41,1)] [(2,2), (3,2), (5,1), (7,1), (11,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_85 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 85 :=
  checked_neighbor 44101 85 [(2,2), (3,2), (5,2), (7,2)] [(2,1), (22051,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_86 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 86 :=
  checked_neighbor 23761 86 [(2,4), (3,3), (5,1), (11,1)] [(2,1), (109,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_87 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 87 :=
  checked_neighbor 665857 87 [(2,8), (3,2), (17,2)] [(2,1), (577,2)] prime_665857
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_88 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 88 :=
  checked_neighbor 21839 88 [(2,1), (61,1), (179,1)] [(2,4), (3,1), (5,1), (7,1), (13,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_89 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 89 :=
  checked_neighbor 57601 89 [(2,8), (3,2), (5,2)] [(2,1), (83,1), (347,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_90 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 90 :=
  checked_neighbor 100673 90 [(2,6), (11,2), (13,1)] [(2,1), (3,2), (7,1), (17,1), (47,1)] prime_100673
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_91 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 91 :=
  checked_neighbor 5856401 91 [(2,4), (5,2), (11,4)] [(2,1), (3,1), (283,1), (3449,1)] prime_5856401
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_92 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 92 :=
  checked_neighbor 20161 92 [(2,6), (3,2), (5,1), (7,1)] [(2,1), (17,1), (593,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_93 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 93 :=
  checked_neighbor 10758401 93 [(2,8), (5,2), (41,2)] [(2,1), (3,2), (597689,1)] prime_10758401
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_597689)
    (by decide +kernel)

private theorem witness_94 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 94 :=
  checked_neighbor 56701 94 [(2,2), (3,4), (5,2), (7,1)] [(2,1), (28351,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_95 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 95 :=
  checked_neighbor 4343057 95 [(2,4), (521,2)] [(2,1), (3,4), (17,1), (19,1), (83,1)] prime_4343057
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_96 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 96 :=
  checked_neighbor 22679 96 [(2,1), (17,1), (23,1), (29,1)] [(2,3), (3,4), (5,1), (7,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_97 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 97 :=
  checked_neighbor 828101 97 [(2,2), (5,2), (7,2), (13,2)] [(2,1), (3,1), (11,1), (12547,1)] prime_828101
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_98 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 98 :=
  checked_neighbor 35279 98 [(2,1), (31,1), (569,1)] [(2,4), (3,2), (5,1), (7,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_99 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 99 :=
  checked_neighbor 22090001 99 [(2,4), (5,4), (47,2)] [(2,1), (3,1), (11,2), (30427,1)] prime_22090001
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_100 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 100 :=
  checked_neighbor 30241 100 [(2,5), (3,3), (5,1), (7,1)] [(2,1), (15121,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_101 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 101 :=
  checked_neighbor 40195601 101 [(2,4), (5,2), (317,2)] [(2,1), (3,6), (19,1), (1451,1)] prime_40195601
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_102 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 102 :=
  checked_neighbor 106721 102 [(2,5), (5,1), (23,1), (29,1)] [(2,1), (3,2), (7,2), (11,2)] prime_106721
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_103 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 103 :=
  checked_neighbor 32080897 103 [(2,10), (3,2), (59,2)] [(2,1), (16040449,1)] prime_32080897
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · exact prime_16040449)
    (by decide +kernel)

private theorem witness_104 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 104 :=
  checked_neighbor 42841 104 [(2,3), (3,2), (5,1), (7,1), (17,1)] [(2,1), (31,1), (691,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_105 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 105 :=
  checked_neighbor 4884101 105 [(2,2), (5,2), (13,2), (17,2)] [(2,1), (3,2), (19,1), (14281,1)] prime_4884101
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_106 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 106 :=
  checked_neighbor 35281 106 [(2,4), (3,2), (5,1), (7,2)] [(2,1), (13,1), (23,1), (59,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_107 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 107 :=
  checked_neighbor 3326977 107 [(2,10), (3,2), (19,2)] [(2,1), (739,1), (2251,1)] prime_3326977
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_108 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 108 :=
  checked_neighbor 45361 108 [(2,4), (3,4), (5,1), (7,1)] [(2,1), (37,1), (613,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_109 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 109 :=
  checked_neighbor 876097 109 [(2,6), (3,4), (13,2)] [(2,1), (438049,1)] prime_876097
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · exact prime_438049)
    (by decide +kernel)

private theorem witness_110 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 110 :=
  checked_neighbor 173249 110 [(2,6), (2707,1)] [(2,1), (3,2), (5,3), (7,1), (11,1)] prime_173249
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_111 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 111 :=
  checked_neighbor 14318657 111 [(2,6), (11,2), (43,2)] [(2,1), (3,2), (17,1), (73,1), (641,1)] prime_14318657
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_112 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 112 :=
  checked_neighbor 78121 112 [(2,3), (3,2), (5,1), (7,1), (31,1)] [(2,1), (11,1), (53,1), (67,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_113 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 113 :=
  checked_neighbor 476101 113 [(2,2), (3,2), (5,2), (23,2)] [(2,1), (11,1), (17,1), (19,1), (67,1)] prime_476101
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_114 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 114 :=
  checked_neighbor 79201 114 [(2,5), (3,2), (5,2), (11,1)] [(2,1), (199,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_115 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 115 :=
  checked_neighbor 5904901 115 [(2,2), (3,10), (5,2)] [(2,1), (41,1), (107,1), (673,1)] prime_5904901
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_116 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 116 :=
  checked_neighbor 81901 116 [(2,2), (3,2), (5,2), (7,1), (13,1)] [(2,1), (31,1), (1321,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_117 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 117 :=
  checked_neighbor 40960001 117 [(2,16), (5,4)] [(2,1), (3,1), (83,1), (233,1), (353,1)] prime_40960001
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_118 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 118 :=
  checked_neighbor 208657 118 [(2,4), (3,4), (7,1), (23,1)] [(2,1), (17,2), (19,2)] prime_208657
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_119 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 119 :=
  checked_neighbor 118269961217 119 [(2,10), (11,2), (977,2)] [(2,1), (3,4), (730061489,1)] prime_118269961217
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_730061489)
    (by decide +kernel)

private theorem witness_120 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 120 :=
  checked_neighbor 87359 120 [(2,1), (31,1), (1409,1)] [(2,6), (3,1), (5,1), (7,1), (13,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_121 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 121 :=
  checked_neighbor 6230017 121 [(2,12), (3,2), (13,2)] [(2,1), (3115009,1)] prime_6230017
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · exact prime_3115009)
    (by decide +kernel)

private theorem witness_122 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 122 :=
  checked_neighbor 179999 122 [(2,1), (7,1), (13,1), (23,1), (43,1)] [(2,5), (3,2), (5,4)] prime_179999
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_123 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 123 :=
  checked_neighbor 6071297 123 [(2,10), (7,2), (11,2)] [(2,1), (3,1), (19,2), (2803,1)] prime_6071297
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_124 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 124 :=
  checked_neighbor 92399 124 [(2,1), (46199,1)] [(2,4), (3,1), (5,2), (7,1), (11,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_125 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 125 :=
  checked_neighbor 81432577 125 [(2,12), (3,2), (47,2)] [(2,1), (433,1), (94033,1)] prime_81432577
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_126 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 126 :=
  checked_neighbor 65521 126 [(2,4), (3,2), (5,1), (7,1), (13,1)] [(2,1), (181,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_127 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 127 :=
  checked_neighbor 199374401 127 [(2,6), (5,2), (353,2)] [(2,1), (3,1), (17,1), (43,1), (131,1), (347,1)] prime_199374401
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_128 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 128 :=
  checked_neighbor 55439 128 [(2,1), (53,1), (523,1)] [(2,4), (3,2), (5,1), (7,1), (11,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_129 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 129 :=
  checked_neighbor 1822501 129 [(2,2), (3,6), (5,4)] [(2,1), (11,2), (17,1), (443,1)] prime_1822501
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_130 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 130 :=
  checked_neighbor 310463 130 [(2,1), (155231,1)] [(2,6), (3,2), (7,2), (11,1)] prime_310463
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · exact prime_155231)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_131 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 131 :=
  checked_neighbor 4326401 131 [(2,10), (5,2), (13,2)] [(2,1), (3,1), (41,1), (43,1), (409,1)] prime_4326401
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_132 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 132 :=
  checked_neighbor 155231 132 [(2,1), (5,1), (19,2), (43,1)] [(2,5), (3,2), (7,2), (11,1)] prime_155231
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_133 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 133 :=
  checked_neighbor 921601 133 [(2,12), (3,2), (5,2)] [(2,1), (11,1), (163,1), (257,1)] prime_921601
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_134 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 134 :=
  checked_neighbor 100799 134 [(2,1), (101,1), (499,1)] [(2,6), (3,2), (5,2), (7,1)] prime_100799
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_135 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 135 :=
  checked_neighbor 3413363777 135 [(2,6), (67,2), (109,2)] [(2,1), (3,2), (11,2), (89,1), (17609,1)] prime_3413363777
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_136 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 136 :=
  checked_neighbor 65519 136 [(2,1), (17,1), (41,1), (47,1)] [(2,4), (3,2), (5,1), (7,1), (13,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_137 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 137 :=
  checked_neighbor 14440001 137 [(2,6), (5,4), (19,2)] [(2,1), (3,1), (43,1), (97,1), (577,1)] prime_14440001
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_138 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 138 :=
  checked_neighbor 649151 138 [(2,1), (5,2), (12983,1)] [(2,6), (3,2), (7,2), (23,1)] prime_649151
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_139 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 139 :=
  checked_neighbor 1299601 139 [(2,4), (3,2), (5,2), (19,2)] [(2,1), (649801,1)] prime_1299601
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · exact prime_649801)
    (by decide +kernel)

private theorem witness_140 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 140 :=
  checked_neighbor 353429 140 [(2,2), (149,1), (593,1)] [(2,1), (3,3), (5,1), (7,1), (11,1), (17,1)] prime_353429
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_141 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 141 :=
  checked_neighbor 168065297 141 [(2,4), (7,2), (463,2)] [(2,1), (3,2), (17,1), (19,1), (137,1), (211,1)] prime_168065297
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_142 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 142 :=
  checked_neighbor 446401 142 [(2,6), (3,2), (5,2), (31,1)] [(2,1), (11,1), (103,1), (197,1)] prime_446401
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_143 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 143 :=
  checked_neighbor 176401 143 [(2,4), (3,2), (5,2), (7,2)] [(2,1), (193,1), (457,1)] prime_176401
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_144 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 144 :=
  checked_neighbor 225721 144 [(2,3), (3,3), (5,1), (11,1), (19,1)] [(2,1), (7,1), (23,1), (701,1)] prime_225721
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_145 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 145 :=
  checked_neighbor 22886657 145 [(2,8), (13,2), (23,2)] [(2,1), (3,3), (17,1), (107,1), (233,1)] prime_22886657
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_146 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 146 :=
  checked_neighbor 388961 146 [(2,5), (5,1), (11,1), (13,1), (17,1)] [(2,1), (3,4), (7,4)] prime_388961
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_147 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 147 :=
  checked_neighbor 94556177 147 [(2,4), (11,2), (13,2), (17,2)] [(2,1), (3,2), (5253121,1)] prime_94556177
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_5253121)
    (by decide +kernel)

private theorem witness_148 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 148 :=
  checked_neighbor 110879 148 [(2,1), (55439,1)] [(2,5), (3,2), (5,1), (7,1), (11,1)] prime_110879
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_149 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 149 :=
  checked_neighbor 33918977 149 [(2,12), (7,2), (13,2)] [(2,1), (3,1), (17,1), (193,1), (1723,1)] prime_33918977
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_150 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 150 :=
  checked_neighbor 658349 150 [(2,2), (164587,1)] [(2,1), (3,2), (5,2), (7,1), (11,1), (19,1)] prime_658349
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · exact prime_164587)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_151 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 151 :=
  checked_neighbor 3459601 151 [(2,4), (3,2), (5,2), (31,2)] [(2,1), (17,1), (97,1), (1049,1)] prime_3459601
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_152 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 152 :=
  checked_neighbor 180181 152 [(2,2), (3,2), (5,1), (7,1), (11,1), (13,1)] [(2,1), (23,1), (3917,1)] prime_180181
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_153 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 153 :=
  checked_neighbor 228191237 153 [(2,2), (7,2), (13,2), (83,2)] [(2,1), (3,2), (11,2), (17,1), (6163,1)] prime_228191237
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_154 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 154 :=
  checked_neighbor 1095119 154 [(2,1), (547559,1)] [(2,4), (3,4), (5,1), (13,2)] prime_1095119
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · exact prime_547559)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_155 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 155 :=
  checked_neighbor 1166401 155 [(2,6), (3,6), (5,2)] [(2,1), (643,1), (907,1)] prime_1166401
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_156 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 156 :=
  checked_neighbor 138599 156 [(2,1), (23,2), (131,1)] [(2,3), (3,2), (5,2), (7,1), (11,1)] prime_138599
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_157 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 157 :=
  checked_neighbor 2647719937 157 [(2,16), (3,2), (67,2)] [(2,1), (1323859969,1)] prime_2647719937
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · exact prime_1323859969)
    (by decide +kernel)

private theorem witness_158 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 158 :=
  checked_neighbor 356399 158 [(2,1), (7,1), (25457,1)] [(2,4), (3,4), (5,2), (11,1)] prime_356399
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_159 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 159 :=
  checked_neighbor 5664401 159 [(2,4), (5,2), (7,2), (17,2)] [(2,1), (3,2), (137,1), (2297,1)] prime_5664401
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_160 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 160 :=
  checked_neighbor 151201 160 [(2,5), (3,3), (5,2), (7,1)] [(2,1), (19,1), (23,1), (173,1)] prime_151201
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_161 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 161 :=
  checked_neighbor 170459137 161 [(2,16), (3,2), (17,2)] [(2,1), (43,1), (1982083,1)] prime_170459137
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_1982083)
    (by decide +kernel)

private theorem witness_162 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 162 :=
  checked_neighbor 305761 162 [(2,5), (3,1), (5,1), (7,2), (13,1)] [(2,1), (17,2), (23,2)] prime_305761
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_163 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 163 :=
  checked_neighbor 145540097 163 [(2,10), (13,2), (29,2)] [(2,1), (3,3), (11,1), (89,1), (2753,1)] prime_145540097
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_164 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 164 :=
  checked_neighbor 314161 164 [(2,4), (3,1), (5,1), (7,1), (11,1), (17,1)] [(2,1), (157081,1)] prime_314161
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · exact prime_157081)
    (by decide +kernel)

private theorem witness_165 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 165 :=
  checked_neighbor 1172377601 165 [(2,12), (5,2), (107,2)] [(2,1), (3,2), (11,1), (1571,1), (3769,1)] prime_1172377601
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_166 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 166 :=
  checked_neighbor 287281 166 [(2,4), (3,3), (5,1), (7,1), (19,1)] [(2,1), (379,2)] prime_287281
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_167 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 167 :=
  checked_neighbor 7485697 167 [(2,8), (3,4), (19,2)] [(2,1), (11,1), (41,1), (43,1), (193,1)] prime_7485697
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_168 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 168 :=
  checked_neighbor 166319 168 [(2,1), (137,1), (607,1)] [(2,4), (3,3), (5,1), (7,1), (11,1)] prime_166319
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_169 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 169 :=
  checked_neighbor 261921857 169 [(2,6), (7,2), (17,4)] [(2,1), (3,1), (11,1), (41,1), (43,1), (2251,1)] prime_261921857
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_170 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 170 :=
  checked_neighbor 748801 170 [(2,8), (3,2), (5,2), (13,1)] [(2,1), (43,1), (8707,1)] prime_748801
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_171 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 171 :=
  checked_neighbor 5361168401 171 [(2,4), (5,2), (7,2), (523,2)] [(2,1), (3,2), (19,2), (825049,1)] prime_5361168401
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact prime_825049)
    (by decide +kernel)

private theorem witness_172 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 172 :=
  checked_neighbor 436801 172 [(2,6), (3,1), (5,2), (7,1), (13,1)] [(2,1), (218401,1)] prime_436801
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · exact prime_218401)
    (by decide +kernel)

private theorem witness_173 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 173 :=
  checked_neighbor 2073601 173 [(2,10), (3,4), (5,2)] [(2,1), (139,1), (7459,1)] prime_2073601
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_174 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 174 :=
  checked_neighbor 226799 174 [(2,1), (11,1), (13,2), (61,1)] [(2,4), (3,4), (5,2), (7,1)] prime_226799
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_175 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 175 :=
  checked_neighbor 97219601 175 [(2,4), (5,2), (17,2), (29,2)] [(2,1), (3,4), (571,1), (1051,1)] prime_97219601
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_176 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 176 :=
  checked_neighbor 262079 176 [(2,1), (59,1), (2221,1)] [(2,6), (3,2), (5,1), (7,1), (13,1)] prime_262079
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_177 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 177 :=
  checked_neighbor 263218177 177 [(2,10), (3,2), (13,4)] [(2,1), (251,2), (2089,1)] prime_263218177
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_178 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 178 :=
  checked_neighbor 633599 178 [(2,1), (7,1), (167,1), (271,1)] [(2,8), (3,2), (5,2), (11,1)] prime_633599
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_179 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 179 :=
  checked_neighbor 285474817 179 [(2,18), (3,2), (11,2)] [(2,1), (347,1), (411347,1)] prime_285474817
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact prime_411347)
    (by decide +kernel)

private theorem witness_180 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 180 :=
  checked_neighbor 935999 180 [(2,1), (7,2), (9551,1)] [(2,6), (3,2), (5,3), (13,1)] prime_935999
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_181 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 181 :=
  checked_neighbor 22127617 181 [(2,10), (3,2), (7,4)] [(2,1), (41,1), (449,1), (601,1)] prime_22127617
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_182 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 182 :=
  checked_neighbor 2984689 182 [(2,4), (3,4), (7,2), (47,1)] [(2,1), (5,1), (17,1), (97,1), (181,1)] prime_2984689
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_183 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 183 :=
  checked_neighbor 7290001 183 [(2,4), (3,6), (5,4)] [(2,1), (67,1), (54403,1)] prime_7290001
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_184 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 184 :=
  checked_neighbor 383041 184 [(2,6), (3,2), (5,1), (7,1), (19,1)] [(2,1), (11,1), (23,1), (757,1)] prime_383041
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_185 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 185 :=
  checked_neighbor 1574502401 185 [(2,16), (5,2), (31,2)] [(2,1), (3,1), (11,1), (641,1), (37217,1)] prime_1574502401
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_186 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 186 :=
  checked_neighbor 573299 186 [(2,1), (11,2), (23,1), (103,1)] [(2,2), (3,2), (5,2), (7,2), (13,1)] prime_573299
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_187 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 187 :=
  checked_neighbor 5511577601 187 [(2,18), (5,2), (29,2)] [(2,1), (3,1), (41,1), (22404787,1)] prime_5511577601
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact prime_22404787)
    (by decide +kernel)

private theorem witness_188 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 188 :=
  checked_neighbor 388081 188 [(2,4), (3,2), (5,1), (7,2), (11,1)] [(2,1), (61,1), (3181,1)] prime_388081
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_189 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 189 :=
  checked_neighbor 615040001 189 [(2,10), (5,4), (31,2)] [(2,1), (3,2), (3083,1), (11083,1)] prime_615040001
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_190 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 190 :=
  checked_neighbor 3297601 190 [(2,6), (3,2), (5,2), (229,1)] [(2,1), (7,3), (11,1), (19,1), (23,1)] prime_3297601
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_191 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 191 :=
  checked_neighbor 2936989637 191 [(2,2), (7,6), (79,2)] [(2,1), (3,3), (11,1), (19,1), (433,1), (601,1)] prime_2936989637
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_192 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 192 :=
  checked_neighbor 892079 192 [(2,1), (11,1), (23,1), (41,1), (43,1)] [(2,4), (3,3), (5,1), (7,1), (59,1)] prime_892079
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_193 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 193 :=
  checked_neighbor 7617601 193 [(2,6), (3,2), (5,2), (23,2)] [(2,1), (3808801,1)] prime_7617601
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · norm_num
      · exact prime_3808801)
    (by decide +kernel)

private theorem witness_194 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 194 :=
  checked_neighbor 1216799 194 [(2,1), (11,1), (19,1), (41,1), (71,1)] [(2,5), (3,2), (5,2), (13,2)] prime_1216799
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_195 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 195 :=
  checked_neighbor 3343614977 195 [(2,10), (13,2), (139,2)] [(2,1), (3,1), (11,1), (17,2), (307,1), (571,1)] prime_3343614977
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_196 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 196 :=
  checked_neighbor 327599 196 [(2,1), (19,1), (37,1), (233,1)] [(2,4), (3,2), (5,2), (7,1), (13,1)] prime_327599
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_197 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 197 :=
  checked_neighbor 1742401 197 [(2,6), (3,2), (5,2), (11,2)] [(2,1), (67,1), (13003,1)] prime_1742401
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_198 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 198 :=
  checked_neighbor 825551 198 [(2,1), (5,2), (11,1), (19,1), (79,1)] [(2,4), (3,4), (7,2), (13,1)] prime_825551
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_199 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 199 :=
  checked_neighbor 194323601 199 [(2,4), (5,2), (17,2), (41,2)] [(2,1), (3,1), (11,1), (19,1), (241,1), (643,1)] prime_194323601
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem witness_200 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 200 :=
  checked_neighbor 332641 200 [(2,5), (3,3), (5,1), (7,1), (11,1)] [(2,1), (59,1), (2819,1)] prime_332641
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num)
    (by decide +kernel)

private theorem checked_prefix (n : ℕ) (positive : 1 ≤ n) (small : n ≤ 200)
    (notMissing : n ∉ ({1,2,4,6,9,15,19} : Set ℕ)) :
    ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = n := by
  interval_cases n
  · exact (notMissing (by decide)).elim
  · exact (notMissing (by decide)).elim
  · exact witness_3
  · exact (notMissing (by decide)).elim
  · exact witness_5
  · exact (notMissing (by decide)).elim
  · exact witness_7
  · exact witness_8
  · exact (notMissing (by decide)).elim
  · exact witness_10
  · exact witness_11
  · exact witness_12
  · exact witness_13
  · exact witness_14
  · exact (notMissing (by decide)).elim
  · exact witness_16
  · exact witness_17
  · exact witness_18
  · exact (notMissing (by decide)).elim
  · exact witness_20
  · exact witness_21
  · exact witness_22
  · exact witness_23
  · exact witness_24
  · exact witness_25
  · exact witness_26
  · exact witness_27
  · exact witness_28
  · exact witness_29
  · exact witness_30
  · exact witness_31
  · exact witness_32
  · exact witness_33
  · exact witness_34
  · exact witness_35
  · exact witness_36
  · exact witness_37
  · exact witness_38
  · exact witness_39
  · exact witness_40
  · exact witness_41
  · exact witness_42
  · exact witness_43
  · exact witness_44
  · exact witness_45
  · exact witness_46
  · exact witness_47
  · exact witness_48
  · exact witness_49
  · exact witness_50
  · exact witness_51
  · exact witness_52
  · exact witness_53
  · exact witness_54
  · exact witness_55
  · exact witness_56
  · exact witness_57
  · exact witness_58
  · exact witness_59
  · exact witness_60
  · exact witness_61
  · exact witness_62
  · exact witness_63
  · exact witness_64
  · exact witness_65
  · exact witness_66
  · exact witness_67
  · exact witness_68
  · exact witness_69
  · exact witness_70
  · exact witness_71
  · exact witness_72
  · exact witness_73
  · exact witness_74
  · exact witness_75
  · exact witness_76
  · exact witness_77
  · exact witness_78
  · exact witness_79
  · exact witness_80
  · exact witness_81
  · exact witness_82
  · exact witness_83
  · exact witness_84
  · exact witness_85
  · exact witness_86
  · exact witness_87
  · exact witness_88
  · exact witness_89
  · exact witness_90
  · exact witness_91
  · exact witness_92
  · exact witness_93
  · exact witness_94
  · exact witness_95
  · exact witness_96
  · exact witness_97
  · exact witness_98
  · exact witness_99
  · exact witness_100
  · exact witness_101
  · exact witness_102
  · exact witness_103
  · exact witness_104
  · exact witness_105
  · exact witness_106
  · exact witness_107
  · exact witness_108
  · exact witness_109
  · exact witness_110
  · exact witness_111
  · exact witness_112
  · exact witness_113
  · exact witness_114
  · exact witness_115
  · exact witness_116
  · exact witness_117
  · exact witness_118
  · exact witness_119
  · exact witness_120
  · exact witness_121
  · exact witness_122
  · exact witness_123
  · exact witness_124
  · exact witness_125
  · exact witness_126
  · exact witness_127
  · exact witness_128
  · exact witness_129
  · exact witness_130
  · exact witness_131
  · exact witness_132
  · exact witness_133
  · exact witness_134
  · exact witness_135
  · exact witness_136
  · exact witness_137
  · exact witness_138
  · exact witness_139
  · exact witness_140
  · exact witness_141
  · exact witness_142
  · exact witness_143
  · exact witness_144
  · exact witness_145
  · exact witness_146
  · exact witness_147
  · exact witness_148
  · exact witness_149
  · exact witness_150
  · exact witness_151
  · exact witness_152
  · exact witness_153
  · exact witness_154
  · exact witness_155
  · exact witness_156
  · exact witness_157
  · exact witness_158
  · exact witness_159
  · exact witness_160
  · exact witness_161
  · exact witness_162
  · exact witness_163
  · exact witness_164
  · exact witness_165
  · exact witness_166
  · exact witness_167
  · exact witness_168
  · exact witness_169
  · exact witness_170
  · exact witness_171
  · exact witness_172
  · exact witness_173
  · exact witness_174
  · exact witness_175
  · exact witness_176
  · exact witness_177
  · exact witness_178
  · exact witness_179
  · exact witness_180
  · exact witness_181
  · exact witness_182
  · exact witness_183
  · exact witness_184
  · exact witness_185
  · exact witness_186
  · exact witness_187
  · exact witness_188
  · exact witness_189
  · exact witness_190
  · exact witness_191
  · exact witness_192
  · exact witness_193
  · exact witness_194
  · exact witness_195
  · exact witness_196
  · exact witness_197
  · exact witness_198
  · exact witness_199
  · exact witness_200

private theorem square_witness {n k : ℕ} (prime : (k^2+1).Prime)
    (count : tau (k^2)+tau (k^2+2) = n) : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = n := by
  exact ⟨k^2+1,prime,by simpa [Nat.add_assoc] using count⟩

theorem odd_attainment (n : ℕ) (large : 200 < n) (odd : Odd n) :
    (∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = n) ↔
      (∃ k : ℕ, Even k ∧ (k^2+1).Prime ∧ tau (k^2)+tau (k^2+2) = n) := by
  constructor
  · rintro ⟨p,prime,count⟩
    have gt : 3 < p := by
      by_contra! small
      have table : ∀ r : Fin 4, r.val.Prime → tau (r.val-1)+tau (r.val+1) ≤ 200 := by decide +kernel
      have limit := table ⟨p,by omega⟩ prime
      change tau (p-1)+tau (p+1) ≤ 200 at limit
      omega
    obtain ⟨k,even,shape⟩ := odd_witness_shape prime gt (count.symm ▸ odd)
    refine ⟨k,even,shape ▸ prime,?_⟩
    rw [shape] at count
    simpa [Nat.add_assoc] using count
  · rintro ⟨k,_,prime,count⟩
    exact square_witness prime count

/-- Odd counts past the verified range arise from primes one above an even square. -/
def H1 : Prop := ∀ n : ℕ, 200 < n → Odd n →
  ∃ k : ℕ, Even k ∧ (k^2+1).Prime ∧ tau (k^2)+tau (k^2+2) = n

/-- The remaining even counts past the verified range. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → Even n →
  ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = n

theorem main : H1 → H2 → OMA.R_oeis_a090483_R1.H2 := by
  intro oddTail evenTail n positive notMissing
  by_cases small : n ≤ 200
  · exact checked_prefix n positive small notMissing
  · have large : 200 < n := by omega
    by_cases even : Even n
    · exact evenTail n large even
    · have odd := Nat.not_even_iff_odd.mp even
      exact (odd_attainment n large odd).mpr (oddTail n large odd)

end OMA.R_oeis_a090483_R1_H2_R1

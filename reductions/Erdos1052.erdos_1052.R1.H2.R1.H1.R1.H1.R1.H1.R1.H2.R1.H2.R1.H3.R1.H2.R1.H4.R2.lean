import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
# Prime and composite quotients of the binary exponent

Seven additional odd quotients are excluded by a repeated simple prime in
the successor factors. For a prime quotient, every binary prime other
than 257 has exact order sixteen times the quotient. For a composite
quotient, the binary component splits into 257 and two coprime,
nontrivial factors.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4
-- Credit: @kumagi

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R2


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

private theorem prime_seed_of_phase {d a p : ℕ} (phase : a % (2*d) = d)
    (certificate : (2 : ZMod p)^d + 1 = 0) : p ∣ 2^a+1 := by
  have zero : ((2^d+1 : ℕ) : ZMod p) = 0 := by
    push_cast
    exact certificate
  exact ((ZMod.natCast_eq_zero_iff _ _).mp zero).trans (two_pow_add_one_dvd_of_odd_mul phase)

set_option maxRecDepth 60000 in
theorem additional_classes {a : ℕ} {P : Finset ℕ} (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1) * (1+3^7) * ∏ p ∈ P, (p+1) = 2^(a+1) * 3^7 * ∏ p ∈ P, p)
    (phase : a%16=8) :
    ∀ k ∈ ({373,953,5861,6073,6329,6469,6653} : Finset ℕ), a%(16*k) ≠ 8*k := by
  have kernel : ∀ p : ℕ, p.Prime → p ∣ 3^7 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨successor, seed, unique, _, _, _, repeated, _⟩ := facts primes kernel balance
  have outside {p : ℕ} (ne : p ≠ 3) : p ∉ ({3} : Finset ℕ) := by simpa using ne
  have base257 : 257 ∈ P := seed 257 (by norm_num) (by decide) (by decide)
    (prime_seed_of_phase (d := 8) phase (by decide))
  have base43 : 43 ∈ P := successor 43 (by norm_num) (by decide) (by decide) 257 base257 (by decide)
  have base547 : 547 ∈ P := repeated 547 (by norm_num) (by decide) (by decide) (by decide)
  have base137 : 137 ∈ P := successor 137 (by norm_num) (by decide) (by decide) 547 base547 (by decide)
  have clash {d p c r : ℕ} (hit : a % (2*d) = d) (pc : (2 : ZMod p)^d+1=0)
      (primeP : p.Prime) (p2 : p≠2) (p3 : p≠3)
      (primeC : c.Prime) (c2 : c≠2) (c3 : c≠3)
      (other : r ∈ P) (different : p≠r) (left : c ∣ p+1) (right : c ∣ r+1) : False :=
    different (unique c primeC c2 (outside c3) p
      (seed p primeP p2 (outside p3) (prime_seed_of_phase hit pc)) r other left right)
  intro k member hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact clash (d := 2984) (p := 23873) (c := 23) hk (by reduce_mod_char)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      base137 (by decide) (by decide) (by decide)
  · exact clash (d := 7624) (p := 30497) (c := 23) hk (by reduce_mod_char)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      base137 (by decide) (by decide) (by decide)
  · exact clash (d := 46888) (p := 1687969) (c := 23) hk (by reduce_mod_char)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      base137 (by decide) (by decide) (by decide)
  · exact clash (d := 48584) (p := 388673) (c := 11) hk (by reduce_mod_char)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      base43 (by decide) (by decide) (by decide)
  · exact clash (d := 50632) (p := 202529) (c := 43) hk (by reduce_mod_char)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      base257 (by decide) (by decide) (by decide)
  · exact clash (d := 51752) (p := 414017) (c := 11) hk (by reduce_mod_char)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      base43 (by decide) (by decide) (by decide)
  · exact clash (d := 53224) (p := 212897) (c := 137) hk (by reduce_mod_char)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      base547 (by decide) (by decide) (by decide)

private theorem root_power {p a : ℕ} (root : p ∣ 2^a+1) : (2 : ZMod p)^a = -1 := by
  have zero := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr root
  push_cast at zero
  exact eq_neg_of_add_eq_zero_left zero

private theorem nat_prime_two_nonzero {p : ℕ} (prime : p.Prime) (p2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro zero
  have divides : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
  exact p2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp divides)

theorem exact_order_of_prime_quotient {m p : ℕ} (primeM : m.Prime) (oddM : Odd m)
    (primeP : p.Prime) (p2 : p ≠ 2) (different : p ≠ 257) (root : p ∣ 2^(8*m)+1) :
    orderOf (2 : ZMod p) = 16*m := by
  let g : ZMod p := 2
  have invert : g^(8*m) = -1 := root_power root
  have negOne : (-1 : ZMod p) ≠ 1 := by
    intro equal
    exact nat_prime_two_nonzero primeP p2 (by linear_combination -equal)
  have orderDvd : orderOf g ∣ 16*m := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 16*m = (8*m)*2 by omega, pow_mul, invert]
    norm_num
  have notSmall : ¬ orderOf g ∣ 8*m := by
    intro hit
    exact negOne (invert.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hit))
  obtain ⟨s,t,hs,ht,eq⟩ := exists_dvd_and_dvd_of_dvd_mul orderDvd
  obtain ⟨j,hj,hsj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show s ∣ 2^4 from hs)
  have jFour : j = 4 := by
    by_contra notFour
    apply notSmall
    rw [eq, hsj]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (show j ≤ 3 by omega)) ht
  rcases (Nat.dvd_prime primeM).mp ht with one | same
  · have order16 : orderOf g = 16 := by rw [eq, hsj, jFour, one]; decide
    have power16 : g^16 = 1 := orderOf_dvd_iff_pow_eq_one.mp (order16 ▸ dvd_refl _)
    obtain ⟨k,hk⟩ := oddM
    have smaller : g^8 = -1 := by
      rw [show 8*m = 16*k+8 by omega, pow_add, pow_mul, power16, one_pow, one_mul] at invert
      exact invert
    have shifted : g^8 + 1 = 0 := by
      rw [smaller]
      norm_num
    have zero : ((257 : ℕ) : ZMod p) = 0 := by
      rw [show (257 : ℕ) = 2^8+1 by decide, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      exact shifted
    exact (different ((Nat.prime_dvd_prime_iff_eq primeP (by norm_num)).mp
      ((ZMod.natCast_eq_zero_iff 257 p).mp zero))).elim
  · simpa [g, hsj, jFour, same] using eq

theorem prime_quotient_congruence {m p : ℕ} (primeM : m.Prime) (oddM : Odd m)
    (primeP : p.Prime) (p2 : p ≠ 2) (different : p ≠ 257) (root : p ∣ 2^(8*m)+1) :
    32*m ∣ p-1 := by
  let _ : Fact p.Prime := ⟨primeP⟩
  have order := exact_order_of_prime_quotient primeM oddM primeP p2 different root
  have divides : 16*m ∣ p-1 := by
    rw [← order]
    exact ZMod.orderOf_dvd_card_sub_one (nat_prime_two_nonzero primeP p2)
  have eight : 8 ∣ p-1 := (dvd_mul_of_dvd_left (by decide : 8 ∣ 16) m).trans divides
  have two : 2 ∣ p-1 := (by decide : 2 ∣ 8).trans eight
  have twiceHalf : 2*((p-1)/2) = p-1 := Nat.mul_div_cancel' two
  have mod8 : p%8=1 := by have := primeP.two_le; omega
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff p2).mpr (Or.inl mod8)
  have xNonzero : x ≠ 0 := fun zero => nat_prime_two_nonzero primeP p2 (by simpa [zero] using hx)
  have halfPower : (2 : ZMod p)^((p-1)/2) = 1 := by
    rw [hx, ← sq, ← pow_mul, twiceHalf, ZMod.pow_card_sub_one_eq_one xNonzero]
  obtain ⟨j,hj⟩ := orderOf_dvd_of_pow_eq_one halfPower
  refine ⟨j, ?_⟩
  calc
    p-1 = 2*((p-1)/2) := twiceHalf.symm
    _ = (32*m)*j := by rw [hj,order]; ring

theorem squarefree_seed {m : ℕ} {P : Finset ℕ} (positive : 0 < m)
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^(8*m)+1) * (1+3^7) * ∏ p ∈ P, (p+1) =
      2^(8*m+1) * 3^7 * ∏ p ∈ P, p) :
    ∀ p : ℕ, p.Prime → ¬ p^2 ∣ 2^(8*m)+1 := by
  have kernel : ∀ p : ℕ, p.Prime → p ∣ 3^7 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨_, _, _, _, noSquare, _, _, _⟩ := facts primes kernel balance
  intro p prime hit
  have power : p ∣ 2^(8*m)+1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hit
  have different2 : p ≠ 2 := by
    rintro rfl
    have evenPart : 2 ∣ 2^(8*m) := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right evenPart).mpr power)
  have different3 : p ≠ 3 := by
    rintro rfl
    have one : (2 : ZMod 3)^(8*m) = 1 := by
      rw [pow_mul, show (2 : ZMod 3)^8 = 1 by decide, one_pow]
    have impossible := one.symm.trans (root_power power)
    exact (by decide : (1 : ZMod 3) ≠ -1) impossible
  exact noSquare p prime different2 (by simpa using different3) (by simpa [pow_two] using hit)

theorem split_composite_seed {m : ℕ} (large : 1 < m) (oddM : Odd m) (composite : ¬ m.Prime)
    (squarefree : ∀ p : ℕ, p.Prime → ¬ p^2 ∣ 2^(8*m)+1) :
    ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ Nat.Coprime u v ∧ 2^(8*m)+1 = 257*u*v := by
  obtain ⟨d, primeD, divides⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have dSmall : d < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) divides)
    (fun equal => composite (equal ▸ primeD))
  obtain ⟨k,hk⟩ := divides
  have oddBoth : Odd (d*k) := hk ▸ oddM
  obtain ⟨oddD,oddK⟩ := Nat.odd_mul.mp oddBoth
  have divSmall : 257 ∣ 2^(8*d)+1 := by
    have hit : 2^8+1 ∣ (2^8)^d+1 := by
      simpa only [one_pow] using oddD.nat_add_dvd_pow_add_pow (2^8) 1
    rwa [← pow_mul, show (2 : ℕ)^8+1 = 257 by decide] at hit
  have divLarge : 2^(8*d)+1 ∣ 2^(8*m)+1 := by
    have hit : 2^(8*d)+1 ∣ (2^(8*d))^k+1 := by
      simpa only [one_pow] using oddK.nat_add_dvd_pow_add_pow (2^(8*d)) 1
    rwa [← pow_mul, mul_assoc, ← hk] at hit
  obtain ⟨u,hu⟩ := divSmall
  obtain ⟨v,hv⟩ := divLarge
  have low : 257 < 2^(8*d)+1 := by
    have := primeD.two_le
    exact Nat.add_lt_add_right (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ))
      (show 8 < 8*d by omega)) 1
  have high : 2^(8*d)+1 < 2^(8*m)+1 :=
    Nat.add_lt_add_right (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ))
      (Nat.mul_lt_mul_of_pos_left dSmall (by decide))) 1
  have uLarge : 1 < u := by
    by_contra! small
    have bound := Nat.mul_le_mul_left 257 small
    rw [← hu,mul_one] at bound
    exact (not_le_of_gt low) bound
  have vLarge : 1 < v := by
    by_contra! small
    have bound := Nat.mul_le_mul_left (2^(8*d)+1) small
    rw [← hv,mul_one] at bound
    exact (not_le_of_gt high) bound
  have eq : 2^(8*m)+1 = 257*u*v := hv.trans (by rw [hu])
  refine ⟨u,v,uLarge,vLarge,?_,eq⟩
  by_contra noncoprime
  change Nat.gcd u v ≠ 1 at noncoprime
  obtain ⟨p,primeP,divGcd⟩ := Nat.exists_prime_and_dvd noncoprime
  have term : p*p ∣ u*v := mul_dvd_mul
    (divGcd.trans (Nat.gcd_dvd_left u v)) (divGcd.trans (Nat.gcd_dvd_right u v))
  have hit : p*p ∣ 2^(8*m)+1 := by
    rw [eq,mul_assoc]
    exact dvd_mul_of_dvd_right term 257
  exact squarefree p primeP (by simpa [pow_two] using hit)

private theorem exponent_phase {a : ℕ} (minimum : 262 ≤ a) (phase : a % 16 = 8) :
    1 < a/8 ∧ a = 8*(a/8) ∧ Odd (a/8) :=
  ⟨by omega, by omega, ⟨a/16, by omega⟩⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    padicValNat 2 n % 16 = 8 →
    (∀ d,10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 848 ≠ 424 →
    (∀ k ∈ ({37,41,43,47,67,71,79,89,97,103,107,113,131,163,173,179,191,193,211,223,227,229,233,239,257,263,271,277,317,331,353,383,397,409,419,443,449,463,479,487}
       ∪ {503,523,547,571,607,613,641,673,701,719,751,757,769,787,821,827,857,877,881,887,907,941,971,1013,1091,1151,1163,1193,1213,1223,1229,1237,1283,1289,1303,1319,1321,1427,1453,1471}
       ∪ {1483,1499,1511,1553,1559,1567,1571,1583,1621,1627,1657,1667,1693,1721,1733,1741,1759,1777,1787,1789,1831,1871,1873,1879,1907,1913,1933,1951,1993,2003,2063,2081,2089,2099,2129,2137,2207,2243,2269,2281}
       ∪ {2293,2297,2309,2311,2339,2347,2371,2381,2393,2399,2411,2417,2423,2459,2467,2473,2477,2531,2539,2549,2551,2591,2621,2677,2683,2687,2699,2719,2729,2741,2753,2777,2789,2791,2801,2819,2879,2909,2917,2969}
       ∪ {2999,3011,3023,3083,3109,3119,3127,3167,3181,3187,3203,3233,3251,3313,3323,3331,3359,3391,3413,3457,3461,3467,3469,3491,3517,3539,3541,3581,3583,3607,3617,3677,3691,3697,3721,3727,3779,3793,3797,3803}
       ∪ {3821,3833,3847,3881,3943,3947,3989,4027,4051,4073,4093,4133,4231,4241,4261,4273,4289,4349,4397,4409,4463,4481,4513,4591,4597,4621,4637,4639,4657,4679,4721,4723,4733,4799,4801,4831,4931,4937,4969,4973}
       ∪ {4987,4999,5023,5081,5099,5147,5167,5209,5233,5237,5261,5273,5309,5329,5333,5347,5351,5353,5387,5399,5407,5413,5507,5519,5563,5623,5651,5653}
       ∪ {59,73,83}
       ∪ {373,953,5861,6073,6329,6469,6653} : Finset ℕ), padicValNat 2 n % (16 * k) ≠ 8 * k) →
    (padicValNat 2 n / 8).Prime →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 2 ^ padicValNat 2 n + 1 →
      orderOf (2 : ZMod p) = 16 * (padicValNat 2 n / 8) ∧ 32 * (padicValNat 2 n / 8) ∣ p - 1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    padicValNat 2 n % 16 = 8 →
    (∀ d,10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 848 ≠ 424 →
    (∀ k ∈ ({37,41,43,47,67,71,79,89,97,103,107,113,131,163,173,179,191,193,211,223,227,229,233,239,257,263,271,277,317,331,353,383,397,409,419,443,449,463,479,487}
       ∪ {503,523,547,571,607,613,641,673,701,719,751,757,769,787,821,827,857,877,881,887,907,941,971,1013,1091,1151,1163,1193,1213,1223,1229,1237,1283,1289,1303,1319,1321,1427,1453,1471}
       ∪ {1483,1499,1511,1553,1559,1567,1571,1583,1621,1627,1657,1667,1693,1721,1733,1741,1759,1777,1787,1789,1831,1871,1873,1879,1907,1913,1933,1951,1993,2003,2063,2081,2089,2099,2129,2137,2207,2243,2269,2281}
       ∪ {2293,2297,2309,2311,2339,2347,2371,2381,2393,2399,2411,2417,2423,2459,2467,2473,2477,2531,2539,2549,2551,2591,2621,2677,2683,2687,2699,2719,2729,2741,2753,2777,2789,2791,2801,2819,2879,2909,2917,2969}
       ∪ {2999,3011,3023,3083,3109,3119,3127,3167,3181,3187,3203,3233,3251,3313,3323,3331,3359,3391,3413,3457,3461,3467,3469,3491,3517,3539,3541,3581,3583,3607,3617,3677,3691,3697,3721,3727,3779,3793,3797,3803}
       ∪ {3821,3833,3847,3881,3943,3947,3989,4027,4051,4073,4093,4133,4231,4241,4261,4273,4289,4349,4397,4409,4463,4481,4513,4591,4597,4621,4637,4639,4657,4679,4721,4723,4733,4799,4801,4831,4931,4937,4969,4973}
       ∪ {4987,4999,5023,5081,5099,5147,5167,5209,5233,5237,5261,5273,5309,5329,5333,5347,5351,5353,5387,5399,5407,5413,5507,5519,5563,5623,5651,5653}
       ∪ {59,73,83}
       ∪ {373,953,5861,6073,6329,6469,6653} : Finset ℕ), padicValNat 2 n % (16 * k) ≠ 8 * k) →
    ¬ (padicValNat 2 n / 8).Prime →
    (∃ u v : ℕ, 1 < u ∧ 1 < v ∧ Nat.Coprime u v ∧
      2 ^ padicValNat 2 n + 1 = 257 * u * v) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by

  rintro ⟨A₁, bound₁⟩ ⟨A₂, bound₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn unique exponent minA phase small not53 forbidden
  have nonzero := hn.2.ne'
  have simple {r : ℕ} (mem : r ∈ n.primeFactors) (notTwo : r ≠ 2) (notThree : r ≠ 3) :
      n.factorization r = 1 := by
    have prime := Nat.prime_of_mem_primeFactors mem
    have positive := prime.factorization_pos_of_dvd nonzero (Nat.dvd_of_mem_primeFactors mem)
    by_contra different
    exact notThree ((unique r).mp ⟨prime, notTwo,
      (prime.pow_dvd_iff_le_factorization nonzero).mpr (by omega)⟩)
  have three : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((unique 3).mpr rfl).2.2
  have member := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, three, nonzero⟩
  obtain ⟨primes, balance⟩ := kernel_balance_one hn member (by decide) (fun r => simple)
  rw [Nat.factorization_def n Nat.prime_two, exponent] at balance
  have new := additional_classes primes balance phase
  have combined := fun k hk => (Finset.mem_union.mp hk).elim (forbidden k) (new k)
  obtain ⟨large, split, odd⟩ := exponent_phase minA phase
  by_cases prime : (padicValNat 2 n / 8).Prime
  · have primitive (p : ℕ) (pp : p.Prime) (p2 : p ≠ 2) (p257 : p ≠ 257)
        (root : p ∣ 2 ^ padicValNat 2 n + 1) :
        orderOf (2 : ZMod p) = 16 * (padicValNat 2 n / 8) ∧
          32 * (padicValNat 2 n / 8) ∣ p - 1 := by
      have div : p ∣ 2 ^ (8 * (padicValNat 2 n / 8)) + 1 := split ▸ root
      exact ⟨exact_order_of_prime_quotient prime odd pp p2 p257 div,
        prime_quotient_congruence prime odd pp p2 p257 div⟩
    exact (bound₁ n hn unique exponent minA phase small not53 combined prime primitive).trans (le_max_left _ _)
  · rw [split] at balance
    have squarefree := squarefree_seed (lt_trans Nat.zero_lt_one large) primes balance
    have factorization := split_composite_seed large odd prime squarefree
    have factorization' : ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ Nat.Coprime u v ∧
        2 ^ padicValNat 2 n + 1 = 257 * u * v := by
      simpa only [← split] using factorization
    exact (bound₂ n hn unique exponent minA phase small not53 combined prime factorization').trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R2

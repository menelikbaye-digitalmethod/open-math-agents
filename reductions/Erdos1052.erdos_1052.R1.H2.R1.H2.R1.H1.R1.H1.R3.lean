import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
This splits the 223 family by the two-adic valuation of its exponent.
The original reduction branches on abundance. This split instead assigns
forced kernel members from the seed, with an explicit cutoff at high valuations.

The low-level forcing proof is adapted from @adammcarter's later descendant.
The general seed-order bound is from the parallel Fermat-branch proof.
-/

/-- Every odd prime divisor of the seed at level `t` is 1 modulo `2^(t+2)`.
The odd multiple `u` need not be fixed. -/
theorem seed_prime_dvd_sub_one {p t u : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ht : 2 ≤ t) (hd : p ∣ 2 ^ (2 ^ t * u) + 1) : 2 ^ (t+2) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hz2 : (2 : ZMod p) ≠ 0 := by
    intro he
    have hpdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast he)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpdiv)
  let x := (2 : ZMod p) ^ u
  have hx : x ≠ 0 := pow_ne_zero _ hz2
  have hnegative : x ^ (2 ^ t) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at hz
    dsimp [x]
    rw [← pow_mul, mul_comm u]
    exact eq_neg_of_add_eq_zero_left hz
  have hnot : x ^ (2 ^ t) ≠ 1 := by
    intro h
    have hnegone : (-1 : ZMod p) = 1 := hnegative.symm.trans h
    apply hz2
    linear_combination -hnegone
  have hpower : x ^ (2 ^ (t+1)) = 1 := by
    rw [pow_succ 2 t, pow_mul, hnegative]
    norm_num
  have hord := orderOf_eq_prime_pow hnot hpower
  have hdOrder := ZMod.orderOf_dvd_card_sub_one hx
  rw [hord] at hdOrder
  have h8 : 8 ∣ p - 1 := (pow_dvd_pow 2 (by omega : 3 ≤ t+1)).trans hdOrder
  have hmod : p % 8 = 1 := by have := hp.one_lt; omega
  have hsq := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hmod)
  have hEuler := (ZMod.euler_criterion p hz2).mp hsq
  have hxhalf : x ^ (p / 2) = 1 := by
    dsimp [x]
    rw [← pow_mul, mul_comm u, pow_mul, hEuler, one_pow]
  have hh := orderOf_dvd_of_pow_eq_one hxhalf
  rw [hord] at hh
  obtain ⟨k, hk⟩ := hh
  refine ⟨k, ?_⟩
  rw [pow_succ 2 (t+1), Nat.mul_right_comm, ← hk]
  omega

namespace Erdos1052Fermat223

private theorem primeNoSmallDivisor {z d : ℕ} (hz : z.Prime)
    (hd : 2 ≤ d) (hlt : d < z) (hdvd : d ∣ z) : False :=
  (ne_of_lt hlt) ((Nat.dvd_prime_two_le hz hd).mp hdvd)

private theorem notSeed11777 {a : ℕ} (hp : Nat.Prime 11777) (ha : 128 ∣ a) :
    ¬ 11777 ∣ 2^a+1 := by
  intro hd
  let : Fact (Nat.Prime 11777) := ⟨hp⟩
  have castMod (x y : ℕ) (h : x % 11777 = y % 11777) :
      (x : ZMod 11777) = (y : ZMod 11777) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
  have p0 : (2 : ZMod 11777)^23 = 3384 := by
    have h := castMod (2^23) 3384 (by decide)
    push_cast at h
    exact h
  have p1 : (3384 : ZMod 11777)^16 = 4201 := by
    have h := castMod (3384^16) 4201 (by decide)
    push_cast at h
    exact h
  have p2 : (4201 : ZMod 11777)^8 = 1 := by
    have h := castMod (4201^8) 1 (by decide)
    push_cast at h
    exact h
  have hbase : (2 : ZMod 11777)^(128*23 : ℕ) = 1 := by
    rw [show (128 : ℕ)*23 = (23*16)*8 by decide, pow_mul, pow_mul, p0, p1, p2]
  obtain ⟨m, rfl⟩ := ha
  have hx : ((2^(128 * m) + 1 : ℕ) : ZMod 11777) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hx
  have hneg : (2 : ZMod 11777) ^ (128 * m) = -1 := eq_neg_of_add_eq_zero_left hx
  have h1 : ((2 : ZMod 11777)^(128*m : ℕ))^23 = -1 := by
    rw [hneg]
    norm_num
  have h2 : ((2 : ZMod 11777)^(128*m : ℕ))^23 = 1 := by
    rw [← pow_mul, Nat.mul_right_comm, pow_mul, hbase, one_pow]
  have hnot : (-1 : ZMod 11777) ≠ 1 := by
    intro he
    have hzero : (2 : ZMod 11777) = 0 := by linear_combination -he
    exact (by decide : ¬ 11777 ∣ (2 : ℕ))
      ((ZMod.natCast_eq_zero_iff 2 11777).mp (by simpa using hzero))
  exact hnot (h1.symm.trans h2)

/-- A residue-two seed prime in the high dyadic part of the 223 family is at least 13313. -/
theorem seedUpperDyadic {a z : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (ha : 128 ∣ a) (hmod : z % 3 = 2) (hseed : z ∣ 2^a+1) :
    13313 ≤ z ∧ 512 ∣ z-1 := by
  have hdiv : 512 ∣ z-1 := by
    obtain ⟨m, rfl⟩ := ha
    exact seed_prime_dvd_sub_one (t := 7) hz hz2 (by decide) hseed
  refine ⟨?_, hdiv⟩
  by_contra! hsmall
  obtain ⟨j, hj⟩ := hdiv
  have hp := hz.two_le
  have hshape : z = 1536 * (j / 3) + 1025 := by omega
  generalize j / 3 = i at hshape
  have hi : i ≤ 7 := by omega
  subst z
  interval_cases i
  · exact primeNoSmallDivisor (d := 5) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 13) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 17) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 43) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 67) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 5) hz (by decide) (by decide) (by decide)
  · exact primeNoSmallDivisor (d := 7) hz (by decide) (by decide) (by decide)
  · exact notSeed11777 hz ha hseed

theorem dyadicCases {a : ℕ} (h16 : 16 ∣ a) (h32 : a % 64 ≠ 32) :
    a % 32 = 16 ∨ a % 128 = 64 ∨ 128 ∣ a := by
  omega

end Erdos1052Fermat223

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (core_setup big_notMem)
open Erdos1052Fermat223 (dyadicCases seedUpperDyadic)

theorem odd_mult {c m : ℕ} (hm : Odd m) : 2 ^ c + 1 ∣ 2 ^ (c * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ c) 1 hm
  rwa [one_pow, ← pow_mul] at h

theorem fermat_kernel {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hNb : ∀ z ∈ N, 2100 ≤ z) (h11 : 11 ∉ P) (m19 : 19 ∈ P) :
    (m % 32 = 16 → 65537 ∈ N) ∧ (m % 128 = 64 → 274177 ∈ N ∨ 137089 ∈ N) := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  constructor
  · intro hm
    by_contra hN
    have hd : 65537 ∣ 2 ^ m + 1 := by
      have e : m = 16 * (2 * (m / 32) + 1) := by omega
      have h := odd_mult (c := 16) (m := 2 * (m / 32) + 1) ⟨m / 32, rfl⟩
      rw [← e] at h
      have e2 : (2 : ℕ) ^ 16 + 1 = 65537 := by norm_num
      rwa [e2] at h
    have hp := S5 65537 (by norm_num) (by norm_num) hN hd
    exact h11 (S1 11 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) 65537 hp
      (by norm_num))
  · intro hm
    by_contra hN
    rw [not_or] at hN
    have hd : 274177 ∣ 2 ^ m + 1 := by
      have e : m = 64 * (2 * (m / 128) + 1) := by omega
      have h := odd_mult (c := 64) (m := 2 * (m / 128) + 1) ⟨m / 128, rfl⟩
      rw [← e] at h
      exact (by decide : 274177 ∣ 2 ^ 64 + 1).trans h
    have hp := S5 274177 (by norm_num) (by norm_num) hN.1 hd
    have hp2 := S1 137089 (by norm_num) (by norm_num) hN.2 274177 hp (by norm_num)
    have h5 := S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) 137089 hp2 19 m19
      (by norm_num) (by norm_num)
    omega

/-- The dyadic level with a forced Fermat prime 65537 in the kernel. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    padicValNat 2 n ≤ A

/-- The next dyadic level, with a forced repeated-prime alternative. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    padicValNat 2 n ≤ A

/-- Higher dyadic levels, with an explicit cutoff for a residue-two seed. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → 128 ∣ padicValNat 2 n →
    (∃ z ∈ S, 13313 ≤ z ∧ 512 ∣ z - 1 ∧ z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h32 h31 hlow h223
  by_cases hzero : padicValNat 2 n = 0
  · rw [hzero]
    exact Nat.zero_le _
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (Nat.pos_of_ne_zero hzero)
  obtain ⟨hNS, hNb, K, K', P, hP, hK, _, E, hmem⟩ := core_setup hn hS hsize hupper h2
  have h11 : 11 ∉ P := by
    intro hmem11
    have hdiv : 11 ∣ n := ((hmem 11).mp hmem11).2.2.1
    have helim := hlow 11 (by norm_num) hdiv (by norm_num)
    norm_num at helim
  have hm19 : 19 ∈ P := (hmem 19).mpr
    ⟨by norm_num, by norm_num, h19, big_notMem hNb (by norm_num)⟩
  obtain ⟨hf4, hf6⟩ := fermat_kernel hP hK E hNb h11 hm19
  rcases dyadicCases h16 h32 with hlowLevel | hmidLevel | hhighLevel
  · exact (hA n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h32 h31 hlow
      h223 hlowLevel (hf4 hlowLevel)).trans (le_max_left _ _)
  · exact (hB n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h32 h31 hlow
      h223 hmidLevel (hf6 hmidLevel)).trans ((le_max_left B C).trans (le_max_right _ _))
  · obtain ⟨z, hz, hseed, hmod⟩ := (hres S Finset.Subset.rfl hNS hupper).1
    have hzfacts := (hS z).mp hz
    obtain ⟨hzmin, hzmod⟩ := seedUpperDyadic hzfacts.1 hzfacts.2.1 hhighLevel hmod hseed
    exact (hC n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h32 h31 hlow
      h223 hhighLevel ⟨z, hz, hzmin, hzmod, hmod, hseed⟩).trans
      ((le_max_right B C).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3

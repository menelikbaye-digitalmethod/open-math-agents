import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2
-- Credit: @ReSparkOS
--
-- The step: 3 is the only repeated odd prime of the unitary perfect number n, its exponent is 7,
-- a = padicValNat 2 n is at least 262, a = 8 mod 16, a is no odd multiple of 424, and a avoids the classes
-- excluded by the parent files. Writing a = 8m with m odd, every prime factor k of m gives the class
-- a mod 16k = 8k, in which 2^(8k) + 1 divides 2^a + 1.
--
-- This reduction splits off three further classes, k = 59, 73 and 83 (a an odd multiple of 472, 584, 664).
-- Each is stated for EVERY exponent of 3, because the obstruction found for it does not use 3^7 + 1:
--   H1 (k = 59): 25342605037666235678081 | 2^472 + 1 forces 29 and 73 -> 37 -> 19; 5 divides 29 + 1 and 19 + 1.
--   H2 (k = 73): 32871186029052837857 | 2^584 + 1 forces 126923; 7 divides both successors.
--   H3 (k = 83): 3508428556083287152033 | 2^664 + 1 forces 12062621, and 257 forces 43; 11 divides 43 + 1
--               and 12062621 + 1.
-- The prime factors were found with ECM (GMP-ECM / PARI); each needs one Lucas certificate.
-- H4 is the remaining open core: the step with k = 59, 73, 83 added to its list of excluded classes.
-- Proving H1, H2, H3 and H4 proves the step (case split below).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 472 mod 944. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 944 = 472 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 584 mod 1168. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 1168 = 584 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 664 mod 1328. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 1328 = 664 → padicValNat 2 n ≤ A

/-- The remaining core: the parent step with the classes k = 59, 73, 83 excluded as well. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 → 262 ≤ padicValNat 2 n → padicValNat 2 n % 16 = 8 → (∀ d,10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) → padicValNat 2 n % 848 ≠ 424 → (∀ k ∈ ({37,41,43,47,67,71,79,89,97,103,107,113,131,163,173,179,191,193,211,223,227,229,233,239,257,263,271,277,317,331,353,383,397,409,419,443,449,463,479,487} ∪ {503,523,547,571,607,613,641,673,701,719,751,757,769,787,821,827,857,877,881,887,907,941,971,1013,1091,1151,1163,1193,1213,1223,1229,1237,1283,1289,1303,1319,1321,1427,1453,1471} ∪ {1483,1499,1511,1553,1559,1567,1571,1583,1621,1627,1657,1667,1693,1721,1733,1741,1759,1777,1787,1789,1831,1871,1873,1879,1907,1913,1933,1951,1993,2003,2063,2081,2089,2099,2129,2137,2207,2243,2269,2281} ∪ {2293,2297,2309,2311,2339,2347,2371,2381,2393,2399,2411,2417,2423,2459,2467,2473,2477,2531,2539,2549,2551,2591,2621,2677,2683,2687,2699,2719,2729,2741,2753,2777,2789,2791,2801,2819,2879,2909,2917,2969} ∪ {2999,3011,3023,3083,3109,3119,3127,3167,3181,3187,3203,3233,3251,3313,3323,3331,3359,3391,3413,3457,3461,3467,3469,3491,3517,3539,3541,3581,3583,3607,3617,3677,3691,3697,3721,3727,3779,3793,3797,3803} ∪ {3821,3833,3847,3881,3943,3947,3989,4027,4051,4073,4093,4133,4231,4241,4261,4273,4289,4349,4397,4409,4463,4481,4513,4591,4597,4621,4637,4639,4657,4679,4721,4723,4733,4799,4801,4831,4931,4937,4969,4973} ∪ {4987,4999,5023,5081,5099,5147,5167,5209,5233,5237,5261,5273,5309,5329,5333,5347,5351,5353,5387,5399,5407,5413,5507,5519,5563,5623,5651,5653} ∪ {59,73,83} : Finset ℕ), padicValNat 2 n % (16 * k) ≠ 8 * k) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h hiff he b262 b16 bd b848 hk => ?_⟩
  by_cases c1 : padicValNat 2 n % 944 = 472
  · exact (h1 n h hiff c1).trans ((le_max_left _ _).trans (le_max_left _ _))
  by_cases c2 : padicValNat 2 n % 1168 = 584
  · exact (h2 n h hiff c2).trans ((le_max_right _ _).trans (le_max_left _ _))
  by_cases c3 : padicValNat 2 n % 1328 = 664
  · exact (h3 n h hiff c3).trans ((le_max_left _ _).trans (le_max_right _ _))
  refine (h4 n h hiff he b262 b16 bd b848 (fun k hk' => ?_)).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  rcases Finset.mem_union.mp hk' with hold | hnew
  · exact hk k hold
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hnew
    rcases hnew with rfl | rfl | rfl <;> omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

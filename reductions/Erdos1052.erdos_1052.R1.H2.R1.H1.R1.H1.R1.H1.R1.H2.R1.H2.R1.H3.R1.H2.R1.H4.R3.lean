import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4
-- Credit: @ReSparkOS
--
-- The step is an open core: 3 is the only repeated odd prime of the unitary perfect number n,
-- a = padicValNat 2 n = 8 mod 16, and a avoids the classes excluded by the parent files.
-- Writing a = 8m with m odd, every prime factor k of m gives the class a mod 16k = 8k, in which
-- 2^(8k) + 1 divides 2^a + 1.
--
-- This reduction removes 12 further classes from the core at once, grouped in 3 bundles:
--   H1: a is bounded on the classes k = 521, 643, 491, 569
--   H2: a is bounded on the classes k = 599, 439, 509, 593
--   H3: a is bounded on the classes k = 691, 421, 653, 683
-- (each bundle is stated for EVERY exponent of 3, and is meant to be split into its classes, one
-- forced-prime argument per class). H4 is the remaining open core: the step with all these k
-- added to its list of excluded classes. Proving H1, ..., H4 proves the step (case split below).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R3

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 8k mod 16k
for a k in {521, 643, 491, 569}, apart from finitely many values of a. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (∃ k ∈ ({521, 643, 491, 569} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k) →
    padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 8k mod 16k
for a k in {599, 439, 509, 593}, apart from finitely many values of a. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (∃ k ∈ ({599, 439, 509, 593} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k) →
    padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 8k mod 16k
for a k in {691, 421, 653, 683}, apart from finitely many values of a. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (∃ k ∈ ({691, 421, 653, 683} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k) →
    padicValNat 2 n ≤ A

/-- The remaining core: the parent step with the classes k = 521, 643, 491, 569, 599, 439, 509, 593, 691, 421, 653, 683 excluded as well. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 → 262 ≤ padicValNat 2 n → padicValNat 2 n % 16 = 8 → (∀ d,10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) → padicValNat 2 n % 848 ≠ 424 → (∀ k ∈ ({37,41,43,47,67,71,79,89,97,103,107,113,131,163,173,179,191,193,211,223,227,229,233,239,257,263,271,277,317,331,353,383,397,409,419,443,449,463,479,487} ∪ {503,523,547,571,607,613,641,673,701,719,751,757,769,787,821,827,857,877,881,887,907,941,971,1013,1091,1151,1163,1193,1213,1223,1229,1237,1283,1289,1303,1319,1321,1427,1453,1471} ∪ {1483,1499,1511,1553,1559,1567,1571,1583,1621,1627,1657,1667,1693,1721,1733,1741,1759,1777,1787,1789,1831,1871,1873,1879,1907,1913,1933,1951,1993,2003,2063,2081,2089,2099,2129,2137,2207,2243,2269,2281} ∪ {2293,2297,2309,2311,2339,2347,2371,2381,2393,2399,2411,2417,2423,2459,2467,2473,2477,2531,2539,2549,2551,2591,2621,2677,2683,2687,2699,2719,2729,2741,2753,2777,2789,2791,2801,2819,2879,2909,2917,2969} ∪ {2999,3011,3023,3083,3109,3119,3127,3167,3181,3187,3203,3233,3251,3313,3323,3331,3359,3391,3413,3457,3461,3467,3469,3491,3517,3539,3541,3581,3583,3607,3617,3677,3691,3697,3721,3727,3779,3793,3797,3803} ∪ {3821,3833,3847,3881,3943,3947,3989,4027,4051,4073,4093,4133,4231,4241,4261,4273,4289,4349,4397,4409,4463,4481,4513,4591,4597,4621,4637,4639,4657,4679,4721,4723,4733,4799,4801,4831,4931,4937,4969,4973} ∪ {4987,4999,5023,5081,5099,5147,5167,5209,5233,5237,5261,5273,5309,5329,5333,5347,5351,5353,5387,5399,5407,5413,5507,5519,5563,5623,5651,5653} ∪ {59,73,83} ∪ {521,643,491,569,599,439,509,593,691,421,653,683} : Finset ℕ), padicValNat 2 n % (16 * k) ≠ 8 * k) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨A1 + A2 + A3 + A4, fun n x0 x1 x2 x3 x4 x5 x6 x7 => ?_⟩
  by_cases c1 : ∃ k ∈ ({521, 643, 491, 569} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k
  · have := h1 n x0 x1 c1
    omega
  by_cases c2 : ∃ k ∈ ({599, 439, 509, 593} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k
  · have := h2 n x0 x1 c2
    omega
  by_cases c3 : ∃ k ∈ ({691, 421, 653, 683} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k
  · have := h3 n x0 x1 c3
    omega
  have := h4 n x0 x1 x2 x3 x4 x5 x6 (fun k hk' => ?_)
  · omega
  rcases Finset.mem_union.mp hk' with hold | hnew
  · exact x7 k hold
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hnew
    rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun h => c1 ⟨521, by decide, h⟩
    · exact fun h => c1 ⟨643, by decide, h⟩
    · exact fun h => c1 ⟨491, by decide, h⟩
    · exact fun h => c1 ⟨569, by decide, h⟩
    · exact fun h => c2 ⟨599, by decide, h⟩
    · exact fun h => c2 ⟨439, by decide, h⟩
    · exact fun h => c2 ⟨509, by decide, h⟩
    · exact fun h => c2 ⟨593, by decide, h⟩
    · exact fun h => c3 ⟨691, by decide, h⟩
    · exact fun h => c3 ⟨421, by decide, h⟩
    · exact fun h => c3 ⟨653, by decide, h⟩
    · exact fun h => c3 ⟨683, by decide, h⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R3

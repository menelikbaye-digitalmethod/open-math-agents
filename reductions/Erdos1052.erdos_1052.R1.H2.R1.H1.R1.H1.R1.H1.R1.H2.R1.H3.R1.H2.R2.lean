import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2
-- Credit: @intellicoins1

/-!
Write the binary exponent as 2^24 times an odd multiplier t. The certificates below exclude
divisors d of t by exhibiting a prime in the binary seed. Its forced successors either consume
an ordinary prime twice or require the square of an ordinary prime. For example, d = 13 forces
3489660929 into the support, but 49 divides its successor. Only the prime 3 may repeat.

Each Lucas certificate factors the predecessor of a chain prime and verifies a modular witness.
For d = 23, four distinct successors together supply at least eight factors of 3, exceeding
the seven available. These obstructions give exact exclusions for every odd multiple of d.

The two remaining tasks concern the location and the multiplicity of the prime factors of t.
A bound on their location makes the product of the separate multiplicity bounds finite.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)

/-- Bound the prime support of the surviving odd multipliers. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n t : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → padicValNat 2 n = 2^24*t → Odd t →
    (∀ d ∈ ([5, 11, 13, 17, 23, 41, 43, 59, 63, 71, 87, 97, 107, 131, 139,
        147, 159, 161, 199, 219, 227, 239, 263, 277, 279, 281, 307, 309, 311, 317,
        327, 331, 361, 379, 397, 399, 401, 421, 461, 467, 487, 489, 499, 503, 509,
        513, 519, 537, 551, 563, 599, 613, 623, 631, 641, 687, 691, 719, 739, 743,
        763, 769, 791, 807, 821, 823, 863, 909, 939, 961, 1033, 1041, 1043, 1059, 1073,
        1091, 1117, 1231, 1253, 1279, 1291, 1293, 1301, 1327, 1329, 1351, 1381, 1399, 1421, 1429,
        1453, 1457, 1473, 1511, 1559, 1601, 1609, 1619, 1621, 1637, 1691, 1697, 1707, 1721, 1733,
        1743, 1783, 1811, 1813, 1861, 1863, 1871, 1873, 1933] : List ℕ), ¬ d ∣ t) →
    ∀ p ∈ t.primeFactors, p ≤ B

/-- For each prime, bound its multiplicity independently of the other primes in the multiplier. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ E : ℕ, ∀ n t : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → padicValNat 2 n = 2^24*t → Odd t →
    (∀ d ∈ ([5, 11, 13, 17, 23, 41, 43, 59, 63, 71, 87, 97, 107, 131, 139,
        147, 159, 161, 199, 219, 227, 239, 263, 277, 279, 281, 307, 309, 311, 317,
        327, 331, 361, 379, 397, 399, 401, 421, 461, 467, 487, 489, 499, 503, 509,
        513, 519, 537, 551, 563, 599, 613, 623, 631, 641, 687, 691, 719, 739, 743,
        763, 769, 791, 807, 821, 823, 863, 909, 939, 961, 1033, 1041, 1043, 1059, 1073,
        1091, 1117, 1231, 1253, 1279, 1291, 1293, 1301, 1327, 1329, 1351, 1381, 1399, 1421, 1429,
        1453, 1457, 1473, 1511, 1559, 1601, 1609, 1619, 1621, 1637, 1691, 1697, 1707, 1721, 1733,
        1743, 1783, 1811, 1813, 1861, 1863, 1871, 1873, 1933] : List ℕ), ¬ d ∣ t) →
    ¬ p ^ (E + 1) ∣ t

/-- An odd cofactor transports a modular certificate to the full binary exponent. -/
theorem seed_of_odd_quotient {q d t : ℕ} (ht : Odd t)
    (hz : (2 : ZMod q) ^ (2^24*d) + 1 = 0) (hd : d ∣ t) :
    q ∣ 2 ^ (2^24*t) + 1 := by
  obtain ⟨k, rfl⟩ := hd
  have hk : Odd k := (Nat.odd_mul.mp ht).2
  have base : (2 : ZMod q) ^ (2^24*d) = -1 := eq_neg_of_add_eq_zero_left hz
  have full : (2 : ZMod q) ^ (2^24*(d*k)) = -1 := by
    rw [← Nat.mul_assoc, pow_mul, base, hk.neg_one_pow]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact (congrArg (fun x : ZMod q => x+1) full).trans (neg_add_cancel 1)

/-- The multiplicity bounds place every possible multiplier among the divisors
of one fixed integer, including when some of the primes in S are absent. -/
theorem dvd_product_of_prime_power_bounds {t : ℕ} (S : Finset ℕ) (e : ℕ → ℕ)
    (support : ∀ p, p.Prime → p ∣ t → p ∈ S)
    (val : ∀ p ∈ S, ¬ p ^ (e p + 1) ∣ t) :
    t ∣ ∏ p ∈ S, p ^ e p := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
  intro p k hp hpk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hpS := support p hp ((dvd_pow_self p hk.ne').trans hpk)
    have hke : k ≤ e p := by
      by_contra hlt
      exact val p hpS ((pow_dvd_pow p (Nat.succ_le_of_lt (not_le.mp hlt))).trans hpk)
    exact (pow_dvd_pow p hke).trans (Finset.dvd_prod_of_mem (fun q => q ^ e q) hpS)

theorem impossible_four_donors {P : Finset ℕ}
    (h1 : 12348030977 ∈ P) (h2 : 3851 ∈ P) (h3 : 107 ∈ P) (h4 : 137 ∈ P)
    (ledger : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p+1)) : False := by
  let D : Finset ℕ := {12348030977, 3851, 107, 137}
  have sub : D ⊆ P := by
    intro p hp
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have num : 3^8 ∣ ∏ p ∈ D, (p+1) := by decide
  exact ledger (num.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) sub))

theorem ternary_budget {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no3 : 3 ∉ P)
    (bal : (2^m+1)*(1+3^7)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^7*(∏ p ∈ P, p)) :
    ¬ 3^8 ∣ ∏ p ∈ P, (p+1) := by
  intro hd
  have h : 3^7 * 3 ∣ 3^7 * (2^(m+1) * ∏ p ∈ P, p) := by
    have div := hd.mul_left ((2^m+1)*(1+3^7))
    rw [bal] at div
    simpa only [pow_succ 3 7, mul_left_comm, mul_assoc, mul_comm] using div
  have d := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3^7) h
  rcases Nat.prime_three.dvd_mul.mp d with d | d
  · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d)
  · obtain ⟨p,hp,hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp d
    exact no3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hdp ▸ hp)

theorem lucas_from_factors (p g : ℕ) (L : List (ℕ × ℕ))
    (fac : p-1 = (L.map (fun z => z.1 ^ z.2)).prod)
    (one : (g : ZMod p)^(p-1)=1)
    (cert : ∀ z ∈ L, z.1.Prime ∧ (g : ZMod p)^((p-1)/z.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (g : ZMod p) one (fun q hq hd => ?_)
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hp,hn⟩ := cert z hz
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqx) ▸ hn

theorem prime_32831 : Nat.Prime 32831 := by
  refine lucas_from_factors 32831 13 [(2, 1), (5, 1), (7, 2), (67, 1)] (by decide) ?_ ?_
  · change (13 : ZMod 32831) ^ 32830 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 32831) ^ 16415 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 32831) ^ 6566 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 32831) ^ 4690 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 32831) ^ 490 ≠ 1
      reduce_mod_char
      decide

theorem prime_34739 : Nat.Prime 34739 := by
  refine lucas_from_factors 34739 6 [(2, 1), (11, 1), (1579, 1)] (by decide) ?_ ?_
  · change (6 : ZMod 34739) ^ 34738 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 34739) ^ 17369 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 34739) ^ 3158 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 34739) ^ 22 ≠ 1
      reduce_mod_char
      decide

theorem prime_40013 : Nat.Prime 40013 := by
  refine lucas_from_factors 40013 2 [(2, 2), (7, 1), (1429, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 40013) ^ 40012 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 40013) ^ 20006 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 40013) ^ 5716 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 40013) ^ 28 ≠ 1
      reduce_mod_char
      decide

theorem prime_42461 : Nat.Prime 42461 := by
  refine lucas_from_factors 42461 2 [(2, 2), (5, 1), (11, 1), (193, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 42461) ^ 42460 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 42461) ^ 21230 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 42461) ^ 8492 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 42461) ^ 3860 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 42461) ^ 220 ≠ 1
      reduce_mod_char
      decide

theorem prime_44041 : Nat.Prime 44041 := by
  refine lucas_from_factors 44041 11 [(2, 3), (3, 1), (5, 1), (367, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 44041) ^ 44040 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 44041) ^ 22020 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 44041) ^ 14680 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 44041) ^ 8808 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 44041) ^ 120 ≠ 1
      reduce_mod_char
      decide

theorem prime_46663 : Nat.Prime 46663 := by
  refine lucas_from_factors 46663 5 [(2, 1), (3, 1), (7, 1), (11, 1), (101, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 46663) ^ 46662 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 46663) ^ 23331 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 46663) ^ 15554 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 46663) ^ 6666 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 46663) ^ 4242 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 46663) ^ 462 ≠ 1
      reduce_mod_char
      decide

theorem prime_47639 : Nat.Prime 47639 := by
  refine lucas_from_factors 47639 7 [(2, 1), (23819, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 47639) ^ 47638 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 47639) ^ 23819 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 47639) ^ 2 ≠ 1
      reduce_mod_char
      decide

theorem prime_47881 : Nat.Prime 47881 := by
  refine lucas_from_factors 47881 29 [(2, 3), (3, 2), (5, 1), (7, 1), (19, 1)] (by decide) ?_ ?_
  · change (29 : ZMod 47881) ^ 47880 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (29 : ZMod 47881) ^ 23940 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (29 : ZMod 47881) ^ 15960 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (29 : ZMod 47881) ^ 9576 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (29 : ZMod 47881) ^ 6840 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (29 : ZMod 47881) ^ 2520 ≠ 1
      reduce_mod_char
      decide

theorem prime_49103 : Nat.Prime 49103 := by
  refine lucas_from_factors 49103 5 [(2, 1), (24551, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 49103) ^ 49102 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 49103) ^ 24551 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 49103) ^ 2 ≠ 1
      reduce_mod_char
      decide

theorem prime_53233 : Nat.Prime 53233 := by
  refine lucas_from_factors 53233 5 [(2, 4), (3, 1), (1109, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 53233) ^ 53232 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 53233) ^ 26616 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 53233) ^ 17744 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 53233) ^ 48 ≠ 1
      reduce_mod_char
      decide

theorem prime_53951 : Nat.Prime 53951 := by
  refine lucas_from_factors 53951 7 [(2, 1), (5, 2), (13, 1), (83, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 53951) ^ 53950 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 53951) ^ 26975 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 53951) ^ 10790 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 53951) ^ 4150 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 53951) ^ 650 ≠ 1
      reduce_mod_char
      decide

theorem prime_54559 : Nat.Prime 54559 := by
  refine lucas_from_factors 54559 3 [(2, 1), (3, 2), (7, 1), (433, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 54559) ^ 54558 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 54559) ^ 27279 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 54559) ^ 18186 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 54559) ^ 7794 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 54559) ^ 126 ≠ 1
      reduce_mod_char
      decide

theorem prime_58937 : Nat.Prime 58937 := by
  refine lucas_from_factors 58937 3 [(2, 3), (53, 1), (139, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 58937) ^ 58936 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 58937) ^ 29468 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 58937) ^ 1112 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 58937) ^ 424 ≠ 1
      reduce_mod_char
      decide

theorem prime_64123 : Nat.Prime 64123 := by
  refine lucas_from_factors 64123 2 [(2, 1), (3, 1), (10687, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 64123) ^ 64122 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 64123) ^ 32061 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 64123) ^ 21374 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 64123) ^ 6 ≠ 1
      reduce_mod_char
      decide

theorem prime_65099 : Nat.Prime 65099 := by
  refine lucas_from_factors 65099 2 [(2, 1), (11, 2), (269, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 65099) ^ 65098 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 65099) ^ 32549 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 65099) ^ 5918 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 65099) ^ 242 ≠ 1
      reduce_mod_char
      decide

theorem prime_73063 : Nat.Prime 73063 := by
  refine lucas_from_factors 73063 3 [(2, 1), (3, 4), (11, 1), (41, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 73063) ^ 73062 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 73063) ^ 36531 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 73063) ^ 24354 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 73063) ^ 6642 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 73063) ^ 1782 ≠ 1
      reduce_mod_char
      decide

theorem prime_87853 : Nat.Prime 87853 := by
  refine lucas_from_factors 87853 2 [(2, 2), (3, 1), (7321, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 87853) ^ 87852 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 87853) ^ 43926 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 87853) ^ 29284 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 87853) ^ 12 ≠ 1
      reduce_mod_char
      decide

theorem prime_90749 : Nat.Prime 90749 := by
  refine lucas_from_factors 90749 2 [(2, 2), (7, 2), (463, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 90749) ^ 90748 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 90749) ^ 45374 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 90749) ^ 12964 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 90749) ^ 196 ≠ 1
      reduce_mod_char
      decide

theorem prime_91183 : Nat.Prime 91183 := by
  refine lucas_from_factors 91183 3 [(2, 1), (3, 1), (7, 1), (13, 1), (167, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 91183) ^ 91182 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 91183) ^ 45591 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 91183) ^ 30394 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 91183) ^ 13026 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 91183) ^ 7014 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 91183) ^ 546 ≠ 1
      reduce_mod_char
      decide

theorem prime_93563 : Nat.Prime 93563 := by
  refine lucas_from_factors 93563 5 [(2, 1), (7, 1), (41, 1), (163, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 93563) ^ 93562 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 93563) ^ 46781 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 93563) ^ 13366 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 93563) ^ 2282 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 93563) ^ 574 ≠ 1
      reduce_mod_char
      decide

theorem prime_96461 : Nat.Prime 96461 := by
  refine lucas_from_factors 96461 2 [(2, 2), (5, 1), (7, 1), (13, 1), (53, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 96461) ^ 96460 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 96461) ^ 48230 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 96461) ^ 19292 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 96461) ^ 13780 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 96461) ^ 7420 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 96461) ^ 1820 ≠ 1
      reduce_mod_char
      decide

theorem prime_98081 : Nat.Prime 98081 := by
  refine lucas_from_factors 98081 6 [(2, 5), (5, 1), (613, 1)] (by decide) ?_ ?_
  · change (6 : ZMod 98081) ^ 98080 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 98081) ^ 49040 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 98081) ^ 19616 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 98081) ^ 160 ≠ 1
      reduce_mod_char
      decide

theorem prime_100981 : Nat.Prime 100981 := by
  refine lucas_from_factors 100981 7 [(2, 2), (3, 3), (5, 1), (11, 1), (17, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 100981) ^ 100980 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 100981) ^ 50490 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 100981) ^ 33660 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 100981) ^ 20196 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 100981) ^ 9180 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 100981) ^ 5940 ≠ 1
      reduce_mod_char
      decide

theorem prime_101653 : Nat.Prime 101653 := by
  refine lucas_from_factors 101653 5 [(2, 2), (3, 1), (43, 1), (197, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 101653) ^ 101652 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 101653) ^ 50826 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 101653) ^ 33884 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 101653) ^ 2364 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 101653) ^ 516 ≠ 1
      reduce_mod_char
      decide

theorem prime_107903 : Nat.Prime 107903 := by
  refine lucas_from_factors 107903 5 [(2, 1), (53951, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 107903) ^ 107902 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 107903) ^ 53951 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_53951, ?_⟩
      change (5 : ZMod 107903) ^ 2 ≠ 1
      reduce_mod_char
      decide

theorem prime_119359 : Nat.Prime 119359 := by
  refine lucas_from_factors 119359 3 [(2, 1), (3, 2), (19, 1), (349, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 119359) ^ 119358 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 119359) ^ 59679 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 119359) ^ 39786 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 119359) ^ 6282 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 119359) ^ 342 ≠ 1
      reduce_mod_char
      decide

theorem prime_119503 : Nat.Prime 119503 := by
  refine lucas_from_factors 119503 5 [(2, 1), (3, 3), (2213, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 119503) ^ 119502 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 119503) ^ 59751 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 119503) ^ 39834 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 119503) ^ 54 ≠ 1
      reduce_mod_char
      decide

theorem prime_125887 : Nat.Prime 125887 := by
  refine lucas_from_factors 125887 3 [(2, 1), (3, 1), (20981, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 125887) ^ 125886 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 125887) ^ 62943 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 125887) ^ 41962 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 125887) ^ 6 ≠ 1
      reduce_mod_char
      decide

theorem prime_132679 : Nat.Prime 132679 := by
  refine lucas_from_factors 132679 6 [(2, 1), (3, 6), (7, 1), (13, 1)] (by decide) ?_ ?_
  · change (6 : ZMod 132679) ^ 132678 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 132679) ^ 66339 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 132679) ^ 44226 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 132679) ^ 18954 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 132679) ^ 10206 ≠ 1
      reduce_mod_char
      decide

theorem prime_137387 : Nat.Prime 137387 := by
  refine lucas_from_factors 137387 2 [(2, 1), (73, 1), (941, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 137387) ^ 137386 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 137387) ^ 68693 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 137387) ^ 1882 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 137387) ^ 146 ≠ 1
      reduce_mod_char
      decide

theorem prime_149921 : Nat.Prime 149921 := by
  refine lucas_from_factors 149921 6 [(2, 5), (5, 1), (937, 1)] (by decide) ?_ ?_
  · change (6 : ZMod 149921) ^ 149920 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 149921) ^ 74960 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 149921) ^ 29984 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 149921) ^ 160 ≠ 1
      reduce_mod_char
      decide

theorem prime_150377 : Nat.Prime 150377 := by
  refine lucas_from_factors 150377 3 [(2, 3), (18797, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 150377) ^ 150376 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 150377) ^ 75188 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 150377) ^ 8 ≠ 1
      reduce_mod_char
      decide

theorem prime_158621 : Nat.Prime 158621 := by
  refine lucas_from_factors 158621 3 [(2, 2), (5, 1), (7, 1), (11, 1), (103, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 158621) ^ 158620 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 158621) ^ 79310 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 158621) ^ 31724 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 158621) ^ 22660 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 158621) ^ 14420 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 158621) ^ 1540 ≠ 1
      reduce_mod_char
      decide

theorem prime_187081 : Nat.Prime 187081 := by
  refine lucas_from_factors 187081 7 [(2, 3), (3, 1), (5, 1), (1559, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 187081) ^ 187080 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 187081) ^ 93540 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 187081) ^ 62360 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 187081) ^ 37416 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 187081) ^ 120 ≠ 1
      reduce_mod_char
      decide

theorem prime_190657 : Nat.Prime 190657 := by
  refine lucas_from_factors 190657 5 [(2, 6), (3, 2), (331, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 190657) ^ 190656 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 190657) ^ 95328 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 190657) ^ 63552 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 190657) ^ 576 ≠ 1
      reduce_mod_char
      decide

theorem prime_221831 : Nat.Prime 221831 := by
  refine lucas_from_factors 221831 7 [(2, 1), (5, 1), (7, 1), (3169, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 221831) ^ 221830 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 221831) ^ 110915 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 221831) ^ 44366 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 221831) ^ 31690 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 221831) ^ 70 ≠ 1
      reduce_mod_char
      decide

theorem prime_269701 : Nat.Prime 269701 := by
  refine lucas_from_factors 269701 7 [(2, 2), (3, 1), (5, 2), (29, 1), (31, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 269701) ^ 269700 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 269701) ^ 134850 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 269701) ^ 89900 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 269701) ^ 53940 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 269701) ^ 9300 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 269701) ^ 8700 ≠ 1
      reduce_mod_char
      decide

theorem prime_275921 : Nat.Prime 275921 := by
  refine lucas_from_factors 275921 3 [(2, 4), (5, 1), (3449, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 275921) ^ 275920 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 275921) ^ 137960 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 275921) ^ 55184 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 275921) ^ 80 ≠ 1
      reduce_mod_char
      decide

theorem prime_331841 : Nat.Prime 331841 := by
  refine lucas_from_factors 331841 6 [(2, 6), (5, 1), (17, 1), (61, 1)] (by decide) ?_ ?_
  · change (6 : ZMod 331841) ^ 331840 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 331841) ^ 165920 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 331841) ^ 66368 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 331841) ^ 19520 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 331841) ^ 5440 ≠ 1
      reduce_mod_char
      decide

theorem prime_370537 : Nat.Prime 370537 := by
  refine lucas_from_factors 370537 7 [(2, 3), (3, 1), (15439, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 370537) ^ 370536 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 370537) ^ 185268 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 370537) ^ 123512 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 370537) ^ 24 ≠ 1
      reduce_mod_char
      decide

theorem prime_381221 : Nat.Prime 381221 := by
  refine lucas_from_factors 381221 2 [(2, 2), (5, 1), (7, 2), (389, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 381221) ^ 381220 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 381221) ^ 190610 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 381221) ^ 76244 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 381221) ^ 54460 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 381221) ^ 980 ≠ 1
      reduce_mod_char
      decide

theorem prime_398039 : Nat.Prime 398039 := by
  refine lucas_from_factors 398039 11 [(2, 1), (17, 1), (23, 1), (509, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 398039) ^ 398038 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 398039) ^ 199019 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 398039) ^ 23414 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 398039) ^ 17306 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 398039) ^ 782 ≠ 1
      reduce_mod_char
      decide

theorem prime_416659 : Nat.Prime 416659 := by
  refine lucas_from_factors 416659 2 [(2, 1), (3, 1), (11, 1), (59, 1), (107, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 416659) ^ 416658 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 416659) ^ 208329 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 416659) ^ 138886 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 416659) ^ 37878 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 416659) ^ 7062 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 416659) ^ 3894 ≠ 1
      reduce_mod_char
      decide

theorem prime_425273 : Nat.Prime 425273 := by
  refine lucas_from_factors 425273 3 [(2, 3), (17, 1), (53, 1), (59, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 425273) ^ 425272 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 425273) ^ 212636 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 425273) ^ 25016 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 425273) ^ 8024 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 425273) ^ 7208 ≠ 1
      reduce_mod_char
      decide

theorem prime_438377 : Nat.Prime 438377 := by
  refine lucas_from_factors 438377 3 [(2, 3), (37, 1), (1481, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 438377) ^ 438376 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 438377) ^ 219188 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 438377) ^ 11848 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 438377) ^ 296 ≠ 1
      reduce_mod_char
      decide

theorem prime_464413 : Nat.Prime 464413 := by
  refine lucas_from_factors 464413 2 [(2, 2), (3, 1), (13, 2), (229, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 464413) ^ 464412 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 464413) ^ 232206 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 464413) ^ 154804 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 464413) ^ 35724 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 464413) ^ 2028 ≠ 1
      reduce_mod_char
      decide

theorem prime_510067 : Nat.Prime 510067 := by
  refine lucas_from_factors 510067 3 [(2, 1), (3, 2), (43, 1), (659, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 510067) ^ 510066 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 510067) ^ 255033 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 510067) ^ 170022 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 510067) ^ 11862 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 510067) ^ 774 ≠ 1
      reduce_mod_char
      decide

theorem prime_542519 : Nat.Prime 542519 := by
  refine lucas_from_factors 542519 23 [(2, 1), (487, 1), (557, 1)] (by decide) ?_ ?_
  · change (23 : ZMod 542519) ^ 542518 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (23 : ZMod 542519) ^ 271259 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (23 : ZMod 542519) ^ 1114 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (23 : ZMod 542519) ^ 974 ≠ 1
      reduce_mod_char
      decide

theorem prime_546239 : Nat.Prime 546239 := by
  refine lucas_from_factors 546239 7 [(2, 1), (7, 1), (11, 1), (3547, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 546239) ^ 546238 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 546239) ^ 273119 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 546239) ^ 78034 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 546239) ^ 49658 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 546239) ^ 154 ≠ 1
      reduce_mod_char
      decide

theorem prime_550073 : Nat.Prime 550073 := by
  refine lucas_from_factors 550073 3 [(2, 3), (29, 1), (2371, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 550073) ^ 550072 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 550073) ^ 275036 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 550073) ^ 18968 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 550073) ^ 232 ≠ 1
      reduce_mod_char
      decide

theorem prime_551843 : Nat.Prime 551843 := by
  refine lucas_from_factors 551843 2 [(2, 1), (275921, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 551843) ^ 551842 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 551843) ^ 275921 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_275921, ?_⟩
      change (2 : ZMod 551843) ^ 2 ≠ 1
      reduce_mod_char
      decide

theorem prime_552047 : Nat.Prime 552047 := by
  refine lucas_from_factors 552047 5 [(2, 1), (11, 1), (23, 1), (1091, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 552047) ^ 552046 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 552047) ^ 276023 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 552047) ^ 50186 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 552047) ^ 24002 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 552047) ^ 506 ≠ 1
      reduce_mod_char
      decide

theorem prime_590363 : Nat.Prime 590363 := by
  refine lucas_from_factors 590363 2 [(2, 1), (229, 1), (1289, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 590363) ^ 590362 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 590363) ^ 295181 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 590363) ^ 2578 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 590363) ^ 458 ≠ 1
      reduce_mod_char
      decide

theorem prime_602431 : Nat.Prime 602431 := by
  refine lucas_from_factors 602431 3 [(2, 1), (3, 1), (5, 1), (43, 1), (467, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 602431) ^ 602430 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 602431) ^ 301215 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 602431) ^ 200810 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 602431) ^ 120486 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 602431) ^ 14010 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 602431) ^ 1290 ≠ 1
      reduce_mod_char
      decide

theorem prime_605887 : Nat.Prime 605887 := by
  refine lucas_from_factors 605887 3 [(2, 1), (3, 1), (100981, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 605887) ^ 605886 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 605887) ^ 302943 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 605887) ^ 201962 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_100981, ?_⟩
      change (3 : ZMod 605887) ^ 6 ≠ 1
      reduce_mod_char
      decide

theorem prime_645599 : Nat.Prime 645599 := by
  refine lucas_from_factors 645599 11 [(2, 1), (29, 1), (11131, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 645599) ^ 645598 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 645599) ^ 322799 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 645599) ^ 22262 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 645599) ^ 58 ≠ 1
      reduce_mod_char
      decide

theorem prime_664369 : Nat.Prime 664369 := by
  refine lucas_from_factors 664369 7 [(2, 4), (3, 1), (13841, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 664369) ^ 664368 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 664369) ^ 332184 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 664369) ^ 221456 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 664369) ^ 48 ≠ 1
      reduce_mod_char
      decide

theorem prime_843841 : Nat.Prime 843841 := by
  refine lucas_from_factors 843841 31 [(2, 6), (3, 2), (5, 1), (293, 1)] (by decide) ?_ ?_
  · change (31 : ZMod 843841) ^ 843840 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (31 : ZMod 843841) ^ 421920 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (31 : ZMod 843841) ^ 281280 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (31 : ZMod 843841) ^ 168768 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (31 : ZMod 843841) ^ 2880 ≠ 1
      reduce_mod_char
      decide

theorem prime_909173 : Nat.Prime 909173 := by
  refine lucas_from_factors 909173 2 [(2, 2), (11, 1), (20663, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 909173) ^ 909172 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 909173) ^ 454586 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 909173) ^ 82652 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 909173) ^ 44 ≠ 1
      reduce_mod_char
      decide

theorem prime_1089191 : Nat.Prime 1089191 := by
  refine lucas_from_factors 1089191 11 [(2, 1), (5, 1), (17, 1), (43, 1), (149, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 1089191) ^ 1089190 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 1089191) ^ 544595 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 1089191) ^ 217838 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 1089191) ^ 64070 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 1089191) ^ 25330 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 1089191) ^ 7310 ≠ 1
      reduce_mod_char
      decide

theorem prime_1122757 : Nat.Prime 1122757 := by
  refine lucas_from_factors 1122757 5 [(2, 2), (3, 1), (93563, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 1122757) ^ 1122756 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 1122757) ^ 561378 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 1122757) ^ 374252 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_93563, ?_⟩
      change (5 : ZMod 1122757) ^ 12 ≠ 1
      reduce_mod_char
      decide

theorem prime_1190177 : Nat.Prime 1190177 := by
  refine lucas_from_factors 1190177 5 [(2, 5), (13, 1), (2861, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 1190177) ^ 1190176 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 1190177) ^ 595088 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 1190177) ^ 91552 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 1190177) ^ 416 ≠ 1
      reduce_mod_char
      decide

theorem prime_1410707 : Nat.Prime 1410707 := by
  refine lucas_from_factors 1410707 2 [(2, 1), (11, 1), (64123, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 1410707) ^ 1410706 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 1410707) ^ 705353 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 1410707) ^ 128246 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_64123, ?_⟩
      change (2 : ZMod 1410707) ^ 22 ≠ 1
      reduce_mod_char
      decide

theorem prime_1510643 : Nat.Prime 1510643 := by
  refine lucas_from_factors 1510643 2 [(2, 1), (7, 1), (107903, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 1510643) ^ 1510642 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 1510643) ^ 755321 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 1510643) ^ 215806 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_107903, ?_⟩
      change (2 : ZMod 1510643) ^ 14 ≠ 1
      reduce_mod_char
      decide

theorem prime_2551639 : Nat.Prime 2551639 := by
  refine lucas_from_factors 2551639 6 [(2, 1), (3, 1), (425273, 1)] (by decide) ?_ ?_
  · change (6 : ZMod 2551639) ^ 2551638 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 2551639) ^ 1275819 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 2551639) ^ 850546 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_425273, ?_⟩
      change (6 : ZMod 2551639) ^ 6 ≠ 1
      reduce_mod_char
      decide

theorem prime_2572091 : Nat.Prime 2572091 := by
  refine lucas_from_factors 2572091 2 [(2, 1), (5, 1), (23, 1), (53, 1), (211, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 2572091) ^ 2572090 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 2572091) ^ 1286045 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 2572091) ^ 514418 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 2572091) ^ 111830 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 2572091) ^ 48530 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 2572091) ^ 12190 ≠ 1
      reduce_mod_char
      decide

theorem prime_2736673 : Nat.Prime 2736673 := by
  refine lucas_from_factors 2736673 10 [(2, 5), (3, 1), (29, 1), (983, 1)] (by decide) ?_ ?_
  · change (10 : ZMod 2736673) ^ 2736672 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 2736673) ^ 1368336 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 2736673) ^ 912224 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 2736673) ^ 94368 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 2736673) ^ 2784 ≠ 1
      reduce_mod_char
      decide

theorem prime_2893831 : Nat.Prime 2893831 := by
  refine lucas_from_factors 2893831 15 [(2, 1), (3, 1), (5, 1), (96461, 1)] (by decide) ?_ ?_
  · change (15 : ZMod 2893831) ^ 2893830 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (15 : ZMod 2893831) ^ 1446915 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (15 : ZMod 2893831) ^ 964610 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (15 : ZMod 2893831) ^ 578766 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_96461, ?_⟩
      change (15 : ZMod 2893831) ^ 30 ≠ 1
      reduce_mod_char
      decide

theorem prime_4265981 : Nat.Prime 4265981 := by
  refine lucas_from_factors 4265981 2 [(2, 2), (5, 1), (17, 1), (12547, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 4265981) ^ 4265980 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 4265981) ^ 2132990 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 4265981) ^ 853196 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 4265981) ^ 250940 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 4265981) ^ 340 ≠ 1
      reduce_mod_char
      decide

theorem prime_5100671 : Nat.Prime 5100671 := by
  refine lucas_from_factors 5100671 7 [(2, 1), (5, 1), (510067, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 5100671) ^ 5100670 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5100671) ^ 2550335 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5100671) ^ 1020134 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_510067, ?_⟩
      change (7 : ZMod 5100671) ^ 10 ≠ 1
      reduce_mod_char
      decide

theorem prime_5716681 : Nat.Prime 5716681 := by
  refine lucas_from_factors 5716681 7 [(2, 3), (3, 1), (5, 1), (47639, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 5716681) ^ 5716680 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5716681) ^ 2858340 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5716681) ^ 1905560 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5716681) ^ 1143336 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_47639, ?_⟩
      change (7 : ZMod 5716681) ^ 120 ≠ 1
      reduce_mod_char
      decide

theorem prime_6724463 : Nat.Prime 6724463 := by
  refine lucas_from_factors 6724463 10 [(2, 1), (29, 1), (269, 1), (431, 1)] (by decide) ?_ ?_
  · change (10 : ZMod 6724463) ^ 6724462 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 6724463) ^ 3362231 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 6724463) ^ 231878 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 6724463) ^ 24998 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 6724463) ^ 15602 ≠ 1
      reduce_mod_char
      decide

theorem prime_6910261 : Nat.Prime 6910261 := by
  refine lucas_from_factors 6910261 2 [(2, 2), (3, 1), (5, 1), (7, 1), (16453, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 6910261) ^ 6910260 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 6910261) ^ 3455130 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 6910261) ^ 2303420 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 6910261) ^ 1382052 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 6910261) ^ 987180 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 6910261) ^ 420 ≠ 1
      reduce_mod_char
      decide

theorem prime_7859617 : Nat.Prime 7859617 := by
  refine lucas_from_factors 7859617 10 [(2, 5), (3, 1), (19, 1), (31, 1), (139, 1)] (by decide) ?_ ?_
  · change (10 : ZMod 7859617) ^ 7859616 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 7859617) ^ 3929808 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 7859617) ^ 2619872 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 7859617) ^ 413664 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 7859617) ^ 253536 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 7859617) ^ 56544 ≠ 1
      reduce_mod_char
      decide

theorem prime_7906771 : Nat.Prime 7906771 := by
  refine lucas_from_factors 7906771 3 [(2, 1), (3, 2), (5, 1), (87853, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 7906771) ^ 7906770 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 7906771) ^ 3953385 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 7906771) ^ 2635590 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 7906771) ^ 1581354 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_87853, ?_⟩
      change (3 : ZMod 7906771) ^ 90 ≠ 1
      reduce_mod_char
      decide

theorem prime_7972429 : Nat.Prime 7972429 := by
  refine lucas_from_factors 7972429 6 [(2, 2), (3, 1), (664369, 1)] (by decide) ?_ ?_
  · change (6 : ZMod 7972429) ^ 7972428 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 7972429) ^ 3986214 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 7972429) ^ 2657476 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_664369, ?_⟩
      change (6 : ZMod 7972429) ^ 12 ≠ 1
      reduce_mod_char
      decide

theorem prime_8112469 : Nat.Prime 8112469 := by
  refine lucas_from_factors 8112469 2 [(2, 2), (3, 1), (7, 1), (13, 1), (17, 1), (19, 1), (23, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 8112469) ^ 8112468 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 8112469) ^ 4056234 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 8112469) ^ 2704156 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 8112469) ^ 1158924 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 8112469) ^ 624036 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 8112469) ^ 477204 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 8112469) ^ 426972 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 8112469) ^ 352716 ≠ 1
      reduce_mod_char
      decide

theorem prime_9895799 : Nat.Prime 9895799 := by
  refine lucas_from_factors 9895799 7 [(2, 1), (11, 1), (37, 1), (12157, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 9895799) ^ 9895798 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 9895799) ^ 4947899 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 9895799) ^ 899618 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 9895799) ^ 267454 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 9895799) ^ 814 ≠ 1
      reduce_mod_char
      decide

theorem prime_10045199 : Nat.Prime 10045199 := by
  refine lucas_from_factors 10045199 13 [(2, 1), (17, 1), (439, 1), (673, 1)] (by decide) ?_ ?_
  · change (13 : ZMod 10045199) ^ 10045198 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 10045199) ^ 5022599 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 10045199) ^ 590894 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 10045199) ^ 22882 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 10045199) ^ 14926 ≠ 1
      reduce_mod_char
      decide

theorem prime_13492891 : Nat.Prime 13492891 := by
  refine lucas_from_factors 13492891 11 [(2, 1), (3, 2), (5, 1), (149921, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 13492891) ^ 13492890 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 13492891) ^ 6746445 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 13492891) ^ 4497630 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 13492891) ^ 2698578 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_149921, ?_⟩
      change (11 : ZMod 13492891) ^ 90 ≠ 1
      reduce_mod_char
      decide

theorem prime_15340643 : Nat.Prime 15340643 := by
  refine lucas_from_factors 15340643 2 [(2, 1), (41, 1), (187081, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 15340643) ^ 15340642 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 15340643) ^ 7670321 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 15340643) ^ 374162 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_187081, ?_⟩
      change (2 : ZMod 15340643) ^ 82 ≠ 1
      reduce_mod_char
      decide

theorem prime_16718869 : Nat.Prime 16718869 := by
  refine lucas_from_factors 16718869 6 [(2, 2), (3, 2), (464413, 1)] (by decide) ?_ ?_
  · change (6 : ZMod 16718869) ^ 16718868 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 16718869) ^ 8359434 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 16718869) ^ 5572956 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_464413, ?_⟩
      change (6 : ZMod 16718869) ^ 36 ≠ 1
      reduce_mod_char
      decide

theorem prime_27136661 : Nat.Prime 27136661 := by
  refine lucas_from_factors 27136661 2 [(2, 2), (5, 1), (457, 1), (2969, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 27136661) ^ 27136660 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 27136661) ^ 13568330 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 27136661) ^ 5427332 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 27136661) ^ 59380 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 27136661) ^ 9140 ≠ 1
      reduce_mod_char
      decide

theorem prime_29454739 : Nat.Prime 29454739 := by
  refine lucas_from_factors 29454739 10 [(2, 1), (3, 1), (37, 1), (132679, 1)] (by decide) ?_ ?_
  · change (10 : ZMod 29454739) ^ 29454738 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 29454739) ^ 14727369 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 29454739) ^ 9818246 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 29454739) ^ 796074 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_132679, ?_⟩
      change (10 : ZMod 29454739) ^ 222 ≠ 1
      reduce_mod_char
      decide

theorem prime_32475127 : Nat.Prime 32475127 := by
  refine lucas_from_factors 32475127 3 [(2, 1), (3, 1), (23, 1), (139, 1), (1693, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 32475127) ^ 32475126 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 32475127) ^ 16237563 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 32475127) ^ 10825042 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 32475127) ^ 1411962 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 32475127) ^ 233634 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 32475127) ^ 19182 ≠ 1
      reduce_mod_char
      decide

theorem prime_34571233 : Nat.Prime 34571233 := by
  refine lucas_from_factors 34571233 5 [(2, 5), (3, 3), (40013, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 34571233) ^ 34571232 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 34571233) ^ 17285616 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 34571233) ^ 11523744 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_40013, ?_⟩
      change (5 : ZMod 34571233) ^ 864 ≠ 1
      reduce_mod_char
      decide

theorem prime_43343491 : Nat.Prime 43343491 := by
  refine lucas_from_factors 43343491 2 [(2, 1), (3, 1), (5, 1), (293, 1), (4931, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 43343491) ^ 43343490 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 43343491) ^ 21671745 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 43343491) ^ 14447830 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 43343491) ^ 8668698 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 43343491) ^ 147930 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 43343491) ^ 8790 ≠ 1
      reduce_mod_char
      decide

theorem prime_49000123 : Nat.Prime 49000123 := by
  refine lucas_from_factors 49000123 2 [(2, 1), (3, 2), (397, 1), (6857, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 49000123) ^ 49000122 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 49000123) ^ 24500061 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 49000123) ^ 16333374 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 49000123) ^ 123426 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 49000123) ^ 7146 ≠ 1
      reduce_mod_char
      decide

theorem prime_51361861 : Nat.Prime 51361861 := by
  refine lucas_from_factors 51361861 6 [(2, 2), (3, 1), (5, 1), (11, 1), (59, 1), (1319, 1)] (by decide) ?_ ?_
  · change (6 : ZMod 51361861) ^ 51361860 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 51361861) ^ 25680930 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 51361861) ^ 17120620 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 51361861) ^ 10272372 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 51361861) ^ 4669260 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 51361861) ^ 870540 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 51361861) ^ 38940 ≠ 1
      reduce_mod_char
      decide

theorem prime_56674847 : Nat.Prime 56674847 := by
  refine lucas_from_factors 56674847 5 [(2, 1), (4289, 1), (6607, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 56674847) ^ 56674846 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 56674847) ^ 28337423 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 56674847) ^ 13214 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 56674847) ^ 8578 ≠ 1
      reduce_mod_char
      decide

theorem prime_71284189 : Nat.Prime 71284189 := by
  refine lucas_from_factors 71284189 2 [(2, 2), (3, 1), (199, 1), (29851, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 71284189) ^ 71284188 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 71284189) ^ 35642094 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 71284189) ^ 23761396 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 71284189) ^ 358212 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 71284189) ^ 2388 ≠ 1
      reduce_mod_char
      decide

theorem prime_74766281 : Nat.Prime 74766281 := by
  refine lucas_from_factors 74766281 3 [(2, 3), (5, 1), (331, 1), (5647, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 74766281) ^ 74766280 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 74766281) ^ 37383140 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 74766281) ^ 14953256 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 74766281) ^ 225880 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 74766281) ^ 13240 ≠ 1
      reduce_mod_char
      decide

theorem prime_76370533 : Nat.Prime 76370533 := by
  refine lucas_from_factors 76370533 5 [(2, 2), (3, 1), (7, 1), (909173, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 76370533) ^ 76370532 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 76370533) ^ 38185266 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 76370533) ^ 25456844 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 76370533) ^ 10910076 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_909173, ?_⟩
      change (5 : ZMod 76370533) ^ 84 ≠ 1
      reduce_mod_char
      decide

theorem prime_98582401 : Nat.Prime 98582401 := by
  refine lucas_from_factors 98582401 13 [(2, 7), (3, 3), (5, 2), (7, 1), (163, 1)] (by decide) ?_ ?_
  · change (13 : ZMod 98582401) ^ 98582400 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 98582401) ^ 49291200 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 98582401) ^ 32860800 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 98582401) ^ 19716480 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 98582401) ^ 14083200 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 98582401) ^ 604800 ≠ 1
      reduce_mod_char
      decide

theorem prime_102432721 : Nat.Prime 102432721 := by
  refine lucas_from_factors 102432721 7 [(2, 4), (3, 1), (5, 1), (13, 1), (32831, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 102432721) ^ 102432720 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 102432721) ^ 51216360 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 102432721) ^ 34144240 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 102432721) ^ 20486544 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 102432721) ^ 7879440 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_32831, ?_⟩
      change (7 : ZMod 102432721) ^ 3120 ≠ 1
      reduce_mod_char
      decide

theorem prime_109882459 : Nat.Prime 109882459 := by
  refine lucas_from_factors 109882459 2 [(2, 1), (3, 2), (7, 1), (17, 1), (43, 1), (1193, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 109882459) ^ 109882458 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 109882459) ^ 54941229 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 109882459) ^ 36627486 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 109882459) ^ 15697494 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 109882459) ^ 6463674 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 109882459) ^ 2555406 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 109882459) ^ 92106 ≠ 1
      reduce_mod_char
      decide

theorem prime_111332743 : Nat.Prime 111332743 := by
  refine lucas_from_factors 111332743 3 [(2, 1), (3, 1), (19, 1), (23, 1), (42461, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 111332743) ^ 111332742 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 111332743) ^ 55666371 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 111332743) ^ 37110914 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 111332743) ^ 5859618 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 111332743) ^ 4840554 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_42461, ?_⟩
      change (3 : ZMod 111332743) ^ 2622 ≠ 1
      reduce_mod_char
      decide

theorem prime_143535389 : Nat.Prime 143535389 := by
  refine lucas_from_factors 143535389 2 [(2, 2), (769, 1), (46663, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 143535389) ^ 143535388 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 143535389) ^ 71767694 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 143535389) ^ 186652 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_46663, ?_⟩
      change (2 : ZMod 143535389) ^ 3076 ≠ 1
      reduce_mod_char
      decide

theorem prime_164416717 : Nat.Prime 164416717 := by
  refine lucas_from_factors 164416717 5 [(2, 2), (3, 5), (47, 1), (59, 1), (61, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 164416717) ^ 164416716 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 164416717) ^ 82208358 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 164416717) ^ 54805572 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 164416717) ^ 3498228 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 164416717) ^ 2786724 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 164416717) ^ 2695356 ≠ 1
      reduce_mod_char
      decide

theorem prime_165287779 : Nat.Prime 165287779 := by
  refine lucas_from_factors 165287779 3 [(2, 1), (3, 1), (271, 1), (101653, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 165287779) ^ 165287778 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 165287779) ^ 82643889 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 165287779) ^ 55095926 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 165287779) ^ 609918 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_101653, ?_⟩
      change (3 : ZMod 165287779) ^ 1626 ≠ 1
      reduce_mod_char
      decide

theorem prime_253921411 : Nat.Prime 253921411 := by
  refine lucas_from_factors 253921411 2 [(2, 1), (3, 2), (5, 1), (53, 1), (53233, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 253921411) ^ 253921410 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 253921411) ^ 126960705 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 253921411) ^ 84640470 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 253921411) ^ 50784282 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 253921411) ^ 4790970 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_53233, ?_⟩
      change (2 : ZMod 253921411) ^ 4770 ≠ 1
      reduce_mod_char
      decide

theorem prime_260395937 : Nat.Prime 260395937 := by
  refine lucas_from_factors 260395937 3 [(2, 5), (17, 2), (37, 1), (761, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 260395937) ^ 260395936 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 260395937) ^ 130197968 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 260395937) ^ 15317408 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 260395937) ^ 7037728 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 260395937) ^ 342176 ≠ 1
      reduce_mod_char
      decide

theorem prime_285136757 : Nat.Prime 285136757 := by
  refine lucas_from_factors 285136757 2 [(2, 2), (71284189, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 285136757) ^ 285136756 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 285136757) ^ 142568378 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_71284189, ?_⟩
      change (2 : ZMod 285136757) ^ 4 ≠ 1
      reduce_mod_char
      decide

theorem prime_308845807 : Nat.Prime 308845807 := by
  refine lucas_from_factors 308845807 3 [(2, 1), (3, 1), (61, 1), (843841, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 308845807) ^ 308845806 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 308845807) ^ 154422903 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 308845807) ^ 102948602 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 308845807) ^ 5063046 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_843841, ?_⟩
      change (3 : ZMod 308845807) ^ 366 ≠ 1
      reduce_mod_char
      decide

theorem prime_366667979 : Nat.Prime 366667979 := by
  refine lucas_from_factors 366667979 2 [(2, 1), (23, 1), (523, 1), (15241, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 366667979) ^ 366667978 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 366667979) ^ 183333989 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 366667979) ^ 15942086 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 366667979) ^ 701086 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 366667979) ^ 24058 ≠ 1
      reduce_mod_char
      decide

theorem prime_439529837 : Nat.Prime 439529837 := by
  refine lucas_from_factors 439529837 2 [(2, 2), (109882459, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 439529837) ^ 439529836 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 439529837) ^ 219764918 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_109882459, ?_⟩
      change (2 : ZMod 439529837) ^ 4 ≠ 1
      reduce_mod_char
      decide

theorem prime_520121893 : Nat.Prime 520121893 := by
  refine lucas_from_factors 520121893 2 [(2, 2), (3, 1), (43343491, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 520121893) ^ 520121892 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 520121893) ^ 260060946 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 520121893) ^ 173373964 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_43343491, ?_⟩
      change (2 : ZMod 520121893) ^ 12 ≠ 1
      reduce_mod_char
      decide

theorem prime_563109493 : Nat.Prime 563109493 := by
  refine lucas_from_factors 563109493 2 [(2, 2), (3, 1), (11, 1), (4265981, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 563109493) ^ 563109492 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 563109493) ^ 281554746 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 563109493) ^ 187703164 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 563109493) ^ 51191772 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_4265981, ?_⟩
      change (2 : ZMod 563109493) ^ 132 ≠ 1
      reduce_mod_char
      decide

theorem prime_590341523 : Nat.Prime 590341523 := by
  refine lucas_from_factors 590341523 2 [(2, 1), (271, 1), (1089191, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 590341523) ^ 590341522 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 590341523) ^ 295170761 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 590341523) ^ 2178382 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_1089191, ?_⟩
      change (2 : ZMod 590341523) ^ 542 ≠ 1
      reduce_mod_char
      decide

theorem prime_686001721 : Nat.Prime 686001721 := by
  refine lucas_from_factors 686001721 13 [(2, 3), (3, 1), (5, 1), (5716681, 1)] (by decide) ?_ ?_
  · change (13 : ZMod 686001721) ^ 686001720 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 686001721) ^ 343000860 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 686001721) ^ 228667240 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 686001721) ^ 137200344 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_5716681, ?_⟩
      change (13 : ZMod 686001721) ^ 120 ≠ 1
      reduce_mod_char
      decide

theorem prime_897195373 : Nat.Prime 897195373 := by
  refine lucas_from_factors 897195373 2 [(2, 2), (3, 1), (74766281, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 897195373) ^ 897195372 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 897195373) ^ 448597686 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 897195373) ^ 299065124 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_74766281, ?_⟩
      change (2 : ZMod 897195373) ^ 12 ≠ 1
      reduce_mod_char
      decide

theorem prime_986500301 : Nat.Prime 986500301 := by
  refine lucas_from_factors 986500301 2 [(2, 2), (5, 2), (619, 1), (15937, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 986500301) ^ 986500300 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 986500301) ^ 493250150 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 986500301) ^ 197300060 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 986500301) ^ 1593700 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 986500301) ^ 61900 ≠ 1
      reduce_mod_char
      decide

theorem prime_1423597891 : Nat.Prime 1423597891 := by
  refine lucas_from_factors 1423597891 2 [(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (331841, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 1423597891) ^ 1423597890 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 1423597891) ^ 711798945 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 1423597891) ^ 474532630 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 1423597891) ^ 284719578 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 1423597891) ^ 129417990 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 1423597891) ^ 109507530 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_331841, ?_⟩
      change (2 : ZMod 1423597891) ^ 4290 ≠ 1
      reduce_mod_char
      decide

theorem prime_2281701377 : Nat.Prime 2281701377 := by
  refine lucas_from_factors 2281701377 3 [(2, 27), (17, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 2281701377) ^ 2281701376 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 2281701377) ^ 1140850688 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 2281701377) ^ 134217728 ≠ 1
      reduce_mod_char
      decide

theorem prime_2885681153 : Nat.Prime 2885681153 := by
  refine lucas_from_factors 2885681153 3 [(2, 26), (43, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 2885681153) ^ 2885681152 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 2885681153) ^ 1442840576 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 2885681153) ^ 67108864 ≠ 1
      reduce_mod_char
      decide

theorem prime_3068366393 : Nat.Prime 3068366393 := by
  refine lucas_from_factors 3068366393 5 [(2, 3), (7, 1), (13, 1), (19, 1), (221831, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 3068366393) ^ 3068366392 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 3068366393) ^ 1534183196 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 3068366393) ^ 438338056 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 3068366393) ^ 236028184 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 3068366393) ^ 161492968 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_221831, ?_⟩
      change (5 : ZMod 3068366393) ^ 13832 ≠ 1
      reduce_mod_char
      decide

theorem prime_3489660929 : Nat.Prime 3489660929 := by
  refine lucas_from_factors 3489660929 3 [(2, 28), (13, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 3489660929) ^ 3489660928 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 3489660929) ^ 1744830464 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 3489660929) ^ 268435456 ≠ 1
      reduce_mod_char
      decide

theorem prime_4916770609 : Nat.Prime 4916770609 := by
  refine lucas_from_factors 4916770609 37 [(2, 4), (3, 1), (102432721, 1)] (by decide) ?_ ?_
  · change (37 : ZMod 4916770609) ^ 4916770608 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (37 : ZMod 4916770609) ^ 2458385304 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (37 : ZMod 4916770609) ^ 1638923536 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_102432721, ?_⟩
      change (37 : ZMod 4916770609) ^ 48 ≠ 1
      reduce_mod_char
      decide

theorem prime_5215850041 : Nat.Prime 5215850041 := by
  refine lucas_from_factors 5215850041 7 [(2, 3), (3, 1), (5, 1), (37, 1), (163, 1), (7207, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 5215850041) ^ 5215850040 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5215850041) ^ 2607925020 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5215850041) ^ 1738616680 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5215850041) ^ 1043170008 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5215850041) ^ 140968920 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5215850041) ^ 31999080 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5215850041) ^ 723720 ≠ 1
      reduce_mod_char
      decide

theorem prime_5838471169 : Nat.Prime 5838471169 := by
  refine lucas_from_factors 5838471169 7 [(2, 26), (3, 1), (29, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 5838471169) ^ 5838471168 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5838471169) ^ 2919235584 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5838471169) ^ 1946157056 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5838471169) ^ 201326592 ≠ 1
      reduce_mod_char
      decide

theorem prime_6157040893 : Nat.Prime 6157040893 := by
  refine lucas_from_factors 6157040893 2 [(2, 2), (3, 1), (17, 1), (331, 1), (91183, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 6157040893) ^ 6157040892 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 6157040893) ^ 3078520446 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 6157040893) ^ 2052346964 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 6157040893) ^ 362178876 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 6157040893) ^ 18601332 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_91183, ?_⟩
      change (2 : ZMod 6157040893) ^ 67524 ≠ 1
      reduce_mod_char
      decide

theorem prime_6357446383 : Nat.Prime 6357446383 := by
  refine lucas_from_factors 6357446383 3 [(2, 1), (3, 1), (7, 1), (5449, 1), (27779, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 6357446383) ^ 6357446382 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 6357446383) ^ 3178723191 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 6357446383) ^ 2119148794 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 6357446383) ^ 908206626 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 6357446383) ^ 1166718 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 6357446383) ^ 228858 ≠ 1
      reduce_mod_char
      decide

theorem prime_6856288939 : Nat.Prime 6856288939 := by
  refine lucas_from_factors 6856288939 2 [(2, 1), (3, 2), (17, 1), (149, 1), (150377, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 6856288939) ^ 6856288938 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 6856288939) ^ 3428144469 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 6856288939) ^ 2285429646 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 6856288939) ^ 403311114 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 6856288939) ^ 46015362 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_150377, ?_⟩
      change (2 : ZMod 6856288939) ^ 45594 ≠ 1
      reduce_mod_char
      decide

theorem prime_7177562983 : Nat.Prime 7177562983 := by
  refine lucas_from_factors 7177562983 3 [(2, 1), (3, 3), (47, 1), (263, 1), (10753, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 7177562983) ^ 7177562982 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 7177562983) ^ 3588781491 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 7177562983) ^ 2392520994 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 7177562983) ^ 152714106 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 7177562983) ^ 27291114 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 7177562983) ^ 667494 ≠ 1
      reduce_mod_char
      decide

theorem prime_9066650539 : Nat.Prime 9066650539 := by
  refine lucas_from_factors 9066650539 2 [(2, 1), (3, 1), (11, 1), (29, 1), (31, 1), (41, 1), (3727, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 9066650539) ^ 9066650538 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 9066650539) ^ 4533325269 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 9066650539) ^ 3022216846 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 9066650539) ^ 824240958 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 9066650539) ^ 312643122 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 9066650539) ^ 292472598 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 9066650539) ^ 221137818 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 9066650539) ^ 2432694 ≠ 1
      reduce_mod_char
      decide

theorem prime_9140227277 : Nat.Prime 9140227277 := by
  refine lucas_from_factors 9140227277 2 [(2, 2), (17, 2), (7906771, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 9140227277) ^ 9140227276 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 9140227277) ^ 4570113638 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 9140227277) ^ 537660428 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_7906771, ?_⟩
      change (2 : ZMod 9140227277) ^ 1156 ≠ 1
      reduce_mod_char
      decide

theorem prime_9374253731 : Nat.Prime 9374253731 := by
  refine lucas_from_factors 9374253731 2 [(2, 1), (5, 1), (17, 1), (1123, 1), (49103, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 9374253731) ^ 9374253730 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 9374253731) ^ 4687126865 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 9374253731) ^ 1874850746 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 9374253731) ^ 551426690 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 9374253731) ^ 8347510 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_49103, ?_⟩
      change (2 : ZMod 9374253731) ^ 190910 ≠ 1
      reduce_mod_char
      decide

theorem prime_9865003009 : Nat.Prime 9865003009 := by
  refine lucas_from_factors 9865003009 19 [(2, 26), (3, 1), (7, 2)] (by decide) ?_ ?_
  · change (19 : ZMod 9865003009) ^ 9865003008 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (19 : ZMod 9865003009) ^ 4932501504 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (19 : ZMod 9865003009) ^ 3288334336 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (19 : ZMod 9865003009) ^ 1409286144 ≠ 1
      reduce_mod_char
      decide

theorem prime_12348030977 : Nat.Prime 12348030977 := by
  refine lucas_from_factors 12348030977 5 [(2, 29), (23, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 12348030977) ^ 12348030976 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 12348030977) ^ 6174015488 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 12348030977) ^ 536870912 ≠ 1
      reduce_mod_char
      decide

theorem prime_13827476387 : Nat.Prime 13827476387 := by
  refine lucas_from_factors 13827476387 2 [(2, 1), (37, 1), (157, 1), (1190177, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 13827476387) ^ 13827476386 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 13827476387) ^ 6913738193 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 13827476387) ^ 373715578 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 13827476387) ^ 88073098 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_1190177, ?_⟩
      change (2 : ZMod 13827476387) ^ 11618 ≠ 1
      reduce_mod_char
      decide

theorem prime_16348837751 : Nat.Prime 16348837751 := by
  refine lucas_from_factors 16348837751 21 [(2, 1), (5, 3), (7, 3), (190657, 1)] (by decide) ?_ ?_
  · change (21 : ZMod 16348837751) ^ 16348837750 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (21 : ZMod 16348837751) ^ 8174418875 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (21 : ZMod 16348837751) ^ 3269767550 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (21 : ZMod 16348837751) ^ 2335548250 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_190657, ?_⟩
      change (21 : ZMod 16348837751) ^ 85750 ≠ 1
      reduce_mod_char
      decide

theorem prime_16841485643 : Nat.Prime 16841485643 := by
  refine lucas_from_factors 16841485643 2 [(2, 1), (17, 1), (181, 1), (2736673, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 16841485643) ^ 16841485642 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 16841485643) ^ 8420742821 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 16841485643) ^ 990675626 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 16841485643) ^ 93046882 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_2736673, ?_⟩
      change (2 : ZMod 16841485643) ^ 6154 ≠ 1
      reduce_mod_char
      decide

theorem prime_19510783727 : Nat.Prime 19510783727 := by
  refine lucas_from_factors 19510783727 5 [(2, 1), (7, 1), (19, 1), (47, 1), (353, 1), (4421, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 19510783727) ^ 19510783726 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 19510783727) ^ 9755391863 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 19510783727) ^ 2787254818 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 19510783727) ^ 1026883354 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 19510783727) ^ 415123058 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 19510783727) ^ 55271342 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 19510783727) ^ 4413206 ≠ 1
      reduce_mod_char
      decide

theorem prime_20602421249 : Nat.Prime 20602421249 := by
  refine lucas_from_factors 20602421249 3 [(2, 26), (307, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 20602421249) ^ 20602421248 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 20602421249) ^ 10301210624 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 20602421249) ^ 67108864 ≠ 1
      reduce_mod_char
      decide

theorem prime_24220057219 : Nat.Prime 24220057219 := by
  refine lucas_from_factors 24220057219 2 [(2, 1), (3, 1), (7, 2), (23, 1), (229, 1), (15641, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 24220057219) ^ 24220057218 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 24220057219) ^ 12110028609 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 24220057219) ^ 8073352406 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 24220057219) ^ 3460008174 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 24220057219) ^ 1053045966 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 24220057219) ^ 105764442 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 24220057219) ^ 1548498 ≠ 1
      reduce_mod_char
      decide

theorem prime_25434259457 : Nat.Prime 25434259457 := by
  refine lucas_from_factors 25434259457 3 [(2, 26), (379, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 25434259457) ^ 25434259456 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 25434259457) ^ 12717129728 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 25434259457) ^ 67108864 ≠ 1
      reduce_mod_char
      decide

theorem prime_32682016769 : Nat.Prime 32682016769 := by
  refine lucas_from_factors 32682016769 3 [(2, 26), (487, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 32682016769) ^ 32682016768 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 32682016769) ^ 16341008384 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 32682016769) ^ 67108864 ≠ 1
      reduce_mod_char
      decide

theorem prime_32697675503 : Nat.Prime 32697675503 := by
  refine lucas_from_factors 32697675503 5 [(2, 1), (16348837751, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 32697675503) ^ 32697675502 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 32697675503) ^ 16348837751 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_16348837751, ?_⟩
      change (5 : ZMod 32697675503) ^ 2 ≠ 1
      reduce_mod_char
      decide

theorem prime_34426847233 : Nat.Prime 34426847233 := by
  refine lucas_from_factors 34426847233 5 [(2, 26), (3, 3), (19, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 34426847233) ^ 34426847232 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 34426847233) ^ 17213423616 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 34426847233) ^ 11475615744 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 34426847233) ^ 1811939328 ≠ 1
      reduce_mod_char
      decide

theorem prime_41137733633 : Nat.Prime 41137733633 := by
  refine lucas_from_factors 41137733633 3 [(2, 26), (613, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 41137733633) ^ 41137733632 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 41137733633) ^ 20568866816 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 41137733633) ^ 67108864 ≠ 1
      reduce_mod_char
      decide

theorem prime_42156103739 : Nat.Prime 42156103739 := by
  refine lucas_from_factors 42156103739 2 [(2, 1), (7, 1), (19, 1), (2689, 1), (58937, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 42156103739) ^ 42156103738 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 42156103739) ^ 21078051869 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 42156103739) ^ 6022300534 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 42156103739) ^ 2218742302 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 42156103739) ^ 15677242 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_58937, ?_⟩
      change (2 : ZMod 42156103739) ^ 715274 ≠ 1
      reduce_mod_char
      decide

theorem prime_47197447571 : Nat.Prime 47197447571 := by
  refine lucas_from_factors 47197447571 6 [(2, 1), (5, 1), (7, 1), (13, 1), (1493, 1), (34739, 1)] (by decide) ?_ ?_
  · change (6 : ZMod 47197447571) ^ 47197447570 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 47197447571) ^ 23598723785 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 47197447571) ^ 9439489514 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 47197447571) ^ 6742492510 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 47197447571) ^ 3630572890 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (6 : ZMod 47197447571) ^ 31612490 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_34739, ?_⟩
      change (6 : ZMod 47197447571) ^ 1358630 ≠ 1
      reduce_mod_char
      decide

theorem prime_49542921469 : Nat.Prime 49542921469 := by
  refine lucas_from_factors 49542921469 2 [(2, 2), (3, 2), (137, 1), (10045199, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 49542921469) ^ 49542921468 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 49542921469) ^ 24771460734 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 49542921469) ^ 16514307156 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 49542921469) ^ 361627164 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_10045199, ?_⟩
      change (2 : ZMod 49542921469) ^ 4932 ≠ 1
      reduce_mod_char
      decide

theorem prime_52985770349 : Nat.Prime 52985770349 := by
  refine lucas_from_factors 52985770349 2 [(2, 2), (7, 2), (53, 1), (5100671, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 52985770349) ^ 52985770348 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 52985770349) ^ 26492885174 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 52985770349) ^ 7569395764 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 52985770349) ^ 999731516 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_5100671, ?_⟩
      change (2 : ZMod 52985770349) ^ 10388 ≠ 1
      reduce_mod_char
      decide

theorem prime_54156853249 : Nat.Prime 54156853249 := by
  refine lucas_from_factors 54156853249 23 [(2, 26), (3, 1), (269, 1)] (by decide) ?_ ?_
  · change (23 : ZMod 54156853249) ^ 54156853248 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (23 : ZMod 54156853249) ^ 27078426624 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (23 : ZMod 54156853249) ^ 18052284416 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (23 : ZMod 54156853249) ^ 201326592 ≠ 1
      reduce_mod_char
      decide

theorem prime_55230595073 : Nat.Prime 55230595073 := by
  refine lucas_from_factors 55230595073 3 [(2, 26), (823, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 55230595073) ^ 55230595072 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 55230595073) ^ 27615297536 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 55230595073) ^ 67108864 ≠ 1
      reduce_mod_char
      decide

theorem prime_61600220471 : Nat.Prime 61600220471 := by
  refine lucas_from_factors 61600220471 17 [(2, 1), (5, 1), (227, 1), (27136661, 1)] (by decide) ?_ ?_
  · change (17 : ZMod 61600220471) ^ 61600220470 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 61600220471) ^ 30800110235 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 61600220471) ^ 12320044094 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 61600220471) ^ 271366610 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_27136661, ?_⟩
      change (17 : ZMod 61600220471) ^ 2270 ≠ 1
      reduce_mod_char
      decide

theorem prime_63622236241 : Nat.Prime 63622236241 := by
  refine lucas_from_factors 63622236241 13 [(2, 4), (3, 3), (5, 1), (29454739, 1)] (by decide) ?_ ?_
  · change (13 : ZMod 63622236241) ^ 63622236240 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 63622236241) ^ 31811118120 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 63622236241) ^ 21207412080 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 63622236241) ^ 12724447248 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_29454739, ?_⟩
      change (13 : ZMod 63622236241) ^ 2160 ≠ 1
      reduce_mod_char
      decide

theorem prime_69323456513 : Nat.Prime 69323456513 := by
  refine lucas_from_factors 69323456513 3 [(2, 26), (1033, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 69323456513) ^ 69323456512 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 69323456513) ^ 34661728256 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 69323456513) ^ 67108864 ≠ 1
      reduce_mod_char
      decide

theorem prime_71068286977 : Nat.Prime 71068286977 := by
  refine lucas_from_factors 71068286977 10 [(2, 26), (3, 1), (353, 1)] (by decide) ?_ ?_
  · change (10 : ZMod 71068286977) ^ 71068286976 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 71068286977) ^ 35534143488 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 71068286977) ^ 23689428992 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 71068286977) ^ 201326592 ≠ 1
      reduce_mod_char
      decide

theorem prime_80329310209 : Nat.Prime 80329310209 := by
  refine lucas_from_factors 80329310209 13 [(2, 26), (3, 2), (7, 1), (19, 1)] (by decide) ?_ ?_
  · change (13 : ZMod 80329310209) ^ 80329310208 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 80329310209) ^ 40164655104 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 80329310209) ^ 26776436736 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 80329310209) ^ 11475615744 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 80329310209) ^ 4227858432 ≠ 1
      reduce_mod_char
      decide

theorem prime_88263069241 : Nat.Prime 88263069241 := by
  refine lucas_from_factors 88263069241 23 [(2, 3), (3, 1), (5, 1), (4637, 1), (158621, 1)] (by decide) ?_ ?_
  · change (23 : ZMod 88263069241) ^ 88263069240 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (23 : ZMod 88263069241) ^ 44131534620 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (23 : ZMod 88263069241) ^ 29421023080 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (23 : ZMod 88263069241) ^ 17652613848 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (23 : ZMod 88263069241) ^ 19034520 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_158621, ?_⟩
      change (23 : ZMod 88263069241) ^ 556440 ≠ 1
      reduce_mod_char
      decide

theorem prime_88785027073 : Nat.Prime 88785027073 := by
  refine lucas_from_factors 88785027073 5 [(2, 26), (3, 3), (7, 2)] (by decide) ?_ ?_
  · change (5 : ZMod 88785027073) ^ 88785027072 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 88785027073) ^ 44392513536 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 88785027073) ^ 29595009024 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 88785027073) ^ 12683575296 ≠ 1
      reduce_mod_char
      decide

theorem prime_88852135937 : Nat.Prime 88852135937 := by
  refine lucas_from_factors 88852135937 3 [(2, 28), (331, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 88852135937) ^ 88852135936 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 88852135937) ^ 44426067968 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 88852135937) ^ 268435456 ≠ 1
      reduce_mod_char
      decide

theorem prime_91402272769 : Nat.Prime 91402272769 := by
  refine lucas_from_factors 91402272769 7 [(2, 27), (3, 1), (227, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 91402272769) ^ 91402272768 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 91402272769) ^ 45701136384 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 91402272769) ^ 30467424256 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 91402272769) ^ 402653184 ≠ 1
      reduce_mod_char
      decide

theorem prime_93885300737 : Nat.Prime 93885300737 := by
  refine lucas_from_factors 93885300737 3 [(2, 26), (1399, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 93885300737) ^ 93885300736 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 93885300737) ^ 46942650368 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 93885300737) ^ 67108864 ≠ 1
      reduce_mod_char
      decide

theorem prime_95898566657 : Nat.Prime 95898566657 := by
  refine lucas_from_factors 95898566657 3 [(2, 26), (1429, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 95898566657) ^ 95898566656 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 95898566657) ^ 47949283328 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 95898566657) ^ 67108864 ≠ 1
      reduce_mod_char
      decide

theorem prime_96905199617 : Nat.Prime 96905199617 := by
  refine lucas_from_factors 96905199617 5 [(2, 28), (19, 2)] (by decide) ?_ ?_
  · change (5 : ZMod 96905199617) ^ 96905199616 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 96905199617) ^ 48452599808 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 96905199617) ^ 5100273664 ≠ 1
      reduce_mod_char
      decide

theorem prime_97945387009 : Nat.Prime 97945387009 := by
  refine lucas_from_factors 97945387009 11 [(2, 25), (3, 1), (7, 1), (139, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 97945387009) ^ 97945387008 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 97945387009) ^ 48972693504 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 97945387009) ^ 32648462336 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 97945387009) ^ 13992198144 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 97945387009) ^ 704643072 ≠ 1
      reduce_mod_char
      decide

theorem prime_98448703489 : Nat.Prime 98448703489 := by
  refine lucas_from_factors 98448703489 13 [(2, 26), (3, 2), (163, 1)] (by decide) ?_ ?_
  · change (13 : ZMod 98448703489) ^ 98448703488 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 98448703489) ^ 49224351744 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 98448703489) ^ 32816234496 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 98448703489) ^ 603979776 ≠ 1
      reduce_mod_char
      decide

theorem prime_98851356673 : Nat.Prime 98851356673 := by
  refine lucas_from_factors 98851356673 5 [(2, 26), (3, 1), (491, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 98851356673) ^ 98851356672 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 98851356673) ^ 49425678336 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 98851356673) ^ 32950452224 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 98851356673) ^ 201326592 ≠ 1
      reduce_mod_char
      decide

theorem prime_101048913857 : Nat.Prime 101048913857 := by
  refine lucas_from_factors 101048913857 3 [(2, 6), (11, 1), (143535389, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 101048913857) ^ 101048913856 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 101048913857) ^ 50524456928 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 101048913857) ^ 9186264896 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_143535389, ?_⟩
      change (3 : ZMod 101048913857) ^ 704 ≠ 1
      reduce_mod_char
      decide

theorem prime_106166222849 : Nat.Prime 106166222849 := by
  refine lucas_from_factors 106166222849 3 [(2, 27), (7, 1), (113, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 106166222849) ^ 106166222848 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 106166222849) ^ 53083111424 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 106166222849) ^ 15166603264 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 106166222849) ^ 939524096 ≠ 1
      reduce_mod_char
      decide

theorem prime_126030446593 : Nat.Prime 126030446593 := by
  refine lucas_from_factors 126030446593 5 [(2, 27), (3, 1), (313, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 126030446593) ^ 126030446592 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 126030446593) ^ 63015223296 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 126030446593) ^ 42010148864 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 126030446593) ^ 402653184 ≠ 1
      reduce_mod_char
      decide

theorem prime_129721434113 : Nat.Prime 129721434113 := by
  refine lucas_from_factors 129721434113 3 [(2, 26), (1933, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 129721434113) ^ 129721434112 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 129721434113) ^ 64860717056 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 129721434113) ^ 67108864 ≠ 1
      reduce_mod_char
      decide

theorem prime_156699197441 : Nat.Prime 156699197441 := by
  refine lucas_from_factors 156699197441 3 [(2, 26), (5, 1), (467, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 156699197441) ^ 156699197440 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 156699197441) ^ 78349598720 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 156699197441) ^ 31339839488 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 156699197441) ^ 335544320 ≠ 1
      reduce_mod_char
      decide

theorem prime_165289132033 : Nat.Prime 165289132033 := by
  refine lucas_from_factors 165289132033 19 [(2, 26), (3, 1), (821, 1)] (by decide) ?_ ?_
  · change (19 : ZMod 165289132033) ^ 165289132032 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (19 : ZMod 165289132033) ^ 82644566016 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (19 : ZMod 165289132033) ^ 55096377344 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (19 : ZMod 165289132033) ^ 201326592 ≠ 1
      reduce_mod_char
      decide

theorem prime_168778792961 : Nat.Prime 168778792961 := by
  refine lucas_from_factors 168778792961 3 [(2, 26), (5, 1), (503, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 168778792961) ^ 168778792960 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 168778792961) ^ 84389396480 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 168778792961) ^ 33755758592 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 168778792961) ^ 335544320 ≠ 1
      reduce_mod_char
      decide

theorem prime_173744848897 : Nat.Prime 173744848897 := by
  refine lucas_from_factors 173744848897 15 [(2, 26), (3, 1), (863, 1)] (by decide) ?_ ?_
  · change (15 : ZMod 173744848897) ^ 173744848896 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (15 : ZMod 173744848897) ^ 86872424448 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (15 : ZMod 173744848897) ^ 57914949632 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (15 : ZMod 173744848897) ^ 201326592 ≠ 1
      reduce_mod_char
      decide

theorem prime_183005872129 : Nat.Prime 183005872129 := by
  refine lucas_from_factors 183005872129 21 [(2, 26), (3, 3), (101, 1)] (by decide) ?_ ?_
  · change (21 : ZMod 183005872129) ^ 183005872128 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (21 : ZMod 183005872129) ^ 91502936064 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (21 : ZMod 183005872129) ^ 61001957376 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (21 : ZMod 183005872129) ^ 1811939328 ≠ 1
      reduce_mod_char
      decide

theorem prime_185488900097 : Nat.Prime 185488900097 := by
  refine lucas_from_factors 185488900097 3 [(2, 28), (691, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 185488900097) ^ 185488900096 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 185488900097) ^ 92744450048 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 185488900097) ^ 268435456 ≠ 1
      reduce_mod_char
      decide

theorem prime_190723391489 : Nat.Prime 190723391489 := by
  refine lucas_from_factors 190723391489 3 [(2, 27), (7, 2), (29, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 190723391489) ^ 190723391488 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 190723391489) ^ 95361695744 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 190723391489) ^ 27246198784 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 190723391489) ^ 6576668672 ≠ 1
      reduce_mod_char
      decide

theorem prime_194145943553 : Nat.Prime 194145943553 := by
  refine lucas_from_factors 194145943553 3 [(2, 26), (11, 1), (263, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 194145943553) ^ 194145943552 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 194145943553) ^ 97072971776 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 194145943553) ^ 17649631232 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 194145943553) ^ 738197504 ≠ 1
      reduce_mod_char
      decide

theorem prime_195890774017 : Nat.Prime 195890774017 := by
  refine lucas_from_factors 195890774017 5 [(2, 26), (3, 1), (7, 1), (139, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 195890774017) ^ 195890774016 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 195890774017) ^ 97945387008 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 195890774017) ^ 65296924672 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 195890774017) ^ 27984396288 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 195890774017) ^ 1409286144 ≠ 1
      reduce_mod_char
      decide

theorem prime_209983635457 : Nat.Prime 209983635457 := by
  refine lucas_from_factors 209983635457 5 [(2, 26), (3, 1), (7, 1), (149, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 209983635457) ^ 209983635456 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 209983635457) ^ 104991817728 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 209983635457) ^ 69994545152 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 209983635457) ^ 29997662208 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 209983635457) ^ 1409286144 ≠ 1
      reduce_mod_char
      decide

theorem prime_217298501633 : Nat.Prime 217298501633 := by
  refine lucas_from_factors 217298501633 3 [(2, 27), (1619, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 217298501633) ^ 217298501632 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 217298501633) ^ 108649250816 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 217298501633) ^ 134217728 ≠ 1
      reduce_mod_char
      decide

theorem prime_242866978817 : Nat.Prime 242866978817 := by
  refine lucas_from_factors 242866978817 3 [(2, 26), (7, 1), (11, 1), (47, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 242866978817) ^ 242866978816 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 242866978817) ^ 121433489408 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 242866978817) ^ 34695282688 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 242866978817) ^ 22078816256 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 242866978817) ^ 5167382528 ≠ 1
      reduce_mod_char
      decide

theorem prime_260315283457 : Nat.Prime 260315283457 := by
  refine lucas_from_factors 260315283457 5 [(2, 26), (3, 2), (431, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 260315283457) ^ 260315283456 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 260315283457) ^ 130157641728 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 260315283457) ^ 86771761152 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 260315283457) ^ 603979776 ≠ 1
      reduce_mod_char
      decide

theorem prime_265262165431 : Nat.Prime 265262165431 := by
  refine lucas_from_factors 265262165431 7 [(2, 1), (3, 1), (5, 1), (17, 1), (520121893, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 265262165431) ^ 265262165430 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 265262165431) ^ 132631082715 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 265262165431) ^ 88420721810 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 265262165431) ^ 53052433086 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 265262165431) ^ 15603656790 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_520121893, ?_⟩
      change (7 : ZMod 265262165431) ^ 510 ≠ 1
      reduce_mod_char
      decide

theorem prime_304204480513 : Nat.Prime 304204480513 := by
  refine lucas_from_factors 304204480513 7 [(2, 26), (3, 1), (1511, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 304204480513) ^ 304204480512 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 304204480513) ^ 152102240256 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 304204480513) ^ 101401493504 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 304204480513) ^ 201326592 ≠ 1
      reduce_mod_char
      decide

theorem prime_316753838081 : Nat.Prime 316753838081 := by
  refine lucas_from_factors 316753838081 3 [(2, 30), (5, 1), (59, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 316753838081) ^ 316753838080 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 316753838081) ^ 158376919040 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 316753838081) ^ 63350767616 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 316753838081) ^ 5368709120 ≠ 1
      reduce_mod_char
      decide

theorem prime_344134254593 : Nat.Prime 344134254593 := by
  refine lucas_from_factors 344134254593 3 [(2, 29), (641, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 344134254593) ^ 344134254592 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 344134254593) ^ 172067127296 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 344134254593) ^ 536870912 ≠ 1
      reduce_mod_char
      decide

theorem prime_370709364737 : Nat.Prime 370709364737 := by
  refine lucas_from_factors 370709364737 3 [(2, 28), (1381, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 370709364737) ^ 370709364736 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 370709364737) ^ 185354682368 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 370709364737) ^ 268435456 ≠ 1
      reduce_mod_char
      decide

theorem prime_373964144641 : Nat.Prime 373964144641 := by
  refine lucas_from_factors 373964144641 7 [(2, 25), (3, 1), (5, 1), (743, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 373964144641) ^ 373964144640 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 373964144641) ^ 186982072320 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 373964144641) ^ 124654714880 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 373964144641) ^ 74792828928 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 373964144641) ^ 503316480 ≠ 1
      reduce_mod_char
      decide

theorem prime_375071440897 : Nat.Prime 375071440897 := by
  refine lucas_from_factors 375071440897 5 [(2, 26), (3, 5), (23, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 375071440897) ^ 375071440896 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 375071440897) ^ 187535720448 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 375071440897) ^ 125023813632 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 375071440897) ^ 16307453952 ≠ 1
      reduce_mod_char
      decide

theorem prime_435133874177 : Nat.Prime 435133874177 := by
  refine lucas_from_factors 435133874177 3 [(2, 28), (1621, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 435133874177) ^ 435133874176 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 435133874177) ^ 217566937088 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 435133874177) ^ 268435456 ≠ 1
      reduce_mod_char
      decide

theorem prime_446654229163 : Nat.Prime 446654229163 := by
  refine lucas_from_factors 446654229163 2 [(2, 1), (3, 1), (17, 1), (23, 1), (11273, 1), (16889, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 446654229163) ^ 446654229162 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 446654229163) ^ 223327114581 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 446654229163) ^ 148884743054 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 446654229163) ^ 26273778186 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 446654229163) ^ 19419749094 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 446654229163) ^ 39621594 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 446654229163) ^ 26446458 ≠ 1
      reduce_mod_char
      decide

theorem prime_452582178817 : Nat.Prime 452582178817 := by
  refine lucas_from_factors 452582178817 5 [(2, 29), (3, 1), (281, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 452582178817) ^ 452582178816 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 452582178817) ^ 226291089408 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 452582178817) ^ 150860726272 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 452582178817) ^ 1610612736 ≠ 1
      reduce_mod_char
      decide

theorem prime_535126081537 : Nat.Prime 535126081537 := by
  refine lucas_from_factors 535126081537 5 [(2, 27), (3, 2), (443, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 535126081537) ^ 535126081536 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 535126081537) ^ 267563040768 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 535126081537) ^ 178375360512 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 535126081537) ^ 1207959552 ≠ 1
      reduce_mod_char
      decide

theorem prime_537206456321 : Nat.Prime 537206456321 := by
  refine lucas_from_factors 537206456321 3 [(2, 26), (5, 1), (1601, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 537206456321) ^ 537206456320 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 537206456321) ^ 268603228160 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 537206456321) ^ 107441291264 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 537206456321) ^ 335544320 ≠ 1
      reduce_mod_char
      decide

theorem prime_585323511809 : Nat.Prime 585323511809 := by
  refine lucas_from_factors 585323511809 3 [(2, 27), (7, 2), (89, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 585323511809) ^ 585323511808 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 585323511809) ^ 292661755904 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 585323511809) ^ 83617644544 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 585323511809) ^ 6576668672 ≠ 1
      reduce_mod_char
      decide

theorem prime_592101507073 : Nat.Prime 592101507073 := by
  refine lucas_from_factors 592101507073 7 [(2, 26), (3, 1), (17, 1), (173, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 592101507073) ^ 592101507072 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 592101507073) ^ 296050753536 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 592101507073) ^ 197367169024 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 592101507073) ^ 34829500416 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 592101507073) ^ 3422552064 ≠ 1
      reduce_mod_char
      decide

theorem prime_603174469633 : Nat.Prime 603174469633 := by
  refine lucas_from_factors 603174469633 5 [(2, 28), (3, 1), (7, 1), (107, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 603174469633) ^ 603174469632 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 603174469633) ^ 301587234816 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 603174469633) ^ 201058156544 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 603174469633) ^ 86167781376 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 603174469633) ^ 5637144576 ≠ 1
      reduce_mod_char
      decide

theorem prime_659143262209 : Nat.Prime 659143262209 := by
  refine lucas_from_factors 659143262209 21 [(2, 27), (3, 1), (1637, 1)] (by decide) ?_ ?_
  · change (21 : ZMod 659143262209) ^ 659143262208 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (21 : ZMod 659143262209) ^ 329571631104 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (21 : ZMod 659143262209) ^ 219714420736 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (21 : ZMod 659143262209) ^ 402653184 ≠ 1
      reduce_mod_char
      decide

theorem prime_730010222593 : Nat.Prime 730010222593 := by
  refine lucas_from_factors 730010222593 5 [(2, 27), (3, 1), (7, 2), (37, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 730010222593) ^ 730010222592 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 730010222593) ^ 365005111296 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 730010222593) ^ 243336740864 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 730010222593) ^ 104287174656 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 730010222593) ^ 19730006016 ≠ 1
      reduce_mod_char
      decide

theorem prime_747928289281 : Nat.Prime 747928289281 := by
  refine lucas_from_factors 747928289281 17 [(2, 26), (3, 1), (5, 1), (743, 1)] (by decide) ?_ ?_
  · change (17 : ZMod 747928289281) ^ 747928289280 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 747928289281) ^ 373964144640 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 747928289281) ^ 249309429760 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 747928289281) ^ 149585657856 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 747928289281) ^ 1006632960 ≠ 1
      reduce_mod_char
      decide

theorem prime_761901846073 : Nat.Prime 761901846073 := by
  refine lucas_from_factors 761901846073 5 [(2, 3), (3, 1), (47, 1), (547, 1), (691, 1), (1787, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 761901846073) ^ 761901846072 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 761901846073) ^ 380950923036 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 761901846073) ^ 253967282024 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 761901846073) ^ 16210677576 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 761901846073) ^ 1392873576 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 761901846073) ^ 1102607592 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 761901846073) ^ 426358056 ≠ 1
      reduce_mod_char
      decide

theorem prime_769872887809 : Nat.Prime 769872887809 := by
  refine lucas_from_factors 769872887809 17 [(2, 30), (3, 1), (239, 1)] (by decide) ?_ ?_
  · change (17 : ZMod 769872887809) ^ 769872887808 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 769872887809) ^ 384936443904 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 769872887809) ^ 256624295936 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 769872887809) ^ 3221225472 ≠ 1
      reduce_mod_char
      decide

theorem prime_785643470849 : Nat.Prime 785643470849 := by
  refine lucas_from_factors 785643470849 3 [(2, 26), (23, 1), (509, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 785643470849) ^ 785643470848 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 785643470849) ^ 392821735424 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 785643470849) ^ 34158411776 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 785643470849) ^ 1543503872 ≠ 1
      reduce_mod_char
      decide

theorem prime_801883815937 : Nat.Prime 801883815937 := by
  refine lucas_from_factors 801883815937 5 [(2, 26), (3, 1), (7, 1), (569, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 801883815937) ^ 801883815936 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 801883815937) ^ 400941907968 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 801883815937) ^ 267294605312 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 801883815937) ^ 114554830848 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 801883815937) ^ 1409286144 ≠ 1
      reduce_mod_char
      decide

theorem prime_832597306027 : Nat.Prime 832597306027 := by
  refine lucas_from_factors 832597306027 2 [(2, 1), (3, 1), (4273, 1), (32475127, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 832597306027) ^ 832597306026 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 832597306027) ^ 416298653013 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 832597306027) ^ 277532435342 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 832597306027) ^ 194850762 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_32475127, ?_⟩
      change (2 : ZMod 832597306027) ^ 25638 ≠ 1
      reduce_mod_char
      decide

theorem prime_980930265089 : Nat.Prime 980930265089 := by
  refine lucas_from_factors 980930265089 3 [(2, 26), (47, 1), (311, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 980930265089) ^ 980930265088 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 980930265089) ^ 490465132544 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 980930265089) ^ 20870856704 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 980930265089) ^ 3154116608 ≠ 1
      reduce_mod_char
      decide

theorem prime_1003814387713 : Nat.Prime 1003814387713 := by
  refine lucas_from_factors 1003814387713 13 [(2, 27), (3, 3), (277, 1)] (by decide) ?_ ?_
  · change (13 : ZMod 1003814387713) ^ 1003814387712 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 1003814387713) ^ 501907193856 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 1003814387713) ^ 334604795904 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 1003814387713) ^ 3623878656 ≠ 1
      reduce_mod_char
      decide

theorem prime_1046696951809 : Nat.Prime 1046696951809 := by
  refine lucas_from_factors 1046696951809 19 [(2, 26), (3, 2), (1733, 1)] (by decide) ?_ ?_
  · change (19 : ZMod 1046696951809) ^ 1046696951808 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (19 : ZMod 1046696951809) ^ 523348475904 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (19 : ZMod 1046696951809) ^ 348898983936 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (19 : ZMod 1046696951809) ^ 603979776 ≠ 1
      reduce_mod_char
      decide

theorem prime_1098236559361 : Nat.Prime 1098236559361 := by
  refine lucas_from_factors 1098236559361 13 [(2, 26), (3, 1), (5, 1), (1091, 1)] (by decide) ?_ ?_
  · change (13 : ZMod 1098236559361) ^ 1098236559360 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 1098236559361) ^ 549118279680 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 1098236559361) ^ 366078853120 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 1098236559361) ^ 219647311872 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 1098236559361) ^ 1006632960 ≠ 1
      reduce_mod_char
      decide

theorem prime_1231380545537 : Nat.Prime 1231380545537 := by
  refine lucas_from_factors 1231380545537 5 [(2, 26), (59, 1), (311, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 1231380545537) ^ 1231380545536 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 1231380545537) ^ 615690272768 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 1231380545537) ^ 20870856704 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 1231380545537) ^ 3959422976 ≠ 1
      reduce_mod_char
      decide

theorem prime_1447135543297 : Nat.Prime 1447135543297 := by
  refine lucas_from_factors 1447135543297 15 [(2, 28), (3, 2), (599, 1)] (by decide) ?_ ?_
  · change (15 : ZMod 1447135543297) ^ 1447135543296 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (15 : ZMod 1447135543297) ^ 723567771648 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (15 : ZMod 1447135543297) ^ 482378514432 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (15 : ZMod 1447135543297) ^ 2415919104 ≠ 1
      reduce_mod_char
      decide

theorem prime_1512164032513 : Nat.Prime 1512164032513 := by
  refine lucas_from_factors 1512164032513 10 [(2, 26), (3, 1), (7, 1), (29, 1), (37, 1)] (by decide) ?_ ?_
  · change (10 : ZMod 1512164032513) ^ 1512164032512 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 1512164032513) ^ 756082016256 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 1512164032513) ^ 504054677504 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 1512164032513) ^ 216023433216 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 1512164032513) ^ 52143587328 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 1512164032513) ^ 40869298176 ≠ 1
      reduce_mod_char
      decide

theorem prime_1588735246337 : Nat.Prime 1588735246337 := by
  refine lucas_from_factors 1588735246337 11 [(2, 27), (7, 1), (19, 1), (89, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 1588735246337) ^ 1588735246336 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 1588735246337) ^ 794367623168 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 1588735246337) ^ 226962178048 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 1588735246337) ^ 83617644544 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 1588735246337) ^ 17850957824 ≠ 1
      reduce_mod_char
      decide

theorem prime_1620679065601 : Nat.Prime 1620679065601 := by
  refine lucas_from_factors 1620679065601 17 [(2, 27), (3, 1), (5, 2), (7, 1), (23, 1)] (by decide) ?_ ?_
  · change (17 : ZMod 1620679065601) ^ 1620679065600 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 1620679065601) ^ 810339532800 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 1620679065601) ^ 540226355200 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 1620679065601) ^ 324135813120 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 1620679065601) ^ 231525580800 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 1620679065601) ^ 70464307200 ≠ 1
      reduce_mod_char
      decide

theorem prime_1717919809537 : Nat.Prime 1717919809537 := by
  refine lucas_from_factors 1717919809537 5 [(2, 26), (3, 1), (7, 1), (23, 1), (53, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 1717919809537) ^ 1717919809536 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 1717919809537) ^ 858959904768 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 1717919809537) ^ 572639936512 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 1717919809537) ^ 245417115648 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 1717919809537) ^ 74692165632 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 1717919809537) ^ 32413581312 ≠ 1
      reduce_mod_char
      decide

theorem prime_1746508185601 : Nat.Prime 1746508185601 := by
  refine lucas_from_factors 1746508185601 17 [(2, 26), (3, 1), (5, 2), (347, 1)] (by decide) ?_ ?_
  · change (17 : ZMod 1746508185601) ^ 1746508185600 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 1746508185601) ^ 873254092800 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 1746508185601) ^ 582169395200 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 1746508185601) ^ 349301637120 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 1746508185601) ^ 5033164800 ≠ 1
      reduce_mod_char
      decide

theorem prime_1757849583617 : Nat.Prime 1757849583617 := by
  refine lucas_from_factors 1757849583617 3 [(2, 27), (7, 1), (1871, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 1757849583617) ^ 1757849583616 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 1757849583617) ^ 878924791808 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 1757849583617) ^ 251121369088 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 1757849583617) ^ 939524096 ≠ 1
      reduce_mod_char
      decide

theorem prime_1777512480769 : Nat.Prime 1777512480769 := by
  refine lucas_from_factors 1777512480769 19 [(2, 26), (3, 5), (109, 1)] (by decide) ?_ ?_
  · change (19 : ZMod 1777512480769) ^ 1777512480768 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (19 : ZMod 1777512480769) ^ 888756240384 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (19 : ZMod 1777512480769) ^ 592504160256 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (19 : ZMod 1777512480769) ^ 16307453952 ≠ 1
      reduce_mod_char
      decide

theorem prime_1825696645121 : Nat.Prime 1825696645121 := by
  refine lucas_from_factors 1825696645121 3 [(2, 26), (5, 1), (5441, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 1825696645121) ^ 1825696645120 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 1825696645121) ^ 912848322560 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 1825696645121) ^ 365139329024 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 1825696645121) ^ 335544320 ≠ 1
      reduce_mod_char
      decide

theorem prime_2082924920833 : Nat.Prime 2082924920833 := by
  refine lucas_from_factors 2082924920833 5 [(2, 27), (3, 1), (7, 1), (739, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 2082924920833) ^ 2082924920832 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 2082924920833) ^ 1041462460416 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 2082924920833) ^ 694308306944 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 2082924920833) ^ 297560702976 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 2082924920833) ^ 2818572288 ≠ 1
      reduce_mod_char
      decide

theorem prime_2115137175553 : Nat.Prime 2115137175553 := by
  refine lucas_from_factors 2115137175553 5 [(2, 27), (3, 2), (17, 1), (103, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 2115137175553) ^ 2115137175552 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 2115137175553) ^ 1057568587776 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 2115137175553) ^ 705045725184 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 2115137175553) ^ 124419833856 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 2115137175553) ^ 20535312384 ≠ 1
      reduce_mod_char
      decide

theorem prime_2203116896257 : Nat.Prime 2203116896257 := by
  refine lucas_from_factors 2203116896257 10 [(2, 26), (3, 1), (31, 1), (353, 1)] (by decide) ?_ ?_
  · change (10 : ZMod 2203116896257) ^ 2203116896256 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 2203116896257) ^ 1101558448128 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 2203116896257) ^ 734372298752 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 2203116896257) ^ 71068286976 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 2203116896257) ^ 6241124352 ≠ 1
      reduce_mod_char
      decide

theorem prime_2574967111681 : Nat.Prime 2574967111681 := by
  refine lucas_from_factors 2574967111681 11 [(2, 27), (3, 1), (5, 1), (1279, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 2574967111681) ^ 2574967111680 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 2574967111681) ^ 1287483555840 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 2574967111681) ^ 858322370560 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 2574967111681) ^ 514993422336 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 2574967111681) ^ 2013265920 ≠ 1
      reduce_mod_char
      decide

theorem prime_2679925374977 : Nat.Prime 2679925374977 := by
  refine lucas_from_factors 2679925374977 3 [(2, 27), (41, 1), (487, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 2679925374977) ^ 2679925374976 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 2679925374977) ^ 1339962687488 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 2679925374977) ^ 65364033536 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 2679925374977) ^ 5502926848 ≠ 1
      reduce_mod_char
      decide

theorem prime_2752718359757 : Nat.Prime 2752718359757 := by
  refine lucas_from_factors 2752718359757 2 [(2, 2), (269701, 1), (2551639, 1)] (by decide) ?_ ?_
  · change (2 : ZMod 2752718359757) ^ 2752718359756 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (2 : ZMod 2752718359757) ^ 1376359179878 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_269701, ?_⟩
      change (2 : ZMod 2752718359757) ^ 10206556 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_2551639, ?_⟩
      change (2 : ZMod 2752718359757) ^ 1078804 ≠ 1
      reduce_mod_char
      decide

theorem prime_2850650324993 : Nat.Prime 2850650324993 := by
  refine lucas_from_factors 2850650324993 3 [(2, 27), (67, 1), (317, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 2850650324993) ^ 2850650324992 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 2850650324993) ^ 1425325162496 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 2850650324993) ^ 42547019776 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 2850650324993) ^ 8992587776 ≠ 1
      reduce_mod_char
      decide

theorem prime_2902122823681 : Nat.Prime 2902122823681 := by
  refine lucas_from_factors 2902122823681 29 [(2, 26), (3, 2), (5, 1), (31, 2)] (by decide) ?_ ?_
  · change (29 : ZMod 2902122823681) ^ 2902122823680 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (29 : ZMod 2902122823681) ^ 1451061411840 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (29 : ZMod 2902122823681) ^ 967374274560 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (29 : ZMod 2902122823681) ^ 580424564736 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (29 : ZMod 2902122823681) ^ 93616865280 ≠ 1
      reduce_mod_char
      decide

theorem prime_3114321051649 : Nat.Prime 3114321051649 := by
  refine lucas_from_factors 3114321051649 7 [(2, 26), (3, 1), (31, 1), (499, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 3114321051649) ^ 3114321051648 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 3114321051649) ^ 1557160525824 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 3114321051649) ^ 1038107017216 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 3114321051649) ^ 100461969408 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 3114321051649) ^ 6241124352 ≠ 1
      reduce_mod_char
      decide

theorem prime_3173712396289 : Nat.Prime 3173712396289 := by
  refine lucas_from_factors 3173712396289 11 [(2, 28), (3, 1), (7, 1), (563, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 3173712396289) ^ 3173712396288 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 3173712396289) ^ 1586856198144 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 3173712396289) ^ 1057904132096 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 3173712396289) ^ 453387485184 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 3173712396289) ^ 5637144576 ≠ 1
      reduce_mod_char
      decide

theorem prime_3445503295489 : Nat.Prime 3445503295489 := by
  refine lucas_from_factors 3445503295489 7 [(2, 27), (3, 1), (43, 1), (199, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 3445503295489) ^ 3445503295488 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 3445503295489) ^ 1722751647744 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 3445503295489) ^ 1148501098496 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 3445503295489) ^ 80127983616 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 3445503295489) ^ 17314086912 ≠ 1
      reduce_mod_char
      decide

theorem prime_3713670316033 : Nat.Prime 3713670316033 := by
  refine lucas_from_factors 3713670316033 5 [(2, 27), (3, 1), (23, 1), (401, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 3713670316033) ^ 3713670316032 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 3713670316033) ^ 1856835158016 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 3713670316033) ^ 1237890105344 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 3713670316033) ^ 161463926784 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 3713670316033) ^ 9261023232 ≠ 1
      reduce_mod_char
      decide

theorem prime_4153166266369 : Nat.Prime 4153166266369 := by
  refine lucas_from_factors 4153166266369 17 [(2, 26), (3, 1), (7, 2), (421, 1)] (by decide) ?_ ?_
  · change (17 : ZMod 4153166266369) ^ 4153166266368 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 4153166266369) ^ 2076583133184 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 4153166266369) ^ 1384388755456 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 4153166266369) ^ 593309466624 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 4153166266369) ^ 9865003008 ≠ 1
      reduce_mod_char
      decide

theorem prime_4156186165249 : Nat.Prime 4156186165249 := by
  refine lucas_from_factors 4156186165249 11 [(2, 28), (3, 1), (13, 1), (397, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 4156186165249) ^ 4156186165248 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 4156186165249) ^ 2078093082624 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 4156186165249) ^ 1385395388416 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 4156186165249) ^ 319706628096 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 4156186165249) ^ 10468982784 ≠ 1
      reduce_mod_char
      decide

theorem prime_4572596666369 : Nat.Prime 4572596666369 := by
  refine lucas_from_factors 4572596666369 3 [(2, 26), (61, 1), (1117, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 4572596666369) ^ 4572596666368 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 4572596666369) ^ 2286298333184 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 4572596666369) ^ 74960601088 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 4572596666369) ^ 4093640704 ≠ 1
      reduce_mod_char
      decide

theorem prime_4995583836161 : Nat.Prime 4995583836161 := by
  refine lucas_from_factors 4995583836161 17 [(2, 29), (5, 1), (1861, 1)] (by decide) ?_ ?_
  · change (17 : ZMod 4995583836161) ^ 4995583836160 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 4995583836161) ^ 2497791918080 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 4995583836161) ^ 999116767232 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 4995583836161) ^ 2684354560 ≠ 1
      reduce_mod_char
      decide

theorem prime_5005851492353 : Nat.Prime 5005851492353 := by
  refine lucas_from_factors 5005851492353 3 [(2, 26), (97, 1), (769, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 5005851492353) ^ 5005851492352 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 5005851492353) ^ 2502925746176 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 5005851492353) ^ 51606716416 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 5005851492353) ^ 6509559808 ≠ 1
      reduce_mod_char
      decide

theorem prime_5428234682369 : Nat.Prime 5428234682369 := by
  refine lucas_from_factors 5428234682369 3 [(2, 26), (47, 1), (1721, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 5428234682369) ^ 5428234682368 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 5428234682369) ^ 2714117341184 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 5428234682369) ^ 115494354944 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 5428234682369) ^ 3154116608 ≠ 1
      reduce_mod_char
      decide

theorem prime_5645801619457 : Nat.Prime 5645801619457 := by
  refine lucas_from_factors 5645801619457 7 [(2, 26), (3, 1), (29, 1), (967, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 5645801619457) ^ 5645801619456 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5645801619457) ^ 2822900809728 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5645801619457) ^ 1881933873152 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5645801619457) ^ 194682814464 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 5645801619457) ^ 5838471168 ≠ 1
      reduce_mod_char
      decide

theorem prime_5700159799297 : Nat.Prime 5700159799297 := by
  refine lucas_from_factors 5700159799297 5 [(2, 26), (3, 1), (23, 1), (1231, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 5700159799297) ^ 5700159799296 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 5700159799297) ^ 2850079899648 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 5700159799297) ^ 1900053266432 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 5700159799297) ^ 247833034752 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 5700159799297) ^ 4630511616 ≠ 1
      reduce_mod_char
      decide

theorem prime_5712105177089 : Nat.Prime 5712105177089 := by
  refine lucas_from_factors 5712105177089 3 [(2, 26), (47, 1), (1811, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 5712105177089) ^ 5712105177088 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 5712105177089) ^ 2856052588544 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 5712105177089) ^ 121534152704 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 5712105177089) ^ 3154116608 ≠ 1
      reduce_mod_char
      decide

theorem prime_7263863439361 : Nat.Prime 7263863439361 := by
  refine lucas_from_factors 7263863439361 17 [(2, 30), (3, 1), (5, 1), (11, 1), (41, 1)] (by decide) ?_ ?_
  · change (17 : ZMod 7263863439361) ^ 7263863439360 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 7263863439361) ^ 3631931719680 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 7263863439361) ^ 2421287813120 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 7263863439361) ^ 1452772687872 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 7263863439361) ^ 660351221760 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 7263863439361) ^ 177167400960 ≠ 1
      reduce_mod_char
      decide

theorem prime_7402443243521 : Nat.Prime 7402443243521 := by
  refine lucas_from_factors 7402443243521 11 [(2, 26), (5, 1), (13, 1), (1697, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 7402443243521) ^ 7402443243520 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 7402443243521) ^ 3701221621760 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 7402443243521) ^ 1480488648704 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 7402443243521) ^ 569418711040 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 7402443243521) ^ 4362076160 ≠ 1
      reduce_mod_char
      decide

theorem prime_7532835766273 : Nat.Prime 7532835766273 := by
  refine lucas_from_factors 7532835766273 5 [(2, 29), (3, 2), (1559, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 7532835766273) ^ 7532835766272 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 7532835766273) ^ 3766417883136 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 7532835766273) ^ 2510945255424 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 7532835766273) ^ 4831838208 ≠ 1
      reduce_mod_char
      decide

theorem prime_8306332532737 : Nat.Prime 8306332532737 := by
  refine lucas_from_factors 8306332532737 5 [(2, 27), (3, 1), (7, 2), (421, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 8306332532737) ^ 8306332532736 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 8306332532737) ^ 4153166266368 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 8306332532737) ^ 2768777510912 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 8306332532737) ^ 1186618933248 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 8306332532737) ^ 19730006016 ≠ 1
      reduce_mod_char
      decide

theorem prime_8422296649729 : Nat.Prime 8422296649729 := by
  refine lucas_from_factors 8422296649729 31 [(2, 27), (3, 1), (13, 1), (1609, 1)] (by decide) ?_ ?_
  · change (31 : ZMod 8422296649729) ^ 8422296649728 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (31 : ZMod 8422296649729) ^ 4211148324864 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (31 : ZMod 8422296649729) ^ 2807432216576 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (31 : ZMod 8422296649729) ^ 647868973056 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (31 : ZMod 8422296649729) ^ 5234491392 ≠ 1
      reduce_mod_char
      decide

theorem prime_10703125610497 : Nat.Prime 10703125610497 := by
  refine lucas_from_factors 10703125610497 5 [(2, 26), (3, 4), (11, 1), (179, 1)] (by decide) ?_ ?_
  · change (5 : ZMod 10703125610497) ^ 10703125610496 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 10703125610497) ^ 5351562805248 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 10703125610497) ^ 3567708536832 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 10703125610497) ^ 973011419136 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 10703125610497) ^ 59793997824 ≠ 1
      reduce_mod_char
      decide

theorem prime_10967534534657 : Nat.Prime 10967534534657 := by
  refine lucas_from_factors 10967534534657 3 [(2, 26), (7, 1), (37, 1), (631, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 10967534534657) ^ 10967534534656 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 10967534534657) ^ 5483767267328 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 10967534534657) ^ 1566790647808 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 10967534534657) ^ 296419852288 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 10967534534657) ^ 17381195776 ≠ 1
      reduce_mod_char
      decide

theorem prime_11435551752193 : Nat.Prime 11435551752193 := by
  refine lucas_from_factors 11435551752193 11 [(2, 26), (3, 1), (79, 1), (719, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 11435551752193) ^ 11435551752192 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 11435551752193) ^ 5717775876096 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 11435551752193) ^ 3811850584064 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 11435551752193) ^ 144753819648 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 11435551752193) ^ 15904800768 ≠ 1
      reduce_mod_char
      decide

theorem prime_13136358801409 : Nat.Prime 13136358801409 := by
  refine lucas_from_factors 13136358801409 11 [(2, 26), (3, 1), (71, 1), (919, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 13136358801409) ^ 13136358801408 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 13136358801409) ^ 6568179400704 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 13136358801409) ^ 4378786267136 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 13136358801409) ^ 185019138048 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 13136358801409) ^ 14294188032 ≠ 1
      reduce_mod_char
      decide

theorem prime_13714233229313 : Nat.Prime 13714233229313 := by
  refine lucas_from_factors 13714233229313 3 [(2, 27), (7, 1), (11, 1), (1327, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 13714233229313) ^ 13714233229312 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 13714233229313) ^ 6857116614656 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 13714233229313) ^ 1959176175616 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 13714233229313) ^ 1246748475392 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 13714233229313) ^ 10334765056 ≠ 1
      reduce_mod_char
      decide

theorem prime_14631208747009 : Nat.Prime 14631208747009 := by
  refine lucas_from_factors 14631208747009 17 [(2, 27), (3, 1), (7, 1), (29, 1), (179, 1)] (by decide) ?_ ?_
  · change (17 : ZMod 14631208747009) ^ 14631208747008 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 14631208747009) ^ 7315604373504 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 14631208747009) ^ 4877069582336 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 14631208747009) ^ 2090172678144 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 14631208747009) ^ 504524439552 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (17 : ZMod 14631208747009) ^ 81738596352 ≠ 1
      reduce_mod_char
      decide

theorem prime_15671463247873 : Nat.Prime 15671463247873 := by
  refine lucas_from_factors 15671463247873 5 [(2, 26), (3, 5), (31, 2)] (by decide) ?_ ?_
  · change (5 : ZMod 15671463247873) ^ 15671463247872 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 15671463247873) ^ 7835731623936 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 15671463247873) ^ 5223821082624 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (5 : ZMod 15671463247873) ^ 505531072512 ≠ 1
      reduce_mod_char
      decide

theorem prime_15887285354497 : Nat.Prime 15887285354497 := by
  refine lucas_from_factors 15887285354497 10 [(2, 26), (3, 1), (23, 1), (47, 1), (73, 1)] (by decide) ?_ ?_
  · change (10 : ZMod 15887285354497) ^ 15887285354496 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 15887285354497) ^ 7943642677248 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 15887285354497) ^ 5295761784832 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 15887285354497) ^ 690751537152 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 15887285354497) ^ 338027347968 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (10 : ZMod 15887285354497) ^ 217634045952 ≠ 1
      reduce_mod_char
      decide

theorem prime_16632059527169 : Nat.Prime 16632059527169 := by
  refine lucas_from_factors 16632059527169 3 [(2, 26), (139, 1), (1783, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 16632059527169) ^ 16632059527168 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 16632059527169) ^ 8316029763584 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 16632059527169) ^ 119655104512 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 16632059527169) ^ 9328132096 ≠ 1
      reduce_mod_char
      decide

theorem prime_18742968844289 : Nat.Prime 18742968844289 := by
  refine lucas_from_factors 18742968844289 3 [(2, 28), (13, 1), (41, 1), (131, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 18742968844289) ^ 18742968844288 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 18742968844289) ^ 9371484422144 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 18742968844289) ^ 1441766834176 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 18742968844289) ^ 457145581568 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 18742968844289) ^ 143076098048 ≠ 1
      reduce_mod_char
      decide

theorem prime_18858127654913 : Nat.Prime 18858127654913 := by
  refine lucas_from_factors 18858127654913 3 [(2, 30), (7, 1), (13, 1), (193, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 18858127654913) ^ 18858127654912 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 18858127654913) ^ 9429063827456 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 18858127654913) ^ 2694018236416 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 18858127654913) ^ 1450625204224 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 18858127654913) ^ 97710505984 ≠ 1
      reduce_mod_char
      decide

theorem prime_20352910491649 : Nat.Prime 20352910491649 := by
  refine lucas_from_factors 20352910491649 11 [(2, 27), (3, 2), (7, 1), (29, 1), (83, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 20352910491649) ^ 20352910491648 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 20352910491649) ^ 10176455245824 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 20352910491649) ^ 6784303497216 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 20352910491649) ^ 2907558641664 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 20352910491649) ^ 701824499712 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 20352910491649) ^ 245215789056 ≠ 1
      reduce_mod_char
      decide

theorem prime_20481625292801 : Nat.Prime 20481625292801 := by
  refine lucas_from_factors 20481625292801 3 [(2, 30), (5, 2), (7, 1), (109, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 20481625292801) ^ 20481625292800 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 20481625292801) ^ 10240812646400 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 20481625292801) ^ 4096325058560 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 20481625292801) ^ 2925946470400 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 20481625292801) ^ 187904819200 ≠ 1
      reduce_mod_char
      decide

theorem prime_20487866417153 : Nat.Prime 20487866417153 := by
  refine lucas_from_factors 20487866417153 3 [(2, 26), (397, 1), (769, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 20487866417153) ^ 20487866417152 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 20487866417153) ^ 10243933208576 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 20487866417153) ^ 51606716416 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 20487866417153) ^ 26642219008 ≠ 1
      reduce_mod_char
      decide

theorem prime_20533097791489 : Nat.Prime 20533097791489 := by
  refine lucas_from_factors 20533097791489 7 [(2, 26), (3, 1), (79, 1), (1291, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 20533097791489) ^ 20533097791488 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 20533097791489) ^ 10266548895744 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 20533097791489) ^ 6844365930496 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 20533097791489) ^ 259912630272 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 20533097791489) ^ 15904800768 ≠ 1
      reduce_mod_char
      decide

theorem prime_22522271629313 : Nat.Prime 22522271629313 := by
  refine lucas_from_factors 22522271629313 3 [(2, 29), (7, 1), (13, 1), (461, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 22522271629313) ^ 22522271629312 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 22522271629313) ^ 11261135814656 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 22522271629313) ^ 3217467375616 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 22522271629313) ^ 1732482433024 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 22522271629313) ^ 48855252992 ≠ 1
      reduce_mod_char
      decide

theorem prime_23368849948673 : Nat.Prime 23368849948673 := by
  refine lucas_from_factors 23368849948673 3 [(2, 26), (31, 1), (47, 1), (239, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 23368849948673) ^ 23368849948672 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 23368849948673) ^ 11684424974336 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 23368849948673) ^ 753833869312 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 23368849948673) ^ 497209573376 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 23368849948673) ^ 97777614848 ≠ 1
      reduce_mod_char
      decide

theorem prime_27527183597569 : Nat.Prime 27527183597569 := by
  refine lucas_from_factors 27527183597569 7 [(2, 26), (3, 1), (73, 1), (1873, 1)] (by decide) ?_ ?_
  · change (7 : ZMod 27527183597569) ^ 27527183597568 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 27527183597569) ^ 13763591798784 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 27527183597569) ^ 9175727865856 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 27527183597569) ^ 377084706816 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (7 : ZMod 27527183597569) ^ 14696841216 ≠ 1
      reduce_mod_char
      decide

theorem prime_30296095326209 : Nat.Prime 30296095326209 := by
  refine lucas_from_factors 30296095326209 3 [(2, 26), (347, 1), (1301, 1)] (by decide) ?_ ?_
  · change (3 : ZMod 30296095326209) ^ 30296095326208 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 30296095326209) ^ 15148047663104 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 30296095326209) ^ 87308632064 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (3 : ZMod 30296095326209) ^ 23286775808 ≠ 1
      reduce_mod_char
      decide

theorem prime_30949735661569 : Nat.Prime 30949735661569 := by
  refine lucas_from_factors 30949735661569 11 [(2, 26), (3, 3), (19, 1), (29, 1), (31, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 30949735661569) ^ 30949735661568 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 30949735661569) ^ 15474867830784 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 30949735661569) ^ 10316578553856 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 30949735661569) ^ 1628933455872 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 30949735661569) ^ 1067232264192 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 30949735661569) ^ 998378569728 ≠ 1
      reduce_mod_char
      decide

theorem prime_32470556737537 : Nat.Prime 32470556737537 := by
  refine lucas_from_factors 32470556737537 11 [(2, 26), (3, 2), (37, 1), (1453, 1)] (by decide) ?_ ?_
  · change (11 : ZMod 32470556737537) ^ 32470556737536 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 32470556737537) ^ 16235278368768 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 32470556737537) ^ 10823518912512 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 32470556737537) ^ 877582614528 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (11 : ZMod 32470556737537) ^ 22347251712 ≠ 1
      reduce_mod_char
      decide

theorem prime_32549275435009 : Nat.Prime 32549275435009 := by
  refine lucas_from_factors 32549275435009 13 [(2, 27), (3, 1), (229, 1), (353, 1)] (by decide) ?_ ?_
  · change (13 : ZMod 32549275435009) ^ 32549275435008 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 32549275435009) ^ 16274637717504 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 32549275435009) ^ 10849758478336 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 32549275435009) ^ 142136573952 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨(by norm_num), ?_⟩
      change (13 : ZMod 32549275435009) ^ 92207579136 ≠ 1
      reduce_mod_char
      decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem excluded {P : Finset ℕ} {t : ℕ}
    (ledger : ¬ 3^8 ∣ ∏ p ∈ P, (p+1))
    (fixed : 547 ∈ P) (sealed : ∀ p ∈ P, ¬ 547 ∣ p+1)
    (seed : ∀ q d : ℕ, q.Prime → q ≠ 2 → q ≠ 3 →
      (2 : ZMod q) ^ (2^24*d) + 1 = 0 → d ∣ t → q ∈ P)
    (step : ∀ r p : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → p ∈ P → r ∣ p+1 → r ∈ P)
    (unique : ∀ r p q : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → p ∈ P → q ∈ P →
      r ∣ p+1 → r ∣ q+1 → p = q)
    (square : ∀ r p : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → p ∈ P → ¬ r*r ∣ p+1) :
    ∀ d ∈ ([5, 11, 13, 17, 23, 41, 43, 59, 63, 71, 87, 97, 107, 131, 139,
        147, 159, 161, 199, 219, 227, 239, 263, 277, 279, 281, 307, 309, 311, 317,
        327, 331, 361, 379, 397, 399, 401, 421, 461, 467, 487, 489, 499, 503, 509,
        513, 519, 537, 551, 563, 599, 613, 623, 631, 641, 687, 691, 719, 739, 743,
        763, 769, 791, 807, 821, 823, 863, 909, 939, 961, 1033, 1041, 1043, 1059, 1073,
        1091, 1117, 1231, 1253, 1279, 1291, 1293, 1301, 1327, 1329, 1351, 1381, 1399, 1421, 1429,
        1453, 1457, 1473, 1511, 1559, 1601, 1609, 1619, 1621, 1637, 1691, 1697, 1707, 1721, 1733,
        1743, 1783, 1811, 1813, 1861, 1863, 1871, 1873, 1933] : List ℕ), ¬ d ∣ t := by
  intro d hd hdiv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have a1825696645121 : 1825696645121 ∈ P := seed 1825696645121 5 prime_1825696645121 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a2113 : 2113 ∈ P := step 2113 1825696645121 (by norm_num) (by decide) (by decide) a1825696645121 (by decide)
    exact (by decide : 1825696645121 ≠ 2113) (unique 7 1825696645121 2113 (by norm_num) (by decide) (by decide) a1825696645121 a2113 (by decide) (by decide))
  · have a242866978817 : 242866978817 ∈ P := seed 242866978817 11 prime_242866978817 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a5869 : 5869 ∈ P := step 5869 242866978817 (by norm_num) (by decide) (by decide) a242866978817 (by decide)
    have a587 : 587 ∈ P := step 587 5869 (by norm_num) (by decide) (by decide) a5869 (by decide)
    exact square 7 587 (by norm_num) (by decide) (by decide) a587 (by decide)
  · have a3489660929 : 3489660929 ∈ P := seed 3489660929 13 prime_3489660929 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact square 7 3489660929 (by norm_num) (by decide) (by decide) a3489660929 (by decide)
  · have a2281701377 : 2281701377 ∈ P := seed 2281701377 17 prime_2281701377 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a34571233 : 34571233 ∈ P := step 34571233 2281701377 prime_34571233 (by decide) (by decide) a2281701377 (by decide)
    have a4051 : 4051 ∈ P := step 4051 34571233 (by norm_num) (by decide) (by decide) a34571233 (by decide)
    have a1013 : 1013 ∈ P := step 1013 4051 (by norm_num) (by decide) (by decide) a4051 (by decide)
    exact square 13 1013 (by norm_num) (by decide) (by decide) a1013 (by decide)
  · have a12348030977 : 12348030977 ∈ P := seed 12348030977 23 prime_12348030977 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a686001721 : 686001721 ∈ P := step 686001721 12348030977 prime_686001721 (by decide) (by decide) a12348030977 (by decide)
    have a49000123 : 49000123 ∈ P := step 49000123 686001721 prime_49000123 (by decide) (by decide) a686001721 (by decide)
    have a3851 : 3851 ∈ P := step 3851 49000123 (by norm_num) (by decide) (by decide) a49000123 (by decide)
    have a107 : 107 ∈ P := step 107 3851 (by norm_num) (by decide) (by decide) a3851 (by decide)
    have a547 : 547 ∈ P := fixed
    have a137 : 137 ∈ P := step 137 547 (by norm_num) (by decide) (by decide) a547 (by decide)
    exact impossible_four_donors a12348030977 a3851 a107 a137 ledger
  · have a7263863439361 : 7263863439361 ∈ P := seed 7263863439361 41 prime_7263863439361 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a149 : 149 ∈ P := step 149 7263863439361 (by norm_num) (by decide) (by decide) a7263863439361 (by decide)
    exact square 5 149 (by norm_num) (by decide) (by decide) a149 (by decide)
  · have a547 : 547 ∈ P := fixed
    have a137 : 137 ∈ P := step 137 547 (by norm_num) (by decide) (by decide) a547 (by decide)
    have a2885681153 : 2885681153 ∈ P := seed 2885681153 43 prime_2885681153 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact (by decide : 137 ≠ 2885681153) (unique 23 137 2885681153 (by norm_num) (by decide) (by decide) a137 a2885681153 (by decide) (by decide))
  · have a1231380545537 : 1231380545537 ∈ P := seed 1231380545537 59 prime_1231380545537 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a316753838081 : 316753838081 ∈ P := seed 316753838081 59 prime_316753838081 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact (by decide : 1231380545537 ≠ 316753838081) (unique 11 1231380545537 316753838081 (by norm_num) (by decide) (by decide) a1231380545537 a316753838081 (by decide) (by decide))
  · have a88785027073 : 88785027073 ∈ P := seed 88785027073 63 prime_88785027073 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a439529837 : 439529837 ∈ P := step 439529837 88785027073 prime_439529837 (by decide) (by decide) a88785027073 (by decide)
    exact square 11 439529837 (by norm_num) (by decide) (by decide) a439529837 (by decide)
  · have a13136358801409 : 13136358801409 ∈ P := seed 13136358801409 71 prime_13136358801409 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a101048913857 : 101048913857 ∈ P := step 101048913857 13136358801409 prime_101048913857 (by decide) (by decide) a13136358801409 (by decide)
    have a16841485643 : 16841485643 ∈ P := step 16841485643 101048913857 prime_16841485643 (by decide) (by decide) a101048913857 (by decide)
    have a8112469 : 8112469 ∈ P := step 8112469 16841485643 prime_8112469 (by decide) (by decide) a16841485643 (by decide)
    have a2887 : 2887 ∈ P := step 2887 8112469 (by norm_num) (by decide) (by decide) a8112469 (by decide)
    exact square 19 2887 (by norm_num) (by decide) (by decide) a2887 (by decide)
  · have a5645801619457 : 5645801619457 ∈ P := seed 5645801619457 87 prime_5645801619457 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a5838471169 : 5838471169 ∈ P := seed 5838471169 87 prime_5838471169 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact (by decide : 5645801619457 ≠ 5838471169) (unique 7 5645801619457 5838471169 (by norm_num) (by decide) (by decide) a5645801619457 a5838471169 (by decide) (by decide))
  · have a5005851492353 : 5005851492353 ∈ P := seed 5005851492353 97 prime_5005851492353 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a9374253731 : 9374253731 ∈ P := step 9374253731 5005851492353 prime_9374253731 (by decide) (by decide) a5005851492353 (by decide)
    have a260395937 : 260395937 ∈ P := step 260395937 9374253731 prime_260395937 (by decide) (by decide) a9374253731 (by decide)
    have a438377 : 438377 ∈ P := step 438377 260395937 prime_438377 (by decide) (by decide) a260395937 (by decide)
    have a73063 : 73063 ∈ P := step 73063 438377 prime_73063 (by decide) (by decide) a438377 (by decide)
    have a9133 : 9133 ∈ P := step 9133 73063 (by norm_num) (by decide) (by decide) a73063 (by decide)
    have a4567 : 4567 ∈ P := step 4567 9133 (by norm_num) (by decide) (by decide) a9133 (by decide)
    have a571 : 571 ∈ P := step 571 4567 (by norm_num) (by decide) (by decide) a4567 (by decide)
    exact (by decide : 260395937 ≠ 571) (unique 11 260395937 571 (by norm_num) (by decide) (by decide) a260395937 a571 (by decide) (by decide))
  · have a547 : 547 ∈ P := fixed
    have a137 : 137 ∈ P := step 137 547 (by norm_num) (by decide) (by decide) a547 (by decide)
    have a603174469633 : 603174469633 ∈ P := seed 603174469633 107 prime_603174469633 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a76370533 : 76370533 ∈ P := step 76370533 603174469633 prime_76370533 (by decide) (by decide) a603174469633 (by decide)
    exact (by decide : 137 ≠ 76370533) (unique 23 137 76370533 (by norm_num) (by decide) (by decide) a137 a76370533 (by decide) (by decide))
  · have a18742968844289 : 18742968844289 ∈ P := seed 18742968844289 131 prime_18742968844289 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a4349 : 4349 ∈ P := step 4349 18742968844289 (by norm_num) (by decide) (by decide) a18742968844289 (by decide)
    exact square 5 4349 (by norm_num) (by decide) (by decide) a4349 (by decide)
  · have a195890774017 : 195890774017 ∈ P := seed 195890774017 139 prime_195890774017 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a97945387009 : 97945387009 ∈ P := step 97945387009 195890774017 prime_97945387009 (by decide) (by decide) a195890774017 (by decide)
    have a1410707 : 1410707 ∈ P := step 1410707 97945387009 prime_1410707 (by decide) (by decide) a97945387009 (by decide)
    have a9043 : 9043 ∈ P := step 9043 1410707 (by norm_num) (by decide) (by decide) a1410707 (by decide)
    have a19 : 19 ∈ P := step 19 9043 (by norm_num) (by decide) (by decide) a9043 (by decide)
    exact (by decide : 97945387009 ≠ 19) (unique 5 97945387009 19 (by norm_num) (by decide) (by decide) a97945387009 a19 (by decide) (by decide))
  · have a9865003009 : 9865003009 ∈ P := seed 9865003009 147 prime_9865003009 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a986500301 : 986500301 ∈ P := step 986500301 9865003009 prime_986500301 (by decide) (by decide) a9865003009 (by decide)
    have a164416717 : 164416717 ∈ P := step 164416717 986500301 prime_164416717 (by decide) (by decide) a986500301 (by decide)
    have a29 : 29 ∈ P := step 29 164416717 (by norm_num) (by decide) (by decide) a164416717 (by decide)
    exact (by decide : 9865003009 ≠ 29) (unique 5 9865003009 29 (by norm_num) (by decide) (by decide) a9865003009 a29 (by decide) (by decide))
  · have a1717919809537 : 1717919809537 ∈ P := seed 1717919809537 159 prime_1717919809537 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a199 : 199 ∈ P := step 199 1717919809537 (by norm_num) (by decide) (by decide) a1717919809537 (by decide)
    exact square 5 199 (by norm_num) (by decide) (by decide) a199 (by decide)
  · have a547 : 547 ∈ P := fixed
    have a137 : 137 ∈ P := step 137 547 (by norm_num) (by decide) (by decide) a547 (by decide)
    have a1620679065601 : 1620679065601 ∈ P := seed 1620679065601 161 prime_1620679065601 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a643 : 643 ∈ P := step 643 1620679065601 (by norm_num) (by decide) (by decide) a1620679065601 (by decide)
    exact (by decide : 137 ≠ 643) (unique 23 137 643 (by norm_num) (by decide) (by decide) a137 a643 (by decide) (by decide))
  · have a3445503295489 : 3445503295489 ∈ P := seed 3445503295489 199 prime_3445503295489 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a19 : 19 ∈ P := step 19 3445503295489 (by norm_num) (by decide) (by decide) a3445503295489 (by decide)
    exact (by decide : 3445503295489 ≠ 19) (unique 5 3445503295489 19 (by norm_num) (by decide) (by decide) a3445503295489 a19 (by decide) (by decide))
  · have a15887285354497 : 15887285354497 ∈ P := seed 15887285354497 219 prime_15887285354497 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a1549 : 1549 ∈ P := step 1549 15887285354497 (by norm_num) (by decide) (by decide) a15887285354497 (by decide)
    exact square 5 1549 (by norm_num) (by decide) (by decide) a1549 (by decide)
  · have a547 : 547 ∈ P := fixed
    have a137 : 137 ∈ P := step 137 547 (by norm_num) (by decide) (by decide) a547 (by decide)
    have a91402272769 : 91402272769 ∈ P := seed 91402272769 227 prime_91402272769 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a9140227277 : 9140227277 ∈ P := step 9140227277 91402272769 prime_9140227277 (by decide) (by decide) a91402272769 (by decide)
    exact (by decide : 137 ≠ 9140227277) (unique 23 137 9140227277 (by norm_num) (by decide) (by decide) a137 a9140227277 (by decide) (by decide))
  · have a547 : 547 ∈ P := fixed
    have a769872887809 : 769872887809 ∈ P := seed 769872887809 239 prime_769872887809 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact (by decide : 547 ≠ 769872887809) (unique 137 547 769872887809 (by norm_num) (by decide) (by decide) a547 a769872887809 (by decide) (by decide))
  · have a194145943553 : 194145943553 ∈ P := seed 194145943553 263 prime_194145943553 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a381221 : 381221 ∈ P := step 381221 194145943553 prime_381221 (by decide) (by decide) a194145943553 (by decide)
    have a21179 : 21179 ∈ P := step 21179 381221 (by norm_num) (by decide) (by decide) a381221 (by decide)
    have a353 : 353 ∈ P := step 353 21179 (by norm_num) (by decide) (by decide) a21179 (by decide)
    have a59 : 59 ∈ P := step 59 353 (by norm_num) (by decide) (by decide) a353 (by decide)
    exact (by decide : 21179 ≠ 59) (unique 5 21179 59 (by norm_num) (by decide) (by decide) a21179 a59 (by decide) (by decide))
  · have a547 : 547 ∈ P := fixed
    have a137 : 137 ∈ P := step 137 547 (by norm_num) (by decide) (by decide) a547 (by decide)
    have a1003814387713 : 1003814387713 ∈ P := seed 1003814387713 277 prime_1003814387713 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a6724463 : 6724463 ∈ P := step 6724463 1003814387713 prime_6724463 (by decide) (by decide) a1003814387713 (by decide)
    exact (by decide : 137 ≠ 6724463) (unique 23 137 6724463 (by norm_num) (by decide) (by decide) a137 a6724463 (by decide) (by decide))
  · have a15671463247873 : 15671463247873 ∈ P := seed 15671463247873 279 prime_15671463247873 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a7859617 : 7859617 ∈ P := step 7859617 15671463247873 prime_7859617 (by decide) (by decide) a15671463247873 (by decide)
    exact (by decide : 15671463247873 ≠ 7859617) (unique 73 15671463247873 7859617 (by norm_num) (by decide) (by decide) a15671463247873 a7859617 (by decide) (by decide))
  · have a452582178817 : 452582178817 ∈ P := seed 452582178817 281 prime_452582178817 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a137387 : 137387 ∈ P := step 137387 452582178817 prime_137387 (by decide) (by decide) a452582178817 (by decide)
    exact square 107 137387 (by norm_num) (by decide) (by decide) a137387 (by decide)
  · have a20602421249 : 20602421249 ∈ P := seed 20602421249 307 prime_20602421249 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact square 5 20602421249 (by norm_num) (by decide) (by decide) a20602421249 (by decide)
  · have a2115137175553 : 2115137175553 ∈ P := seed 2115137175553 309 prime_2115137175553 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a15340643 : 15340643 ∈ P := step 15340643 2115137175553 prime_15340643 (by decide) (by decide) a2115137175553 (by decide)
    have a349 : 349 ∈ P := step 349 15340643 (by norm_num) (by decide) (by decide) a15340643 (by decide)
    exact square 5 349 (by norm_num) (by decide) (by decide) a349 (by decide)
  · have a980930265089 : 980930265089 ∈ P := seed 980930265089 311 prime_980930265089 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a32697675503 : 32697675503 ∈ P := step 32697675503 980930265089 prime_32697675503 (by decide) (by decide) a980930265089 (by decide)
    have a4679 : 4679 ∈ P := step 4679 32697675503 (by norm_num) (by decide) (by decide) a32697675503 (by decide)
    exact (by decide : 980930265089 ≠ 4679) (unique 5 980930265089 4679 (by norm_num) (by decide) (by decide) a980930265089 a4679 (by decide) (by decide))
  · have a547 : 547 ∈ P := fixed
    have a137 : 137 ∈ P := step 137 547 (by norm_num) (by decide) (by decide) a547 (by decide)
    have a2850650324993 : 2850650324993 ∈ P := seed 2850650324993 317 prime_2850650324993 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact (by decide : 137 ≠ 2850650324993) (unique 23 137 2850650324993 (by norm_num) (by decide) (by decide) a137 a2850650324993 (by decide) (by decide))
  · have a1777512480769 : 1777512480769 ∈ P := seed 1777512480769 327 prime_1777512480769 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact square 13 1777512480769 (by norm_num) (by decide) (by decide) a1777512480769 (by decide)
  · have a88852135937 : 88852135937 ∈ P := seed 88852135937 331 prime_88852135937 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a6910261 : 6910261 ∈ P := step 6910261 88852135937 prime_6910261 (by decide) (by decide) a88852135937 (by decide)
    exact square 19 6910261 (by norm_num) (by decide) (by decide) a6910261 (by decide)
  · have a96905199617 : 96905199617 ∈ P := seed 96905199617 361 prime_96905199617 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a65099 : 65099 ∈ P := step 65099 96905199617 prime_65099 (by decide) (by decide) a96905199617 (by decide)
    exact square 5 65099 (by norm_num) (by decide) (by decide) a65099 (by decide)
  · have a25434259457 : 25434259457 ∈ P := seed 25434259457 379 prime_25434259457 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a98582401 : 98582401 ∈ P := step 98582401 25434259457 prime_98582401 (by decide) (by decide) a25434259457 (by decide)
    exact (by decide : 25434259457 ≠ 98582401) (unique 43 25434259457 98582401 (by norm_num) (by decide) (by decide) a25434259457 a98582401 (by decide) (by decide))
  · have a4156186165249 : 4156186165249 ∈ P := seed 4156186165249 397 prime_4156186165249 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact square 5 4156186165249 (by norm_num) (by decide) (by decide) a4156186165249 (by decide)
  · have a547 : 547 ∈ P := fixed
    have a80329310209 : 80329310209 ∈ P := seed 80329310209 399 prime_80329310209 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact (by decide : 547 ≠ 80329310209) (unique 137 547 80329310209 (by norm_num) (by decide) (by decide) a547 a80329310209 (by decide) (by decide))
  · have a3713670316033 : 3713670316033 ∈ P := seed 3713670316033 401 prime_3713670316033 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a265262165431 : 265262165431 ∈ P := step 265262165431 3713670316033 prime_265262165431 (by decide) (by decide) a3713670316033 (by decide)
    have a83 : 83 ∈ P := step 83 265262165431 (by norm_num) (by decide) (by decide) a265262165431 (by decide)
    exact (by decide : 3713670316033 ≠ 83) (unique 7 3713670316033 83 (by norm_num) (by decide) (by decide) a3713670316033 a83 (by decide) (by decide))
  · have a8306332532737 : 8306332532737 ∈ P := seed 8306332532737 421 prime_8306332532737 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a4153166266369 : 4153166266369 ∈ P := step 4153166266369 8306332532737 prime_4153166266369 (by decide) (by decide) a8306332532737 (by decide)
    have a1069 : 1069 ∈ P := step 1069 4153166266369 (by norm_num) (by decide) (by decide) a4153166266369 (by decide)
    exact (by decide : 4153166266369 ≠ 1069) (unique 5 4153166266369 1069 (by norm_num) (by decide) (by decide) a4153166266369 a1069 (by decide) (by decide))
  · have a22522271629313 : 22522271629313 ∈ P := seed 22522271629313 461 prime_22522271629313 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a59 : 59 ∈ P := step 59 22522271629313 (by norm_num) (by decide) (by decide) a22522271629313 (by decide)
    have a63622236241 : 63622236241 ∈ P := step 63622236241 22522271629313 prime_63622236241 (by decide) (by decide) a22522271629313 (by decide)
    have a308845807 : 308845807 ∈ P := step 308845807 63622236241 prime_308845807 (by decide) (by decide) a63622236241 (by decide)
    have a16829 : 16829 ∈ P := step 16829 308845807 (by norm_num) (by decide) (by decide) a308845807 (by decide)
    exact (by decide : 59 ≠ 16829) (unique 5 59 16829 (by norm_num) (by decide) (by decide) a59 a16829 (by decide) (by decide))
  · have a156699197441 : 156699197441 ∈ P := seed 156699197441 467 prime_156699197441 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a398039 : 398039 ∈ P := step 398039 156699197441 prime_398039 (by decide) (by decide) a156699197441 (by decide)
    have a21871 : 21871 ∈ P := step 21871 156699197441 (by norm_num) (by decide) (by decide) a156699197441 (by decide)
    have a1367 : 1367 ∈ P := step 1367 21871 (by norm_num) (by decide) (by decide) a21871 (by decide)
    have a19 : 19 ∈ P := step 19 1367 (by norm_num) (by decide) (by decide) a1367 (by decide)
    exact (by decide : 398039 ≠ 19) (unique 5 398039 19 (by norm_num) (by decide) (by decide) a398039 a19 (by decide) (by decide))
  · have a32682016769 : 32682016769 ∈ P := seed 32682016769 487 prime_32682016769 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a2679925374977 : 2679925374977 ∈ P := seed 2679925374977 487 prime_2679925374977 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a446654229163 : 446654229163 ∈ P := step 446654229163 2679925374977 prime_446654229163 (by decide) (by decide) a2679925374977 (by decide)
    exact (by decide : 32682016769 ≠ 446654229163) (unique 13 32682016769 446654229163 (by norm_num) (by decide) (by decide) a32682016769 a446654229163 (by decide) (by decide))
  · have a98448703489 : 98448703489 ∈ P := seed 98448703489 489 prime_98448703489 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact square 19 98448703489 (by norm_num) (by decide) (by decide) a98448703489 (by decide)
  · have a3114321051649 : 3114321051649 ∈ P := seed 3114321051649 499 prime_3114321051649 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact square 5 3114321051649 (by norm_num) (by decide) (by decide) a3114321051649 (by decide)
  · have a168778792961 : 168778792961 ∈ P := seed 168778792961 503 prime_168778792961 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a199 : 199 ∈ P := step 199 168778792961 (by norm_num) (by decide) (by decide) a168778792961 (by decide)
    exact square 5 199 (by norm_num) (by decide) (by decide) a199 (by decide)
  · have a785643470849 : 785643470849 ∈ P := seed 785643470849 509 prime_785643470849 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact square 5 785643470849 (by norm_num) (by decide) (by decide) a785643470849 (by decide)
  · have a34426847233 : 34426847233 ∈ P := seed 34426847233 513 prime_34426847233 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a149 : 149 ∈ P := step 149 34426847233 (by norm_num) (by decide) (by decide) a34426847233 (by decide)
    exact square 5 149 (by norm_num) (by decide) (by decide) a149 (by decide)
  · have a592101507073 : 592101507073 ∈ P := seed 592101507073 519 prime_592101507073 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact square 7 592101507073 (by norm_num) (by decide) (by decide) a592101507073 (by decide)
  · have a10703125610497 : 10703125610497 ∈ P := seed 10703125610497 537 prime_10703125610497 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a52985770349 : 52985770349 ∈ P := step 52985770349 10703125610497 prime_52985770349 (by decide) (by decide) a10703125610497 (by decide)
    exact square 5 52985770349 (by norm_num) (by decide) (by decide) a52985770349 (by decide)
  · have a30949735661569 : 30949735661569 ∈ P := seed 30949735661569 551 prime_30949735661569 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a97 : 97 ∈ P := step 97 30949735661569 (by norm_num) (by decide) (by decide) a30949735661569 (by decide)
    exact square 7 97 (by norm_num) (by decide) (by decide) a97 (by decide)
  · have a3173712396289 : 3173712396289 ∈ P := seed 3173712396289 563 prime_3173712396289 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a370537 : 370537 ∈ P := step 370537 3173712396289 prime_370537 (by decide) (by decide) a3173712396289 (by decide)
    exact square 7 370537 (by norm_num) (by decide) (by decide) a370537 (by decide)
  · have a1447135543297 : 1447135543297 ∈ P := seed 1447135543297 599 prime_1447135543297 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a56674847 : 56674847 ∈ P := step 56674847 1447135543297 prime_56674847 (by decide) (by decide) a1447135543297 (by decide)
    have a590363 : 590363 ∈ P := step 590363 56674847 prime_590363 (by decide) (by decide) a56674847 (by decide)
    exact square 23 590363 (by norm_num) (by decide) (by decide) a590363 (by decide)
  · have a41137733633 : 41137733633 ∈ P := seed 41137733633 613 prime_41137733633 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a6856288939 : 6856288939 ∈ P := step 6856288939 41137733633 prime_6856288939 (by decide) (by decide) a41137733633 (by decide)
    have a7972429 : 7972429 ∈ P := step 7972429 6856288939 prime_7972429 (by decide) (by decide) a6856288939 (by decide)
    have a97 : 97 ∈ P := step 97 7972429 (by norm_num) (by decide) (by decide) a7972429 (by decide)
    exact square 7 97 (by norm_num) (by decide) (by decide) a97 (by decide)
  · have a585323511809 : 585323511809 ∈ P := seed 585323511809 623 prime_585323511809 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a19510783727 : 19510783727 ∈ P := step 19510783727 585323511809 prime_19510783727 (by decide) (by decide) a585323511809 (by decide)
    have a1999 : 1999 ∈ P := step 1999 19510783727 (by norm_num) (by decide) (by decide) a19510783727 (by decide)
    exact square 5 1999 (by norm_num) (by decide) (by decide) a1999 (by decide)
  · have a10967534534657 : 10967534534657 ∈ P := seed 10967534534657 631 prime_10967534534657 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a13 : 13 ∈ P := step 13 10967534534657 (by norm_num) (by decide) (by decide) a10967534534657 (by decide)
    have a13492891 : 13492891 ∈ P := step 13492891 10967534534657 prime_13492891 (by decide) (by decide) a10967534534657 (by decide)
    exact (by decide : 13 ≠ 13492891) (unique 7 13 13492891 (by norm_num) (by decide) (by decide) a13 a13492891 (by decide) (by decide))
  · have a344134254593 : 344134254593 ∈ P := seed 344134254593 641 prime_344134254593 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a98081 : 98081 ∈ P := step 98081 344134254593 prime_98081 (by decide) (by decide) a344134254593 (by decide)
    have a5449 : 5449 ∈ P := step 5449 98081 (by norm_num) (by decide) (by decide) a98081 (by decide)
    exact square 5 5449 (by norm_num) (by decide) (by decide) a5449 (by decide)
  · have a32549275435009 : 32549275435009 ∈ P := seed 32549275435009 687 prime_32549275435009 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a9066650539 : 9066650539 ∈ P := step 9066650539 32549275435009 prime_9066650539 (by decide) (by decide) a32549275435009 (by decide)
    exact (by decide : 32549275435009 ≠ 9066650539) (unique 5 32549275435009 9066650539 (by norm_num) (by decide) (by decide) a32549275435009 a9066650539 (by decide) (by decide))
  · have a185488900097 : 185488900097 ∈ P := seed 185488900097 691 prime_185488900097 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a9403 : 9403 ∈ P := step 9403 185488900097 (by norm_num) (by decide) (by decide) a185488900097 (by decide)
    have a2351 : 2351 ∈ P := step 2351 9403 (by norm_num) (by decide) (by decide) a9403 (by decide)
    exact square 7 2351 (by norm_num) (by decide) (by decide) a2351 (by decide)
  · have a11435551752193 : 11435551752193 ∈ P := seed 11435551752193 719 prime_11435551752193 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a1122757 : 1122757 ∈ P := step 1122757 11435551752193 prime_1122757 (by decide) (by decide) a11435551752193 (by decide)
    have a199 : 199 ∈ P := step 199 1122757 (by norm_num) (by decide) (by decide) a1122757 (by decide)
    exact square 5 199 (by norm_num) (by decide) (by decide) a199 (by decide)
  · have a2082924920833 : 2082924920833 ∈ P := seed 2082924920833 739 prime_2082924920833 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a24220057219 : 24220057219 ∈ P := step 24220057219 2082924920833 prime_24220057219 (by decide) (by decide) a2082924920833 (by decide)
    have a11731 : 11731 ∈ P := step 11731 24220057219 (by norm_num) (by decide) (by decide) a24220057219 (by decide)
    have a419 : 419 ∈ P := step 419 11731 (by norm_num) (by decide) (by decide) a11731 (by decide)
    exact (by decide : 24220057219 ≠ 419) (unique 5 24220057219 419 (by norm_num) (by decide) (by decide) a24220057219 a419 (by decide) (by decide))
  · have a747928289281 : 747928289281 ∈ P := seed 747928289281 743 prime_747928289281 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a373964144641 : 373964144641 ∈ P := step 373964144641 747928289281 prime_373964144641 (by decide) (by decide) a747928289281 (by decide)
    have a6899 : 6899 ∈ P := step 6899 373964144641 (by norm_num) (by decide) (by decide) a373964144641 (by decide)
    exact square 5 6899 (by norm_num) (by decide) (by decide) a6899 (by decide)
  · have a547 : 547 ∈ P := fixed
    have a20481625292801 : 20481625292801 ∈ P := seed 20481625292801 763 prime_20481625292801 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact (by decide : 547 ≠ 20481625292801) (unique 137 547 20481625292801 (by norm_num) (by decide) (by decide) a547 a20481625292801 (by decide) (by decide))
  · have a20487866417153 : 20487866417153 ∈ P := seed 20487866417153 769 prime_20487866417153 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a42156103739 : 42156103739 ∈ P := step 42156103739 20487866417153 prime_42156103739 (by decide) (by decide) a20487866417153 (by decide)
    have a9895799 : 9895799 ∈ P := step 9895799 42156103739 prime_9895799 (by decide) (by decide) a42156103739 (by decide)
    exact square 5 9895799 (by norm_num) (by decide) (by decide) a9895799 (by decide)
  · have a106166222849 : 106166222849 ∈ P := seed 106166222849 791 prime_106166222849 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact square 5 106166222849 (by norm_num) (by decide) (by decide) a106166222849 (by decide)
  · have a54156853249 : 54156853249 ∈ P := seed 54156853249 807 prime_54156853249 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact square 5 54156853249 (by norm_num) (by decide) (by decide) a54156853249 (by decide)
  · have a165289132033 : 165289132033 ∈ P := seed 165289132033 821 prime_165289132033 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a44041 : 44041 ∈ P := step 44041 165289132033 prime_44041 (by decide) (by decide) a165289132033 (by decide)
    exact square 19 44041 (by norm_num) (by decide) (by decide) a44041 (by decide)
  · have a547 : 547 ∈ P := fixed
    have a55230595073 : 55230595073 ∈ P := seed 55230595073 823 prime_55230595073 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a3068366393 : 3068366393 ∈ P := step 3068366393 55230595073 prime_3068366393 (by decide) (by decide) a55230595073 (by decide)
    have a8219 : 8219 ∈ P := step 8219 3068366393 (by norm_num) (by decide) (by decide) a3068366393 (by decide)
    exact (by decide : 547 ≠ 8219) (unique 137 547 8219 (by norm_num) (by decide) (by decide) a547 a8219 (by decide) (by decide))
  · have a173744848897 : 173744848897 ∈ P := seed 173744848897 863 prime_173744848897 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a967 : 967 ∈ P := step 967 173744848897 (by norm_num) (by decide) (by decide) a173744848897 (by decide)
    exact square 11 967 (by norm_num) (by decide) (by decide) a967 (by decide)
  · have a183005872129 : 183005872129 ∈ P := seed 183005872129 909 prime_183005872129 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a590341523 : 590341523 ∈ P := step 590341523 183005872129 prime_590341523 (by decide) (by decide) a183005872129 (by decide)
    have a2893831 : 2893831 ∈ P := step 2893831 590341523 prime_2893831 (by decide) (by decide) a590341523 (by decide)
    have a59 : 59 ∈ P := step 59 2893831 (by norm_num) (by decide) (by decide) a2893831 (by decide)
    exact (by decide : 183005872129 ≠ 59) (unique 5 183005872129 59 (by norm_num) (by decide) (by decide) a183005872129 a59 (by decide) (by decide))
  · have a126030446593 : 126030446593 ∈ P := seed 126030446593 939 prime_126030446593 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a285136757 : 285136757 ∈ P := step 285136757 126030446593 prime_285136757 (by decide) (by decide) a126030446593 (by decide)
    have a29 : 29 ∈ P := step 29 285136757 (by norm_num) (by decide) (by decide) a285136757 (by decide)
    have a546239 : 546239 ∈ P := step 546239 285136757 prime_546239 (by decide) (by decide) a285136757 (by decide)
    exact (by decide : 29 ≠ 546239) (unique 5 29 546239 (by norm_num) (by decide) (by decide) a29 a546239 (by decide) (by decide))
  · have a2902122823681 : 2902122823681 ∈ P := seed 2902122823681 961 prime_2902122823681 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a165287779 : 165287779 ∈ P := step 165287779 2902122823681 prime_165287779 (by decide) (by decide) a2902122823681 (by decide)
    exact square 7 165287779 (by norm_num) (by decide) (by decide) a165287779 (by decide)
  · have a69323456513 : 69323456513 ∈ P := seed 69323456513 1033 prime_69323456513 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a1429 : 1429 ∈ P := step 1429 69323456513 (by norm_num) (by decide) (by decide) a69323456513 (by decide)
    exact (by decide : 69323456513 ≠ 1429) (unique 13 69323456513 1429 (by norm_num) (by decide) (by decide) a69323456513 a1429 (by decide) (by decide))
  · have a1746508185601 : 1746508185601 ∈ P := seed 1746508185601 1041 prime_1746508185601 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a2557 : 2557 ∈ P := step 2557 1746508185601 (by norm_num) (by decide) (by decide) a1746508185601 (by decide)
    have a1279 : 1279 ∈ P := step 1279 2557 (by norm_num) (by decide) (by decide) a2557 (by decide)
    have a6131 : 6131 ∈ P := step 6131 1746508185601 (by norm_num) (by decide) (by decide) a1746508185601 (by decide)
    have a73 : 73 ∈ P := step 73 6131 (by norm_num) (by decide) (by decide) a6131 (by decide)
    have a37 : 37 ∈ P := step 37 73 (by norm_num) (by decide) (by decide) a73 (by decide)
    have a19 : 19 ∈ P := step 19 37 (by norm_num) (by decide) (by decide) a37 (by decide)
    exact (by decide : 1279 ≠ 19) (unique 5 1279 19 (by norm_num) (by decide) (by decide) a1279 a19 (by decide) (by decide))
  · have a209983635457 : 209983635457 ∈ P := seed 209983635457 1043 prime_209983635457 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a1193 : 1193 ∈ P := step 1193 209983635457 (by norm_num) (by decide) (by decide) a209983635457 (by decide)
    have a199 : 199 ∈ P := step 199 1193 (by norm_num) (by decide) (by decide) a1193 (by decide)
    exact square 5 199 (by norm_num) (by decide) (by decide) a199 (by decide)
  · have a2203116896257 : 2203116896257 ∈ P := seed 2203116896257 1059 prime_2203116896257 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a552047 : 552047 ∈ P := step 552047 2203116896257 prime_552047 (by decide) (by decide) a2203116896257 (by decide)
    have a71068286977 : 71068286977 ∈ P := seed 71068286977 1059 prime_71068286977 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a13 : 13 ∈ P := step 13 71068286977 (by norm_num) (by decide) (by decide) a71068286977 (by decide)
    exact (by decide : 552047 ≠ 13) (unique 7 552047 13 (by norm_num) (by decide) (by decide) a552047 a13 (by decide) (by decide))
  · have a1512164032513 : 1512164032513 ∈ P := seed 1512164032513 1073 prime_1512164032513 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a241 : 241 ∈ P := step 241 1512164032513 (by norm_num) (by decide) (by decide) a1512164032513 (by decide)
    exact square 11 241 (by norm_num) (by decide) (by decide) a241 (by decide)
  · have a547 : 547 ∈ P := fixed
    have a137 : 137 ∈ P := step 137 547 (by norm_num) (by decide) (by decide) a547 (by decide)
    have a1098236559361 : 1098236559361 ∈ P := seed 1098236559361 1091 prime_1098236559361 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a2572091 : 2572091 ∈ P := step 2572091 1098236559361 prime_2572091 (by decide) (by decide) a1098236559361 (by decide)
    have a1931 : 1931 ∈ P := step 1931 2572091 (by norm_num) (by decide) (by decide) a2572091 (by decide)
    exact (by decide : 137 ≠ 1931) (unique 23 137 1931 (by norm_num) (by decide) (by decide) a137 a1931 (by decide) (by decide))
  · have a4572596666369 : 4572596666369 ∈ P := seed 4572596666369 1117 prime_4572596666369 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a4916770609 : 4916770609 ∈ P := step 4916770609 4572596666369 prime_4916770609 (by decide) (by decide) a4572596666369 (by decide)
    have a199 : 199 ∈ P := step 199 4916770609 (by norm_num) (by decide) (by decide) a4916770609 (by decide)
    exact square 5 199 (by norm_num) (by decide) (by decide) a199 (by decide)
  · have a5700159799297 : 5700159799297 ∈ P := seed 5700159799297 1231 prime_5700159799297 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a37 : 37 ∈ P := step 37 5700159799297 (by norm_num) (by decide) (by decide) a5700159799297 (by decide)
    have a19 : 19 ∈ P := step 19 37 (by norm_num) (by decide) (by decide) a37 (by decide)
    have a157 : 157 ∈ P := step 157 5700159799297 (by norm_num) (by decide) (by decide) a5700159799297 (by decide)
    have a79 : 79 ∈ P := step 79 157 (by norm_num) (by decide) (by decide) a157 (by decide)
    exact (by decide : 19 ≠ 79) (unique 5 19 79 (by norm_num) (by decide) (by decide) a19 a79 (by decide) (by decide))
  · have a14631208747009 : 14631208747009 ∈ P := seed 14631208747009 1253 prime_14631208747009 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a47197447571 : 47197447571 ∈ P := step 47197447571 14631208747009 prime_47197447571 (by decide) (by decide) a14631208747009 (by decide)
    exact square 19 47197447571 (by norm_num) (by decide) (by decide) a47197447571 (by decide)
  · have a2574967111681 : 2574967111681 ∈ P := seed 2574967111681 1279 prime_2574967111681 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact square 7 2574967111681 (by norm_num) (by decide) (by decide) a2574967111681 (by decide)
  · have a20533097791489 : 20533097791489 ∈ P := seed 20533097791489 1291 prime_20533097791489 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a111332743 : 111332743 ∈ P := step 111332743 20533097791489 prime_111332743 (by decide) (by decide) a20533097791489 (by decide)
    have a18097 : 18097 ∈ P := step 18097 111332743 (by norm_num) (by decide) (by decide) a111332743 (by decide)
    have a9049 : 9049 ∈ P := step 9049 18097 (by norm_num) (by decide) (by decide) a18097 (by decide)
    exact square 5 9049 (by norm_num) (by decide) (by decide) a9049 (by decide)
  · have a260315283457 : 260315283457 ∈ P := seed 260315283457 1293 prime_260315283457 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a557 : 557 ∈ P := step 557 260315283457 (by norm_num) (by decide) (by decide) a260315283457 (by decide)
    have a54559 : 54559 ∈ P := step 54559 260315283457 prime_54559 (by decide) (by decide) a260315283457 (by decide)
    exact (by decide : 557 ≠ 54559) (unique 31 557 54559 (by norm_num) (by decide) (by decide) a557 a54559 (by decide) (by decide))
  · have a30296095326209 : 30296095326209 ∈ P := seed 30296095326209 1301 prime_30296095326209 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a16718869 : 16718869 ∈ P := step 16718869 30296095326209 prime_16718869 (by decide) (by decide) a30296095326209 (by decide)
    exact (by decide : 30296095326209 ≠ 16718869) (unique 5 30296095326209 16718869 (by norm_num) (by decide) (by decide) a30296095326209 a16718869 (by decide) (by decide))
  · have a13714233229313 : 13714233229313 ∈ P := seed 13714233229313 1327 prime_13714233229313 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a761901846073 : 761901846073 ∈ P := step 761901846073 13714233229313 prime_761901846073 (by decide) (by decide) a13714233229313 (by decide)
    have a7417 : 7417 ∈ P := step 7417 761901846073 (by norm_num) (by decide) (by decide) a761901846073 (by decide)
    have a3709 : 3709 ∈ P := step 3709 7417 (by norm_num) (by decide) (by decide) a7417 (by decide)
    have a51361861 : 51361861 ∈ P := step 51361861 761901846073 prime_51361861 (by decide) (by decide) a761901846073 (by decide)
    have a1510643 : 1510643 ∈ P := step 1510643 51361861 prime_1510643 (by decide) (by decide) a51361861 (by decide)
    have a125887 : 125887 ∈ P := step 125887 1510643 prime_125887 (by decide) (by decide) a1510643 (by decide)
    exact (by decide : 3709 ≠ 125887) (unique 7 3709 125887 (by norm_num) (by decide) (by decide) a3709 a125887 (by decide) (by decide))
  · have a547 : 547 ∈ P := fixed
    have a137 : 137 ∈ P := step 137 547 (by norm_num) (by decide) (by decide) a547 (by decide)
    have a535126081537 : 535126081537 ∈ P := seed 535126081537 1329 prime_535126081537 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a367 : 367 ∈ P := step 367 535126081537 (by norm_num) (by decide) (by decide) a535126081537 (by decide)
    exact (by decide : 137 ≠ 367) (unique 23 137 367 (by norm_num) (by decide) (by decide) a137 a367 (by decide) (by decide))
  · have a18858127654913 : 18858127654913 ∈ P := seed 18858127654913 1351 prime_18858127654913 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a119503 : 119503 ∈ P := step 119503 18858127654913 prime_119503 (by decide) (by decide) a18858127654913 (by decide)
    have a97 : 97 ∈ P := step 97 119503 (by norm_num) (by decide) (by decide) a119503 (by decide)
    exact square 7 97 (by norm_num) (by decide) (by decide) a97 (by decide)
  · have a370709364737 : 370709364737 ∈ P := seed 370709364737 1381 prime_370709364737 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a551843 : 551843 ∈ P := step 551843 370709364737 prime_551843 (by decide) (by decide) a370709364737 (by decide)
    have a15329 : 15329 ∈ P := step 15329 551843 (by norm_num) (by decide) (by decide) a551843 (by decide)
    have a103 : 103 ∈ P := step 103 370709364737 (by norm_num) (by decide) (by decide) a370709364737 (by decide)
    have a13 : 13 ∈ P := step 13 103 (by norm_num) (by decide) (by decide) a103 (by decide)
    exact (by decide : 15329 ≠ 13) (unique 7 15329 13 (by norm_num) (by decide) (by decide) a15329 a13 (by decide) (by decide))
  · have a93885300737 : 93885300737 ∈ P := seed 93885300737 1399 prime_93885300737 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a5215850041 : 5215850041 ∈ P := step 5215850041 93885300737 prime_5215850041 (by decide) (by decide) a93885300737 (by decide)
    exact square 29 5215850041 (by norm_num) (by decide) (by decide) a5215850041 (by decide)
  · have a190723391489 : 190723391489 ∈ P := seed 190723391489 1421 prime_190723391489 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a6357446383 : 6357446383 ∈ P := step 6357446383 190723391489 prime_6357446383 (by decide) (by decide) a190723391489 (by decide)
    have a21143 : 21143 ∈ P := step 21143 6357446383 (by norm_num) (by decide) (by decide) a6357446383 (by decide)
    have a881 : 881 ∈ P := step 881 21143 (by norm_num) (by decide) (by decide) a21143 (by decide)
    exact square 7 881 (by norm_num) (by decide) (by decide) a881 (by decide)
  · have a95898566657 : 95898566657 ∈ P := seed 95898566657 1429 prime_95898566657 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a645599 : 645599 ∈ P := step 645599 95898566657 prime_645599 (by decide) (by decide) a95898566657 (by decide)
    exact square 5 645599 (by norm_num) (by decide) (by decide) a645599 (by decide)
  · have a32470556737537 : 32470556737537 ∈ P := seed 32470556737537 1453 prime_32470556737537 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact sealed 32470556737537 a32470556737537 (by decide)
  · have a23368849948673 : 23368849948673 ∈ P := seed 23368849948673 1457 prime_23368849948673 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a90749 : 90749 ∈ P := step 90749 23368849948673 prime_90749 (by decide) (by decide) a23368849948673 (by decide)
    exact square 11 90749 (by norm_num) (by decide) (by decide) a90749 (by decide)
  · have a98851356673 : 98851356673 ∈ P := seed 98851356673 1473 prime_98851356673 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact square 7 98851356673 (by norm_num) (by decide) (by decide) a98851356673 (by decide)
  · have a304204480513 : 304204480513 ∈ P := seed 304204480513 1511 prime_304204480513 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a13827476387 : 13827476387 ∈ P := step 13827476387 304204480513 prime_13827476387 (by decide) (by decide) a304204480513 (by decide)
    exact (by decide : 304204480513 ≠ 13827476387) (unique 11 304204480513 13827476387 (by norm_num) (by decide) (by decide) a304204480513 a13827476387 (by decide) (by decide))
  · have a7532835766273 : 7532835766273 ∈ P := seed 7532835766273 1559 prime_7532835766273 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a13 : 13 ∈ P := step 13 7532835766273 (by norm_num) (by decide) (by decide) a7532835766273 (by decide)
    exact (by decide : 7532835766273 ≠ 13) (unique 7 7532835766273 13 (by norm_num) (by decide) (by decide) a7532835766273 a13 (by decide) (by decide))
  · have a537206456321 : 537206456321 ∈ P := seed 537206456321 1601 prime_537206456321 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a563109493 : 563109493 ∈ P := step 563109493 537206456321 prime_563109493 (by decide) (by decide) a537206456321 (by decide)
    have a1049 : 1049 ∈ P := step 1049 563109493 (by norm_num) (by decide) (by decide) a563109493 (by decide)
    exact square 5 1049 (by norm_num) (by decide) (by decide) a1049 (by decide)
  · have a8422296649729 : 8422296649729 ∈ P := seed 8422296649729 1609 prime_8422296649729 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a49542921469 : 49542921469 ∈ P := step 49542921469 8422296649729 prime_49542921469 (by decide) (by decide) a8422296649729 (by decide)
    exact square 7 49542921469 (by norm_num) (by decide) (by decide) a49542921469 (by decide)
  · have a217298501633 : 217298501633 ∈ P := seed 217298501633 1619 prime_217298501633 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a416659 : 416659 ∈ P := step 416659 217298501633 prime_416659 (by decide) (by decide) a217298501633 (by decide)
    have a83 : 83 ∈ P := step 83 416659 (by norm_num) (by decide) (by decide) a416659 (by decide)
    have a251 : 251 ∈ P := step 251 416659 (by norm_num) (by decide) (by decide) a416659 (by decide)
    exact (by decide : 83 ≠ 251) (unique 7 83 251 (by norm_num) (by decide) (by decide) a83 a251 (by decide) (by decide))
  · have a547 : 547 ∈ P := fixed
    have a435133874177 : 435133874177 ∈ P := seed 435133874177 1621 prime_435133874177 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a542519 : 542519 ∈ P := step 542519 435133874177 prime_542519 (by decide) (by decide) a435133874177 (by decide)
    exact (by decide : 547 ≠ 542519) (unique 137 547 542519 (by norm_num) (by decide) (by decide) a547 a542519 (by decide) (by decide))
  · have a659143262209 : 659143262209 ∈ P := seed 659143262209 1637 prime_659143262209 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a11149 : 11149 ∈ P := step 11149 659143262209 (by norm_num) (by decide) (by decide) a659143262209 (by decide)
    exact square 5 11149 (by norm_num) (by decide) (by decide) a11149 (by decide)
  · have a1588735246337 : 1588735246337 ∈ P := seed 1588735246337 1691 prime_1588735246337 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a88263069241 : 88263069241 ∈ P := step 88263069241 1588735246337 prime_88263069241 (by decide) (by decide) a1588735246337 (by decide)
    have a1423597891 : 1423597891 ∈ P := step 1423597891 88263069241 prime_1423597891 (by decide) (by decide) a88263069241 (by decide)
    have a7433 : 7433 ∈ P := step 7433 1423597891 (by norm_num) (by decide) (by decide) a1423597891 (by decide)
    have a59 : 59 ∈ P := step 59 7433 (by norm_num) (by decide) (by decide) a7433 (by decide)
    have a47881 : 47881 ∈ P := step 47881 1423597891 prime_47881 (by decide) (by decide) a1423597891 (by decide)
    have a89 : 89 ∈ P := step 89 47881 (by norm_num) (by decide) (by decide) a47881 (by decide)
    exact (by decide : 59 ≠ 89) (unique 5 59 89 (by norm_num) (by decide) (by decide) a59 a89 (by decide) (by decide))
  · have a547 : 547 ∈ P := fixed
    have a137 : 137 ∈ P := step 137 547 (by norm_num) (by decide) (by decide) a547 (by decide)
    have a7402443243521 : 7402443243521 ∈ P := seed 7402443243521 1697 prime_7402443243521 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact (by decide : 137 ≠ 7402443243521) (unique 23 137 7402443243521 (by norm_num) (by decide) (by decide) a137 a7402443243521 (by decide) (by decide))
  · have a801883815937 : 801883815937 ∈ P := seed 801883815937 1707 prime_801883815937 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a253921411 : 253921411 ∈ P := step 253921411 801883815937 prime_253921411 (by decide) (by decide) a801883815937 (by decide)
    have a337 : 337 ∈ P := step 337 253921411 (by norm_num) (by decide) (by decide) a253921411 (by decide)
    exact square 13 337 (by norm_num) (by decide) (by decide) a337 (by decide)
  · have a5428234682369 : 5428234682369 ∈ P := seed 5428234682369 1721 prime_5428234682369 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact square 19 5428234682369 (by norm_num) (by decide) (by decide) a5428234682369 (by decide)
  · have a1046696951809 : 1046696951809 ∈ P := seed 1046696951809 1733 prime_1046696951809 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a6157040893 : 6157040893 ∈ P := step 6157040893 1046696951809 prime_6157040893 (by decide) (by decide) a1046696951809 (by decide)
    have a2791 : 2791 ∈ P := step 2791 6157040893 (by norm_num) (by decide) (by decide) a6157040893 (by decide)
    have a349 : 349 ∈ P := step 349 2791 (by norm_num) (by decide) (by decide) a2791 (by decide)
    exact square 5 349 (by norm_num) (by decide) (by decide) a349 (by decide)
  · have a20352910491649 : 20352910491649 ∈ P := seed 20352910491649 1743 prime_20352910491649 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact square 5 20352910491649 (by norm_num) (by decide) (by decide) a20352910491649 (by decide)
  · have a16632059527169 : 16632059527169 ∈ P := seed 16632059527169 1783 prime_16632059527169 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a61600220471 : 61600220471 ∈ P := step 61600220471 16632059527169 prime_61600220471 (by decide) (by decide) a16632059527169 (by decide)
    have a366667979 : 366667979 ∈ P := step 366667979 61600220471 prime_366667979 (by decide) (by decide) a61600220471 (by decide)
    exact square 7 366667979 (by norm_num) (by decide) (by decide) a366667979 (by decide)
  · have a5712105177089 : 5712105177089 ∈ P := seed 5712105177089 1811 prime_5712105177089 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a119359 : 119359 ∈ P := step 119359 5712105177089 prime_119359 (by decide) (by decide) a5712105177089 (by decide)
    exact (by decide : 5712105177089 ≠ 119359) (unique 5 5712105177089 119359 (by norm_num) (by decide) (by decide) a5712105177089 a119359 (by decide) (by decide))
  · have a730010222593 : 730010222593 ∈ P := seed 730010222593 1813 prime_730010222593 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a605887 : 605887 ∈ P := step 605887 730010222593 prime_605887 (by decide) (by decide) a730010222593 (by decide)
    have a9467 : 9467 ∈ P := step 9467 605887 (by norm_num) (by decide) (by decide) a605887 (by decide)
    have a263 : 263 ∈ P := step 263 9467 (by norm_num) (by decide) (by decide) a9467 (by decide)
    have a602431 : 602431 ∈ P := step 602431 730010222593 prime_602431 (by decide) (by decide) a730010222593 (by decide)
    have a9413 : 9413 ∈ P := step 9413 602431 (by norm_num) (by decide) (by decide) a602431 (by decide)
    have a523 : 523 ∈ P := step 523 9413 (by norm_num) (by decide) (by decide) a9413 (by decide)
    have a131 : 131 ∈ P := step 131 523 (by norm_num) (by decide) (by decide) a523 (by decide)
    exact (by decide : 263 ≠ 131) (unique 11 263 131 (by norm_num) (by decide) (by decide) a263 a131 (by decide) (by decide))
  · have a4995583836161 : 4995583836161 ∈ P := seed 4995583836161 1861 prime_4995583836161 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a832597306027 : 832597306027 ∈ P := step 832597306027 4995583836161 prime_832597306027 (by decide) (by decide) a4995583836161 (by decide)
    have a7177562983 : 7177562983 ∈ P := step 7177562983 832597306027 prime_7177562983 (by decide) (by decide) a832597306027 (by decide)
    have a897195373 : 897195373 ∈ P := step 897195373 7177562983 prime_897195373 (by decide) (by decide) a7177562983 (by decide)
    have a2903 : 2903 ∈ P := step 2903 897195373 (by norm_num) (by decide) (by decide) a897195373 (by decide)
    exact square 11 2903 (by norm_num) (by decide) (by decide) a2903 (by decide)
  · have a375071440897 : 375071440897 ∈ P := seed 375071440897 1863 prime_375071440897 (by decide) (by decide) (by reduce_mod_char) hdiv
    exact square 7 375071440897 (by norm_num) (by decide) (by decide) a375071440897 (by decide)
  · have a1757849583617 : 1757849583617 ∈ P := seed 1757849583617 1871 prime_1757849583617 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a550073 : 550073 ∈ P := step 550073 1757849583617 prime_550073 (by decide) (by decide) a1757849583617 (by decide)
    exact square 7 550073 (by norm_num) (by decide) (by decide) a550073 (by decide)
  · have a547 : 547 ∈ P := fixed
    have a137 : 137 ∈ P := step 137 547 (by norm_num) (by decide) (by decide) a547 (by decide)
    have a27527183597569 : 27527183597569 ∈ P := seed 27527183597569 1873 prime_27527183597569 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a2752718359757 : 2752718359757 ∈ P := step 2752718359757 27527183597569 prime_2752718359757 (by decide) (by decide) a27527183597569 (by decide)
    exact (by decide : 137 ≠ 2752718359757) (unique 23 137 2752718359757 (by norm_num) (by decide) (by decide) a137 a2752718359757 (by decide) (by decide))
  · have a129721434113 : 129721434113 ∈ P := seed 129721434113 1933 prime_129721434113 (by decide) (by decide) (by reduce_mod_char) hdiv
    have a19403 : 19403 ∈ P := step 19403 129721434113 (by norm_num) (by decide) (by decide) a129721434113 (by decide)
    exact square 7 19403 (by norm_num) (by decide) (by decide) a19403 (by decide)

theorem exclusions_for_number {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) (ha : padicValNat 2 n = 2^24*t) (ht : Odd t) :
    (∀ d ∈ ([5, 11, 13, 17, 23, 41, 43, 59, 63, 71, 87, 97, 107, 131, 139,
        147, 159, 161, 199, 219, 227, 239, 263, 277, 279, 281, 307, 309, 311, 317,
        327, 331, 361, 379, 397, 399, 401, 421, 461, 467, 487, 489, 499, 503, 509,
        513, 519, 537, 551, 563, 599, 613, 623, 631, 641, 687, 691, 719, 739, 743,
        763, 769, 791, 807, 821, 823, 863, 909, 939, 961, 1033, 1041, 1043, 1059, 1073,
        1091, 1117, 1231, 1253, 1279, 1291, 1293, 1301, 1327, 1329, 1351, 1381, 1399, 1421, 1429,
        1453, 1457, 1473, 1511, 1559, 1601, 1609, 1619, 1621, 1637, 1691, 1697, 1707, 1721, 1733,
        1743, 1783, 1811, 1813, 1861, 1863, 1871, 1873, 1933] : List ℕ), ¬ d ∣ t) := by
  have hn0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((hS r).mp ⟨pr, hr2, (pr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by rw [he]; decide), hn0⟩
  obtain ⟨hP, bal⟩ := kernel_balance_one hn h3 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two, he, ha] at bal
  obtain ⟨closed, seed, unique, _, _, square, core, sealed⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by decide)) bal
  have outside {r : ℕ} (h : r ≠ 3) : r ∉ ({3} : Finset ℕ) := by simpa using h
  have hc : 547 ∣ 1 + 3^7 := by decide
  apply excluded
    (ternary_budget hP (fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)) bal)
    (core 547 (by norm_num) (by decide) (by decide) hc)
    (sealed 547 (by norm_num) (by decide) (by decide) hc)
  · intro q d hq h2 h3 hz hd
    exact seed q hq h2 (outside h3) (seed_of_odd_quotient ht hz hd)
  · intro r p hr h2 h3 hp hd
    exact closed r hr h2 (outside h3) p hp hd
  · intro r p q hr h2 h3 hp hq hpr hqr
    exact unique r hr h2 (outside h3) p hp q hq hpr hqr
  · intro r p hr h2 h3 hp
    exact square r hr h2 (outside h3) p hp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  rintro ⟨B, hsupp⟩ hval
  let S := (Finset.range (B+1)).filter Nat.Prime
  let e : ℕ → ℕ := fun p => if h : p.Prime then Classical.choose (hval p h) else 0
  refine ⟨2^24 * ∏ p ∈ S, p ^ e p, fun n hn hS he level => ?_⟩
  let t := padicValNat 2 n / 2^24
  have hlevel : padicValNat 2 n % 33554432 = 16777216 := level
  have ha : padicValNat 2 n = 2^24*t := by dsimp [t]; omega
  have ht : Odd t := by
    apply Nat.odd_iff.mpr
    dsimp [t]
    omega
  have good := exclusions_for_number hn hS he ha ht
  have htn : t ≠ 0 := by rintro h; simp [h] at ht
  have prS : ∀ p ∈ S, Nat.Prime p := fun _ h => (Finset.mem_filter.mp h).2
  have divides := dvd_product_of_prime_power_bounds S e
    (t := t) (fun p hp hd => Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        (hsupp n t hn hS he ha ht good p (Nat.mem_primeFactors.mpr ⟨hp,hd,htn⟩))), hp⟩)
    (fun p hp => by
      have hprime := prS p hp
      simpa only [e, dif_pos hprime] using
        (Classical.choose_spec (hval p hprime) n t hn hS he ha ht good))
  rw [ha]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd
    (Finset.prod_pos (fun p hp => pow_pos (prS p hp).pos _)) divides)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2

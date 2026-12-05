import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1.H1
-- Credit: @muhuuh
--
-- The step: the setting of its parent, with some prime q of a fixed list of 57 primes dividing
-- a = padicValNat 2 n. The criterion it carries kills q as soon as some r with r | 2^(2q) + 1,
-- r = 2 mod 3, 5 not dividing r is known; r need not be prime.
--
-- Aurifeuillian factorization: for odd q, 2^(2q) + 1 = 1 + 4 * (2^((q-1)/2))^4 = L * M with
--   L = 2^q - 2^((q+1)/2) + 1,  M = 2^q + 2^((q+1)/2) + 1.
-- Mod 3 and mod 5: if q = 5 mod 8 then M = 2 mod 3 and 5 does not divide M; if q = 7 mod 8 then
-- L = 2 mod 3 and 5 does not divide L. So r = M (resp. L) kills every q = 5, 7 mod 8 in the list
-- (29 primes; each divisibility and residue is re-checked by kernel arithmetic).
-- For q = 1, 3 mod 8 the Aurifeuillian factor that is 2 mod 3 is exactly the one divisible by 5, so
-- these need a genuine factor of 2^(2q) + 1 that is 2 mod 3. They remain, split by q mod 8:
--   H1: some prime q = 1 mod 8 of the remaining list divides a (12 primes).
--   H2: some prime q = 3 mod 8 of the remaining list divides a (16 primes).
-- Both keep all conditions of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1_H1_R1

/-- A prime q = 1 mod 8 of the remaining list divides a. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 →
      ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([2297, 2441, 2657, 3361, 3761, 4129, 4153, 4561, 5521, 5897, 6529, 6761] : List ℕ), q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

/-- A prime q = 3 mod 8 of the remaining list divides a. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 →
      ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([1723, 1931, 1979, 2251, 2267, 2659, 3347, 3643, 3947, 4003, 4259, 5227, 5323, 5851, 5939, 6563] : List ℕ), q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem aur_kill {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a)
    (q : ℕ) (hs : q ∈ ([1511, 1637, 1693, 1733, 1871, 1901, 2039, 2557, 2591, 2837, 2927, 3391, 3511, 3797, 3863, 4397, 4463, 4549, 4877, 4903, 4967, 5021, 5399, 5407, 5477, 5479, 5501, 6199, 6269] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 1511 (2 ^ 1511 - 2 ^ 756 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 1637 (2 ^ 1637 + 2 ^ 819 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 1693 (2 ^ 1693 + 2 ^ 847 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 1733 (2 ^ 1733 + 2 ^ 867 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 1871 (2 ^ 1871 - 2 ^ 936 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 1901 (2 ^ 1901 + 2 ^ 951 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 2039 (2 ^ 2039 - 2 ^ 1020 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 2557 (2 ^ 2557 + 2 ^ 1279 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 2591 (2 ^ 2591 - 2 ^ 1296 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 2837 (2 ^ 2837 + 2 ^ 1419 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 2927 (2 ^ 2927 - 2 ^ 1464 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 3391 (2 ^ 3391 - 2 ^ 1696 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 3511 (2 ^ 3511 - 2 ^ 1756 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 3797 (2 ^ 3797 + 2 ^ 1899 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 3863 (2 ^ 3863 - 2 ^ 1932 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 4397 (2 ^ 4397 + 2 ^ 2199 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 4463 (2 ^ 4463 - 2 ^ 2232 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 4549 (2 ^ 4549 + 2 ^ 2275 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 4877 (2 ^ 4877 + 2 ^ 2439 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 4903 (2 ^ 4903 - 2 ^ 2452 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 4967 (2 ^ 4967 - 2 ^ 2484 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 5021 (2 ^ 5021 + 2 ^ 2511 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 5399 (2 ^ 5399 - 2 ^ 2700 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 5407 (2 ^ 5407 - 2 ^ 2704 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 5477 (2 ^ 5477 + 2 ^ 2739 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 5479 (2 ^ 5479 - 2 ^ 2740 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 5501 (2 ^ 5501 + 2 ^ 2751 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 6199 (2 ^ 6199 - 2 ^ 3100 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 6269 (2 ^ 6269 + 2 ^ 3135 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1.H1 := by
  rintro ⟨A1, g1⟩ ⟨A2, g2⟩
  refine ⟨A1 + A2, fun n h hS he h4 hbig hsv h15 h25 h27 hns h3 h5 hx hex => ?_⟩
  obtain ⟨q, hqL, hd⟩ := hex
  have hcov : ∀ q ∈ ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761] : List ℕ),
      q ∈ ([2297, 2441, 2657, 3361, 3761, 4129, 4153, 4561, 5521, 5897, 6529, 6761] : List ℕ) ∨ q ∈ ([1723, 1931, 1979, 2251, 2267, 2659, 3347, 3643, 3947, 4003, 4259, 5227, 5323, 5851, 5939, 6563] : List ℕ) ∨
      q ∈ ([1511, 1637, 1693, 1733, 1871, 1901, 2039, 2557, 2591, 2837, 2927, 3391, 3511, 3797, 3863, 4397, 4463, 4549, 4877, 4903, 4967, 5021, 5399, 5407, 5477, 5479, 5501, 6199, 6269] : List ℕ) := by decide +kernel
  rcases hcov q hqL with c1 | c2 | c3
  · have := g1 n h hS he h4 hbig hsv h15 h25 h27 hns h3 h5 hx ⟨q, c1, hd⟩
    omega
  · have := g2 n h hS he h4 hbig hsv h15 h25 h27 hns h3 h5 hx ⟨q, c2, hd⟩
    omega
  · exact (aur_kill hx q c3 hd).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1_H1_R1

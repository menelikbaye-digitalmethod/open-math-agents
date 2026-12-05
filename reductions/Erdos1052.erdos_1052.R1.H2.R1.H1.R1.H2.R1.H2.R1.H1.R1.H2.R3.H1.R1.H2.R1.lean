import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1.H2
-- Credit: @muhuuh
--
-- The step: the setting of its parent, with some prime q of a fixed list of 56 primes dividing
-- a = padicValNat 2 n. The criterion it carries kills q as soon as some r with r | 2^(2q) + 1,
-- r = 2 mod 3, 5 not dividing r is known; r need not be prime.
--
-- Aurifeuillian factorization: for odd q, 2^(2q) + 1 = 1 + 4 * (2^((q-1)/2))^4 = L * M with
--   L = 2^q - 2^((q+1)/2) + 1,  M = 2^q + 2^((q+1)/2) + 1.
-- Mod 3 and mod 5: if q = 5 mod 8 then M = 2 mod 3 and 5 does not divide M; if q = 7 mod 8 then
-- L = 2 mod 3 and 5 does not divide L. So r = M (resp. L) kills every q = 5, 7 mod 8 in the list
-- (31 primes; each divisibility and residue is re-checked by kernel arithmetic).
-- For q = 1, 3 mod 8 the Aurifeuillian factor that is 2 mod 3 is exactly the one divisible by 5, so
-- these need a genuine factor of 2^(2q) + 1 that is 2 mod 3. They remain, split by q mod 8:
--   H1: some prime q = 1 mod 8 of the remaining list divides a (11 primes).
--   H2: some prime q = 3 mod 8 of the remaining list divides a (14 primes).
-- Both keep all conditions of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1_H2_R1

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
    (∃ q ∈ ([7321, 7561, 7817, 7841, 7873, 8513, 8761, 9433, 9473, 9497, 9833] : List ℕ), q ∣ padicValNat 2 n) →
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
    (∃ q ∈ ([7211, 7243, 7603, 7691, 8123, 8147, 8387, 8803, 9403, 9539, 9787, 9859, 9907, 9923] : List ℕ), q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem aur_kill {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a)
    (q : ℕ) (hs : q ∈ ([7103, 7159, 7517, 7583, 7607, 7741, 7901, 8087, 8191, 8269, 8317, 8389, 8527, 8543, 8599, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9439, 9461, 9479, 9533, 9661, 9743, 9901, 9941] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 7103 (2 ^ 7103 - 2 ^ 3552 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 7159 (2 ^ 7159 - 2 ^ 3580 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 7517 (2 ^ 7517 + 2 ^ 3759 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 7583 (2 ^ 7583 - 2 ^ 3792 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 7607 (2 ^ 7607 - 2 ^ 3804 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 7741 (2 ^ 7741 + 2 ^ 3871 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 7901 (2 ^ 7901 + 2 ^ 3951 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 8087 (2 ^ 8087 - 2 ^ 4044 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 8191 (2 ^ 8191 - 2 ^ 4096 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 8269 (2 ^ 8269 + 2 ^ 4135 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 8317 (2 ^ 8317 + 2 ^ 4159 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 8389 (2 ^ 8389 + 2 ^ 4195 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 8527 (2 ^ 8527 - 2 ^ 4264 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 8543 (2 ^ 8543 - 2 ^ 4272 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 8599 (2 ^ 8599 - 2 ^ 4300 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 8839 (2 ^ 8839 - 2 ^ 4420 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 8863 (2 ^ 8863 - 2 ^ 4432 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 8951 (2 ^ 8951 - 2 ^ 4476 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 9013 (2 ^ 9013 + 2 ^ 4507 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 9133 (2 ^ 9133 + 2 ^ 4567 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 9199 (2 ^ 9199 - 2 ^ 4600 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 9221 (2 ^ 9221 + 2 ^ 4611 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 9277 (2 ^ 9277 + 2 ^ 4639 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 9439 (2 ^ 9439 - 2 ^ 4720 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 9461 (2 ^ 9461 + 2 ^ 4731 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 9479 (2 ^ 9479 - 2 ^ 4740 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 9533 (2 ^ 9533 + 2 ^ 4767 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 9661 (2 ^ 9661 + 2 ^ 4831 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 9743 (2 ^ 9743 - 2 ^ 4872 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 9901 (2 ^ 9901 + 2 ^ 4951 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 9941 (2 ^ 9941 + 2 ^ 4971 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1.H2 := by
  rintro ⟨A1, g1⟩ ⟨A2, g2⟩
  refine ⟨A1 + A2, fun n h hS he h4 hbig hsv h15 h25 h27 hns h3 h5 hx hex => ?_⟩
  obtain ⟨q, hqL, hd⟩ := hex
  have hcov : ∀ q ∈ ([7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ),
      q ∈ ([7321, 7561, 7817, 7841, 7873, 8513, 8761, 9433, 9473, 9497, 9833] : List ℕ) ∨ q ∈ ([7211, 7243, 7603, 7691, 8123, 8147, 8387, 8803, 9403, 9539, 9787, 9859, 9907, 9923] : List ℕ) ∨
      q ∈ ([7103, 7159, 7517, 7583, 7607, 7741, 7901, 8087, 8191, 8269, 8317, 8389, 8527, 8543, 8599, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9439, 9461, 9479, 9533, 9661, 9743, 9901, 9941] : List ℕ) := by decide +kernel
  rcases hcov q hqL with c1 | c2 | c3
  · have := g1 n h hS he h4 hbig hsv h15 h25 h27 hns h3 h5 hx ⟨q, c1, hd⟩
    omega
  · have := g2 n h hS he h4 hbig hsv h15 h25 h27 hns h3 h5 hx ⟨q, c2, hd⟩
    omega
  · exact (aur_kill hx q c3 hd).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1_H2_R1

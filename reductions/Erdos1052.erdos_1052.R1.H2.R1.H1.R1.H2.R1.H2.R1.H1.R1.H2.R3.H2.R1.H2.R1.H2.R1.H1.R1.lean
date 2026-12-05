import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H2.R1.H2.R1.H2.R1.H1
-- Credit: @muhuuh
--
-- The step: the parent conditions with the sieve on a = padicValNat 2 n extended to 15000, and some
-- prime 7..15000 (necessarily one of the 36 open primes R) dividing a. Among the parent conditions is the
-- criterion: q does not divide a as soon as some r with r | 2^(2q) + 1, r = 2 mod 3, 5 not dividing r
-- is known; r need not be prime.
--
-- Aurifeuillian factorization: for odd q, 2^(2q) + 1 = 1 + 4 * (2^((q-1)/2))^4 = L * M with
--   L = 2^q - 2^((q+1)/2) + 1,  M = 2^q + 2^((q+1)/2) + 1.
-- Mod 3 and mod 5: if q = 5 mod 8 then M = 2 mod 3 and 5 does not divide M; if q = 7 mod 8 then
-- L = 2 mod 3 and 5 does not divide L. So r = M (resp. L) kills every q = 5, 7 mod 8 in R
-- (14 primes; each divisibility and residue is re-checked by kernel arithmetic).
-- For q = 1, 3 mod 8 the Aurifeuillian factor that is 2 mod 3 is exactly the one divisible by 5, so
-- these need a genuine factor of 2^(2q) + 1 that is 2 mod 3. They remain, split by q mod 8:
--   H1: some prime q = 1 mod 8 of R divides a (9 primes).
--   H2: some prime q = 3 mod 8 of R divides a (13 primes).
-- Both keep all conditions of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

/-- A prime q = 1 mod 8 of R divides a. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 15000 → q ∉ ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([13033, 13049, 13241, 13633, 13873, 14281, 14401, 14537, 14657] : List ℕ), q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

/-- A prime q = 3 mod 8 of R divides a. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 15000 → q ∉ ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([13003, 13043, 13259, 13339, 13619, 13723, 13763, 13907, 14387, 14419, 14563, 14747, 14779] : List ℕ), q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem aur_kill {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a)
    (q : ℕ) (hs : q ∈ ([13109, 13127, 13469, 13591, 13669, 13687, 13903, 14029, 14087, 14221, 14389, 14461, 14669, 14831] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 13109 (2 ^ 13109 + 2 ^ 6555 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 13127 (2 ^ 13127 - 2 ^ 6564 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 13469 (2 ^ 13469 + 2 ^ 6735 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 13591 (2 ^ 13591 - 2 ^ 6796 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 13669 (2 ^ 13669 + 2 ^ 6835 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 13687 (2 ^ 13687 - 2 ^ 6844 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 13903 (2 ^ 13903 - 2 ^ 6952 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 14029 (2 ^ 14029 + 2 ^ 7015 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 14087 (2 ^ 14087 - 2 ^ 7044 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 14221 (2 ^ 14221 + 2 ^ 7111 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 14389 (2 ^ 14389 + 2 ^ 7195 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 14461 (2 ^ 14461 + 2 ^ 7231 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 14669 (2 ^ 14669 + 2 ^ 7335 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 14831 (2 ^ 14831 - 2 ^ 7416 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, g1⟩ ⟨A2, g2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar x4 x5 x6 x7 x8 x9 x10 x11 x12 hK hy => ?_⟩
  obtain ⟨q, hq, h7, hle, hd⟩ := hy
  have hR : q ∈ ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ) := by
    by_contra hR
    exact hK q hq h7 hle hR hd
  have hcov : ∀ q ∈ ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ),
      q ∈ ([13033, 13049, 13241, 13633, 13873, 14281, 14401, 14537, 14657] : List ℕ) ∨ q ∈ ([13003, 13043, 13259, 13339, 13619, 13723, 13763, 13907, 14387, 14419, 14563, 14747, 14779] : List ℕ) ∨
      q ∈ ([13109, 13127, 13469, 13591, 13669, 13687, 13903, 14029, 14087, 14221, 14389, 14461, 14669, 14831] : List ℕ) := by decide +kernel
  rcases hcov q hR with c1 | c2 | c3
  · have := g1 n h hiff he hpar x4 x5 x6 x7 x8 x9 x10 x11 x12 hK ⟨q, c1, hd⟩
    omega
  · have := g2 n h hiff he hpar x4 x5 x6 x7 x8 x9 x10 x11 x12 hK ⟨q, c2, hd⟩
    omega
  · exact (aur_kill x12 q c3 hd).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

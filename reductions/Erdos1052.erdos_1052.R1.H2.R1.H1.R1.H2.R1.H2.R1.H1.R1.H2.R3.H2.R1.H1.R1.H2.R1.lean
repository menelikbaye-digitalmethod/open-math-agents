import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H2.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H2.R1.H1.R1.H2
-- Credit: @muhuuh
--
-- The step: the parent conditions (sieve on a = padicValNat 2 n up to 11400 with the 9 open primes
-- R = [10487, 10559, 10651, 10667, 10909, 10979, 11027, 11119, 11321]),
-- and some prime 7..11400 (necessarily in R) dividing a. Among the conditions is the criterion: q does not
-- divide a as soon as some r with r | 2^(2q) + 1, r = 2 mod 3, 5 not dividing r is known; r need not be prime.
--
-- Aurifeuillian factorization: for odd q, 2^(2q) + 1 = 1 + 4 * (2^((q-1)/2))^4 = L * M with
--   L = 2^q - 2^((q+1)/2) + 1,  M = 2^q + 2^((q+1)/2) + 1.
-- Mod 3 and mod 5: if q = 5 mod 8 then M = 2 mod 3 and 5 does not divide M; if q = 7 mod 8 then
-- L = 2 mod 3 and 5 does not divide L. So r = M (resp. L) kills every q = 5, 7 mod 8 in R
-- (4 primes: 10487, 10559, 10909, 11119; each divisibility and residue is re-checked by kernel arithmetic).
-- For q = 1, 3 mod 8 the Aurifeuillian factor that is 2 mod 3 is exactly the one divisible by 5, and no factor
-- of 2^(2q) + 1 is known (factordb lists none for these q), so they remain, split by q mod 8:
--   H1: some prime q = 1 mod 8 of R divides a (1 prime: 11321).
--   H2: some prime q = 3 mod 8 of R divides a (4 primes: 10651, 10667, 10979, 11027).
-- Both keep all conditions of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1

/-- A prime q = 1 mod 8 of R divides a. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 2700 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 11400 → q ∉ ([10487, 10559, 10651, 10667, 10909, 10979, 11027, 11119, 11321] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([11321] : List ℕ), q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

/-- A prime q = 3 mod 8 of R divides a. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 2700 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 11400 → q ∉ ([10487, 10559, 10651, 10667, 10909, 10979, 11027, 11119, 11321] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([10651, 10667, 10979, 11027] : List ℕ), q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem aur_kill {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a)
    (q : ℕ) (hs : q ∈ ([10487, 10559, 10909, 11119] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hx 10487 (2 ^ 10487 - 2 ^ 5244 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 10559 (2 ^ 10559 - 2 ^ 5280 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 10909 (2 ^ 10909 + 2 ^ 5455 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 11119 (2 ^ 11119 - 2 ^ 5560 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1.H2 := by
  rintro ⟨A1, g1⟩ ⟨A2, g2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar h128 hK26 x15 x25 x27 xF x3 x5 xr hK hy => ?_⟩
  obtain ⟨q, hq, h7, hle, hd⟩ := hy
  have hR : q ∈ ([10487, 10559, 10651, 10667, 10909, 10979, 11027, 11119, 11321] : List ℕ) := by
    by_contra hR
    exact hK q hq h7 hle hR hd
  have hcov : ∀ q ∈ ([10487, 10559, 10651, 10667, 10909, 10979, 11027, 11119, 11321] : List ℕ),
      q ∈ ([11321] : List ℕ) ∨ q ∈ ([10651, 10667, 10979, 11027] : List ℕ) ∨
      q ∈ ([10487, 10559, 10909, 11119] : List ℕ) := by decide +kernel
  rcases hcov q hR with c1 | c2 | c3
  · have := g1 n h hiff he hpar h128 hK26 x15 x25 x27 xF x3 x5 xr hK ⟨q, c1, hd⟩
    omega
  · have := g2 n h hiff he hpar h128 hK26 x15 x25 x27 xF x3 x5 xr hK ⟨q, c2, hd⟩
    omega
  · exact (aur_kill xr q c3 hd).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1

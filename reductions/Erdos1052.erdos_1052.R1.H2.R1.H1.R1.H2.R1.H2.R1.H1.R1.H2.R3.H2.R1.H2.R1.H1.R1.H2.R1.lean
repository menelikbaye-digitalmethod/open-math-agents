import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H2.R1.H2.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H2.R1.H2.R1.H1.R1.H2
-- Credit: @muhuuh
--
-- The step: the parent conditions (sieve on a = padicValNat 2 n up to 13000 with the 13 open primes
-- R = [11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979]),
-- and some prime 7..13000 (necessarily in R) dividing a. Among the conditions is the criterion: q does not
-- divide a as soon as some r with r | 2^(2q) + 1, r = 2 mod 3, 5 not dividing r is known; r need not be prime.
--
-- Aurifeuillian factorization: for odd q, 2^(2q) + 1 = 1 + 4 * (2^((q-1)/2))^4 = L * M with
--   L = 2^q - 2^((q+1)/2) + 1,  M = 2^q + 2^((q+1)/2) + 1.
-- Mod 3 and mod 5: if q = 5 mod 8 then M = 2 mod 3 and 5 does not divide M; if q = 7 mod 8 then
-- L = 2 mod 3 and 5 does not divide L. So r = M (resp. L) kills every q = 5, 7 mod 8 in R
-- (8 primes: 11597, 11789, 12037, 12149, 12511, 12743, 12823, 12911; each divisibility and residue is re-checked by kernel arithmetic).
-- For q = 1, 3 mod 8 the Aurifeuillian factor that is 2 mod 3 is exactly the one divisible by 5, and no factor
-- of 2^(2q) + 1 is known (factordb lists none for these q), so they remain, split by q mod 8:
--   H1: some prime q = 1 mod 8 of R divides a (3 primes: 11969, 12457, 12553).
--   H2: some prime q = 3 mod 8 of R divides a (2 primes: 11971, 12979).
-- Both keep all conditions of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1_H1_R1_H2_R1

/-- A prime q = 1 mod 8 of R divides a. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 2600 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 13000 → q ∉ ([11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([11969, 12457, 12553] : List ℕ), q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

/-- A prime q = 3 mod 8 of R divides a. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 2600 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 13000 → q ∉ ([11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([11971, 12979] : List ℕ), q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem aur_kill {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a)
    (q : ℕ) (hs : q ∈ ([11597, 11789, 12037, 12149, 12511, 12743, 12823, 12911] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 11597 (2 ^ 11597 + 2 ^ 5799 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 11789 (2 ^ 11789 + 2 ^ 5895 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 12037 (2 ^ 12037 + 2 ^ 6019 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 12149 (2 ^ 12149 + 2 ^ 6075 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 12511 (2 ^ 12511 - 2 ^ 6256 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 12743 (2 ^ 12743 - 2 ^ 6372 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 12823 (2 ^ 12823 - 2 ^ 6412 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa
  · exact hx 12911 (2 ^ 12911 - 2 ^ 6456 + 1) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨A1, g1⟩ ⟨A2, g2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar h128 hK26 x15 x25 x27 xF x3 x5 xr hK hy => ?_⟩
  obtain ⟨q, hq, h7, hle, hd⟩ := hy
  have hR : q ∈ ([11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979] : List ℕ) := by
    by_contra hR
    exact hK q hq h7 hle hR hd
  have hcov : ∀ q ∈ ([11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979] : List ℕ),
      q ∈ ([11969, 12457, 12553] : List ℕ) ∨ q ∈ ([11971, 12979] : List ℕ) ∨
      q ∈ ([11597, 11789, 12037, 12149, 12511, 12743, 12823, 12911] : List ℕ) := by decide +kernel
  rcases hcov q hR with c1 | c2 | c3
  · have := g1 n h hiff he hpar h128 hK26 x15 x25 x27 xF x3 x5 xr hK ⟨q, c1, hd⟩
    omega
  · have := g2 n h hiff he hpar h128 hK26 x15 x25 x27 xF x3 x5 xr hK ⟨q, c2, hd⟩
    omega
  · exact (aur_kill xr q c3 hd).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1_H1_R1_H2_R1

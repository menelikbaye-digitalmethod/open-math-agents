import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2
-- Credit: @muhuuh

/-!
The class s = padicValNat 2 n / 2 = 3 (mod 8) passes the mod-15 Aurifeuillean test of the parent
(with s = 2k+1 and v = 2^k - 1 the minus factor is 5 (mod 15) and the plus factor is 13 (mod 15),
both allowed), and every prime q /= 5 dividing 4^s + 1 is 1 (mod 4s), so no small modulus
excludes it. This reduction removes the unitary perfect number from the problem.

Let a = padicValNat 2 n = 2s and let S be the set of odd simple primes of n (all odd primes
except 11). The unitary balance (kernel_balance_one) and its consequences (facts) show:
  * every odd prime q /= 11 dividing 2^a + 1 = 4^s + 1 lies in S;
  * S is closed under odd prime divisors /= 11 of q + 1 (q in S);
  * an odd prime c /= 11 divides q + 1 for at most one q in S, never squared, and never when
    c divides 4^s + 1 (so 5 never divides q + 1, and 3 divides q + 1 only for q = 5);
  * 7 is in S (7 | n) and 13 is not (13 does not divide n).
H1 is the resulting pure arithmetic statement: for primes s >= 151 with s = 3 (mod 8), such a
set S of primes exists only for boundedly many s. It does not mention unitary perfect numbers.
It is the analogue, for the single repeated prime 11, of the `fits` statements of
reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R2.H2.R2.H2.R1.lean.

H2 is the elementary 2-adic count: in the balance
  (2^a + 1) (1 + 11^e) prod_{p in S} (p + 1) = 2^(a+1) 11^e prod_{p in S} p
every factor 1 + 11^e and p + 1 is even, so |S| <= a. Hence the number of simple primes above 11
is at most a = 2s, and a bound on s bounds it.

main derives the closed set from n, applies H1 to bound s, and H2 to bound the count by 2s.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Arithmetic core: for primes s >= 151 with s = 3 (mod 8), a set of odd primes containing every
odd prime /= 11 of 4^s + 1, closed under odd prime divisors /= 11 of q + 1, with unique and
squarefree suppliers, containing 7 and not 13, exists only for boundedly many s. -/
def H1 : Prop :=
  ∃ S0 : ℕ, ∀ s : ℕ, s.Prime → 151 ≤ s → s % 8 = 3 →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 11) → 7 ∈ S → 13 ∉ S →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ 4 ^ s + 1 → q ∈ S) →
      (∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ q + 1 → c ∈ S) →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ q ∈ S, ∀ q' ∈ S,
        c ∣ q + 1 → c ∣ q' + 1 → q = q') →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → c ∣ 4 ^ s + 1 → ∀ q ∈ S, ¬ c ∣ q + 1) →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 11 → ∀ q ∈ S, ¬ c * c ∣ q + 1) →
      s ≤ S0

/-- The 2-adic count: with 11 the only repeated odd prime, there are at most padicValNat 2 n
simple primes above 11. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1).card ≤ padicValNat 2 n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1.H2 := by
  rintro ⟨S0, hS0⟩ hcount
  refine ⟨2 * S0, ?_⟩
  intro n hn hu h6 he hm h20 h28 h7 h13 hk hsp h151 h8
  have hc := hcount n hn hu
  obtain ⟨h11n, hsimp⟩ := simple_of_unique_repeated hn.2.ne' hu
  have h11f : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h11n, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h11f (by norm_num) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK := prime_dvd_prime_pow (e := n.factorization 11) (z := 11) (by norm_num)
  obtain ⟨clos, seed, uniq, excl, _, sq, _, _⟩ := facts hP hK E
  have h4 : 4 ^ (padicValNat 2 n / 2) = 2 ^ padicValNat 2 n := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    omega
  have hN : ∀ c : ℕ, c ≠ 11 → c ∉ ({11} : Finset ℕ) :=
    fun c hc h => hc (Finset.mem_singleton.mp h)
  have hS : ∀ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ)),
      q.Prime ∧ q ≠ 2 ∧ q ≠ 11 := by
    intro q hq
    refine ⟨(hP q hq).1, (hP q hq).2, ?_⟩
    intro h
    exact (Finset.mem_filter.mp hq).2 (Finset.mem_singleton.mpr h)
  have h7S : 7 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h7, hn.2.ne'⟩⟩, hN 7 (by norm_num)⟩
  have h13S : 13 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ)) := by
    intro h
    exact h13 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  have hs := hS0 (padicValNat 2 n / 2) hsp h151 h8 _ hS h7S h13S
    (fun q hq hq2 hq11 hd => seed q hq hq2 (hN q hq11) (by rw [← h4]; exact hd))
    (fun q hqS c hc hc2 hc11 hd => clos c hc hc2 (hN c hc11) q hqS hd)
    (fun c hc hc2 hc11 q hq q' hq' hd hd' => uniq c hc hc2 (hN c hc11) q hq q' hq' hd hd')
    (fun c hc hc2 hc11 hd q hq => excl c hc hc2 (hN c hc11) (by rw [← h4]; exact hd) q hq)
    (fun c hc hc2 hc11 q hq => sq c hc hc2 (hN c hc11) q hq)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1

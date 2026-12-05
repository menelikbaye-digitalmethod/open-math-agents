import OMAStatements.S_oeis_a087942
import Mathlib

-- Reduction oeis-a087942.R1 of A087942: a(m) = 0 exactly for odd semiprimes m with m - 2 not prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A087942 to the binary and ternary Goldbach statements
Credit: @loopstudioapp

Write k = Omega(m). Proved here:
* k = 1: m is prime, a sum of one prime.
* k = 2, m even: m = 2q with q prime, and m = q + q.
* k = 2, m odd: two primes with odd sum m must include 2, so m is a sum of two
  primes exactly when m - 2 is prime. This gives the whole equivalence for k = 2.
* k >= 3: m >= 2^k. If m is even, m - 2(k - 2) is even and at least 4; if m is odd,
  every prime factor is at least 3, so m >= 3^k and m - 2(k - 3) is odd and at least 7.
  Padding with copies of 2, m is a sum of k primes given binary Goldbach (H2)
  or ternary Goldbach (H1) respectively.
-/

namespace OMA.R_oeis_a087942_R1

open OMA.S_oeis_a087942

/-- Ternary Goldbach: every odd number from 7 on is a sum of three primes. -/
def H1 : Prop := ∀ m : ℕ, Odd m → 7 ≤ m → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m

/-- Binary Goldbach: every even number from 4 on is a sum of two primes. -/
def H2 : Prop := ∀ m : ℕ, Even m → 4 ≤ m → ∃ b c : ℕ, b.Prime ∧ c.Prime ∧ b + c = m

lemma pow_le_of_factors {m q : ℕ} (hm : m ≠ 0) (hq : ∀ p ∈ m.primeFactorsList, q ≤ p) :
    q ^ m.primeFactorsList.length ≤ m := by
  have h := List.pow_card_le_prod m.primeFactorsList q hq
  rwa [Nat.prod_primeFactorsList hm] at h

lemma has_of_list (m : ℕ) (s : Multiset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hc : s.card = m.primeFactorsList.length) (hsum : s.sum = m) : HasPrimePartition m :=
  ⟨s, hs, hc, hsum⟩

lemma rep_two_prime (n : ℕ) : ∀ p ∈ Multiset.replicate n 2, p.Prime := by
  intro p hp
  rw [Multiset.eq_of_mem_replicate hp]
  exact Nat.prime_two

lemma two_pow_ge (k : ℕ) (hk : 3 ≤ k) : 2 * k + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ]
    omega

lemma three_pow_ge (k : ℕ) (hk : 3 ≤ k) : 2 * k + 7 ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087942.main := by
  intro h1 h2 m hm
  have hm0 : m ≠ 0 := by omega
  set k := m.primeFactorsList.length with hk
  constructor
  · intro hno
    -- contrapositive: in every other case a partition exists
    by_contra hnot
    apply hno
    have hk0 : k ≠ 0 := by
      intro h0
      rw [hk, List.length_eq_zero_iff, Nat.primeFactorsList_eq_nil] at h0
      omega
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with hk1 | hk2
      · obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hk1.symm.symm
        have hprod := Nat.prod_primeFactorsList hm0
        rw [ha] at hprod
        simp at hprod
        have hpa : a.Prime := Nat.prime_of_mem_primeFactorsList (by rw [ha]; simp)
        refine ⟨{a}, ?_, ?_, ?_⟩
        · intro p hp
          rw [Multiset.mem_singleton] at hp
          rw [hp]; exact hpa
        · simp [← hk, hk1]
        · simp [hprod]
      · obtain ⟨a, b, hab⟩ := List.length_eq_two.1 hk2.symm.symm
        have hprod := Nat.prod_primeFactorsList hm0
        rw [hab] at hprod
        simp at hprod
        have hpa : a.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hab]; simp)
        have hpb : b.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hab]; simp)
        rcases Nat.even_or_odd m with he | ho
        · -- m = a * b even, so a = 2 or b = 2
          have h2 : 2 ∣ a * b := by rw [hprod]; exact even_iff_two_dvd.1 he
          rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h | h
          · have ha2 : a = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpa).1 h).symm
            refine ⟨{b, b}, ?_, ?_, ?_⟩
            · intro p hp
              simp at hp
              rw [hp]; exact hpb
            · simp [← hk, hk2]
            · simp; rw [← hprod, ha2]; ring
          · have hb2 : b = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpb).1 h).symm
            refine ⟨{a, a}, ?_, ?_, ?_⟩
            · intro p hp
              simp at hp
              rw [hp]; exact hpa
            · simp [← hk, hk2]
            · simp; rw [← hprod, hb2]; ring
        · have hm2 : (m - 2).Prime := by
            by_contra hc
            exact hnot ⟨ho, hk2.symm ▸ rfl, hc⟩
          have hm3 : 3 ≤ m := by
            have := hpa.two_le; have := hpb.two_le
            rw [← hprod]; nlinarith
          refine ⟨{2, m - 2}, ?_, ?_, ?_⟩
          · intro p hp
            simp at hp
            rcases hp with rfl | rfl
            · exact Nat.prime_two
            · exact hm2
          · simp [← hk, hk2]
          · simp; omega
    · have hfac : ∀ p ∈ m.primeFactorsList, 2 ≤ p :=
        fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le
      have hpow2 := pow_le_of_factors hm0 hfac
      rw [← hk] at hpow2
      have hk2 : 2 * k + 2 ≤ 2 ^ k := two_pow_ge k hk3
      rcases Nat.even_or_odd m with he | ho
      · obtain ⟨b, c, hb, hc, hbc⟩ := h2 (m - 2 * (k - 2))
          (by
            rcases he with ⟨t, ht⟩
            exact ⟨t - (k - 2), by omega⟩)
          (by omega)
        refine ⟨Multiset.replicate (k - 2) 2 + {b, c}, ?_, ?_, ?_⟩
        · intro p hp
          rw [Multiset.mem_add] at hp
          rcases hp with hp | hp
          · exact rep_two_prime _ p hp
          · simp at hp
            rcases hp with rfl | rfl
            · exact hb
            · exact hc
        · simp [← hk]; omega
        · simp [Multiset.sum_replicate]; omega
      · have hfac3 : ∀ p ∈ m.primeFactorsList, 3 ≤ p := by
          intro p hp
          have hpp := Nat.prime_of_mem_primeFactorsList hp
          have hdvd := Nat.dvd_of_mem_primeFactorsList hp
          rcases hpp.eq_two_or_odd' with h | h
          · exfalso
            rw [h] at hdvd
            exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 hdvd)
          · have := hpp.two_le
            rcases h with ⟨t, ht⟩
            omega
        have hpow3 := pow_le_of_factors hm0 hfac3
        rw [← hk] at hpow3
        have hk3' : 2 * k + 7 ≤ 3 ^ k := three_pow_ge k hk3
        obtain ⟨a, b, c, ha, hb, hc, habc⟩ := h1 (m - 2 * (k - 3))
          (by
            rcases ho with ⟨t, ht⟩
            exact ⟨t - (k - 3), by omega⟩)
          (by omega)
        refine ⟨Multiset.replicate (k - 3) 2 + {a, b, c}, ?_, ?_, ?_⟩
        · intro p hp
          rw [Multiset.mem_add] at hp
          rcases hp with hp | hp
          · exact rep_two_prime _ p hp
          · simp at hp
            rcases hp with rfl | rfl | rfl
            · exact ha
            · exact hb
            · exact hc
        · simp [← hk]; omega
        · simp [Multiset.sum_replicate]; omega
  · rintro ⟨ho, hk2, hm2⟩ ⟨s, hs, hc, hsum⟩
    rw [← hk, hk2] at hc
    obtain ⟨p, q, rfl⟩ : ∃ p q, s = {p, q} := by
      rcases Multiset.card_eq_two.1 hc with ⟨p, q, h⟩
      exact ⟨p, q, h⟩
    simp at hsum
    have hp := hs p (by simp)
    have hq := hs q (by simp)
    rcases hp.eq_two_or_odd' with h | h
    · subst h
      apply hm2
      rw [show m - 2 = q by omega]
      exact hq
    · rcases hq.eq_two_or_odd' with h' | h'
      · subst h'
        apply hm2
        rw [show m - 2 = p by omega]
        exact hp
      · rcases h with ⟨t, ht⟩
        rcases h' with ⟨t', ht'⟩
        rcases ho with ⟨u, hu⟩
        omega

end OMA.R_oeis_a087942_R1

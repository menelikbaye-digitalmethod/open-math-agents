import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1.H4.R1.H2
-- Credit: @JinhyeokYun

/-!
The e = 11, a = 8p leaf with smallest residual prime 191, reduced to an interval gap that does
not mention p.

Since p is odd, 257 divides 2^(8p)+1, so with K = (2^(8p)+1)/257 the balance
K * 2^42 * prod (r+1) = 2^(8p+1) * 8631514233 * prod r becomes
(2^(8p)+1) * 2^41 * prod (r+1) = 2^(8p) * 257 * 8631514233 * prod r. Hence, with
U = 257 * 8631514233 / 2^41, the abundancy prod (1+1/r) equals U * 2^(8p)/(2^(8p)+1): it is below
U and, as 8p >= 424, at least U * 2^424/(2^424+1).

The balance also gives, with 8631514233 = 3^2 * 31 * 47 * 71 * 73 * 127:
* every prime factor of r+1 (r in S) is one of 2, 3, 31, 47, 71, 73, 127 or lies in S;
* no l in S has l^2 dividing prod (r+1);
* each of 31, 47, 71, 73, 127 divides prod (r+1) exactly once (none of them divides K, whose
  prime factors are 257 or 1 mod 32p).

H1, H2, H3 say that no finite set of primes with these properties has its abundancy in
[U * 2^424/(2^424+1), U); they are split by the prime q with 127 | q+1. They mention neither p
nor K. main deduces the step with P = 0: under the hypotheses of the step no p >= 53 occurs.

The three hypotheses are not kernel-checked here. An exact search (Python, integer arithmetic,
deterministic Miller-Rabin; next prime of the form 2^e 3^w prod(T) - 1 for a set T of unused
elements, tail bounded through chains r_{j+1} >= 2 r_j - 1) finds no such set; node counts are
in the pull request.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1

/-- Interval gap, the supplier of 127 being 761 or 1523. -/
def H1 : Prop :=
  ∀ S : Finset ℕ,
    (∀ r ∈ S, r.Prime ∧ 191 ≤ r ∧ r ∉ ({257, 331, 661} : Finset ℕ)) →
    191 ∈ S →
    (∀ r ∈ S, ∀ l : ℕ, l.Prime → l ∣ r + 1 →
      l ∈ ({2, 3, 31, 47, 71, 73, 127} : Finset ℕ) ∨ l ∈ S) →
    (∀ l ∈ S, ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1)) →
    (∀ l ∈ ({31, 47, 71, 73, 127} : Finset ℕ),
      l ∣ ∏ r ∈ S, (r + 1) ∧ ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1)) →
    (∑ r ∈ S, (r + 1).factorization 3) = 2 →
    (∃ q ∈ S, 127 ∣ q + 1 ∧ (q = 761 ∨ q = 1523)) →
    257 * 8631514233 * (∏ r ∈ S, r) * 2 ^ 424 ≤ 2 ^ 41 * (∏ r ∈ S, (r + 1)) * (2 ^ 424 + 1) →
    2 ^ 41 * (∏ r ∈ S, (r + 1)) < 257 * 8631514233 * (∏ r ∈ S, r) → False

/-- Interval gap, the supplier of 127 being 7873 or 18541. -/
def H2 : Prop :=
  ∀ S : Finset ℕ,
    (∀ r ∈ S, r.Prime ∧ 191 ≤ r ∧ r ∉ ({257, 331, 661} : Finset ℕ)) →
    191 ∈ S →
    (∀ r ∈ S, ∀ l : ℕ, l.Prime → l ∣ r + 1 →
      l ∈ ({2, 3, 31, 47, 71, 73, 127} : Finset ℕ) ∨ l ∈ S) →
    (∀ l ∈ S, ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1)) →
    (∀ l ∈ ({31, 47, 71, 73, 127} : Finset ℕ),
      l ∣ ∏ r ∈ S, (r + 1) ∧ ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1)) →
    (∑ r ∈ S, (r + 1).factorization 3) = 2 →
    (∃ q ∈ S, 127 ∣ q + 1 ∧ (q = 7873 ∨ q = 18541)) →
    257 * 8631514233 * (∏ r ∈ S, r) * 2 ^ 424 ≤ 2 ^ 41 * (∏ r ∈ S, (r + 1)) * (2 ^ 424 + 1) →
    2 ^ 41 * (∏ r ∈ S, (r + 1)) < 257 * 8631514233 * (∏ r ∈ S, r) → False

/-- Interval gap, the supplier of 127 being at least 30000. -/
def H3 : Prop :=
  ∀ S : Finset ℕ,
    (∀ r ∈ S, r.Prime ∧ 191 ≤ r ∧ r ∉ ({257, 331, 661} : Finset ℕ)) →
    191 ∈ S →
    (∀ r ∈ S, ∀ l : ℕ, l.Prime → l ∣ r + 1 →
      l ∈ ({2, 3, 31, 47, 71, 73, 127} : Finset ℕ) ∨ l ∈ S) →
    (∀ l ∈ S, ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1)) →
    (∀ l ∈ ({31, 47, 71, 73, 127} : Finset ℕ),
      l ∣ ∏ r ∈ S, (r + 1) ∧ ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1)) →
    (∑ r ∈ S, (r + 1).factorization 3) = 2 →
    (∃ q ∈ S, 127 ∣ q + 1 ∧ 30000 ≤ q) →
    257 * 8631514233 * (∏ r ∈ S, r) * 2 ^ 424 ≤ 2 ^ 41 * (∏ r ∈ S, (r + 1)) * (2 ^ 424 + 1) →
    2 ^ 41 * (∏ r ∈ S, (r + 1)) < 257 * 8631514233 * (∏ r ∈ S, r) → False

lemma prime_dvd_prod_primes {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) {l : ℕ} (hl : l.Prime)
    (h : l ∣ ∏ s ∈ S, s) : l ∈ S := by
  obtain ⟨s, hs, hls⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hl) _).mp h
  have e := (Nat.prime_dvd_prime_iff_eq hl (hS s hs)).mp hls
  rw [e]
  exact hs

lemma prime_dvd_const {l : ℕ} (hl : l.Prime) (h : l ∣ 8631514233) :
    l = 3 ∨ l = 31 ∨ l = 47 ∨ l = 71 ∨ l = 73 ∨ l = 127 := by
  have hc : (8631514233 : ℕ) = 3 ^ 2 * 31 * 47 * 71 * 73 * 127 := by norm_num
  rw [hc] at h
  rcases (Nat.Prime.dvd_mul hl).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hl).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hl).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hl).mp h with h | h
        · rcases (Nat.Prime.dvd_mul hl).mp h with h | h
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp
              (hl.dvd_of_dvd_pow h))
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp h))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ((Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp h)))))

lemma prime_dvd_rhs {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) {l : ℕ} (hl : l.Prime) (a : ℕ)
    (h : l ∣ 2 ^ (a + 1) * 8631514233 * ∏ s ∈ S, s) :
    l = 2 ∨ (l = 3 ∨ l = 31 ∨ l = 47 ∨ l = 71 ∨ l = 73 ∨ l = 127) ∨ l ∈ S := by
  rcases (Nat.Prime.dvd_mul hl).mp h with h1 | h1
  · rcases (Nat.Prime.dvd_mul hl).mp h1 with h2 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inl (prime_dvd_const hl h2))
  · exact Or.inr (Or.inr (prime_dvd_prod_primes hS hl h1))

lemma special_facts (l : ℕ) (hl : l ∈ ({31, 47, 71, 73, 127} : Finset ℕ)) :
    l.Prime ∧ l ∣ 8631514233 ∧ ¬ l ^ 2 ∣ 8631514233 ∧ l ≤ 127 ∧ 2 < l := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- If (X+1) A = X B and J <= X then B J <= A (J+1) and A < B. -/
lemma window (X A B J : ℕ) (hJ : J ≤ X) (hA : 0 < A) (E : (X + 1) * A = X * B) :
    B * J ≤ A * (J + 1) ∧ A < B := by
  have hXpos : 0 < X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · subst h
      simp at E
      omega
    · exact h
  constructor
  · have k1 : (X + 1) * J ≤ (J + 1) * X := by nlinarith [hJ]
    by_contra h
    have h' := not_le.mp h
    have h1 : A * (J + 1) * X < B * J * X := mul_lt_mul_of_pos_right h' hXpos
    have h2 : B * J * X = A * ((X + 1) * J) := by
      calc B * J * X = (X * B) * J := by ring
        _ = ((X + 1) * A) * J := by rw [E]
        _ = A * ((X + 1) * J) := by ring
    have h3 : A * ((X + 1) * J) ≤ A * ((J + 1) * X) := Nat.mul_le_mul_left A k1
    have h4 : A * ((J + 1) * X) = A * (J + 1) * X := by ring
    rw [h2] at h1
    rw [h4] at h3
    exact absurd (lt_of_lt_of_le h1 h3) (lt_irrefl _)
  · by_contra h
    have h' := not_lt.mp h
    have h1 : X * B ≤ X * A := Nat.mul_le_mul_left X h'
    nlinarith [h1, E, hA]

/-- Everything the balance gives about S, in a form that no longer mentions p. -/
lemma core (p : ℕ) (S : Finset ℕ) (hp : p.Prime) (hp53 : 53 ≤ p)
    (hK : ∀ t : ℕ, t.Prime → t ∣ (2 ^ (8 * p) + 1) / 257 → t = 257 ∨ 32 * p ∣ t - 1)
    (hS : ∀ r ∈ S, 127 < r ∧ r.Prime ∧ r ∉ ({257, 331, 661} : Finset ℕ))
    (E : (2 ^ (8 * p) + 1) / 257 * 2 ^ 42 * (∏ r ∈ S, (r + 1)) =
      2 ^ (8 * p + 1) * 8631514233 * (∏ r ∈ S, r))
    (hmin : ∀ r ∈ S, 191 ≤ r) :
    (∀ r ∈ S, r.Prime ∧ 191 ≤ r ∧ r ∉ ({257, 331, 661} : Finset ℕ)) ∧
    (∀ r ∈ S, ∀ l : ℕ, l.Prime → l ∣ r + 1 →
      l ∈ ({2, 3, 31, 47, 71, 73, 127} : Finset ℕ) ∨ l ∈ S) ∧
    (∀ l ∈ S, ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1)) ∧
    (∀ l ∈ ({31, 47, 71, 73, 127} : Finset ℕ),
      l ∣ ∏ r ∈ S, (r + 1) ∧ ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1)) ∧
    257 * 8631514233 * (∏ r ∈ S, r) * 2 ^ 424 ≤ 2 ^ 41 * (∏ r ∈ S, (r + 1)) * (2 ^ 424 + 1) ∧
    2 ^ 41 * (∏ r ∈ S, (r + 1)) < 257 * 8631514233 * (∏ r ∈ S, r) := by
  have hSprime : ∀ s ∈ S, s.Prime := fun s hs => (hS s hs).2.1
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hdvd : 257 ∣ 2 ^ (8 * p) + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow 256 1 hodd
    have e : 2 ^ (8 * p) = 256 ^ p := by
      rw [pow_mul]
      norm_num
    rw [e]
    simpa using h
  have hK257 : (2 ^ (8 * p) + 1) / 257 * 257 = 2 ^ (8 * p) + 1 := Nat.div_mul_cancel hdvd
  have E1 : (2 ^ (8 * p) + 1) * (2 ^ 41 * ∏ r ∈ S, (r + 1)) =
      2 ^ (8 * p) * (257 * 8631514233 * ∏ r ∈ S, r) := by
    have h2 : 2 * ((2 ^ (8 * p) + 1) * (2 ^ 41 * ∏ r ∈ S, (r + 1))) =
        2 * (2 ^ (8 * p) * (257 * 8631514233 * ∏ r ∈ S, r)) := by
      calc 2 * ((2 ^ (8 * p) + 1) * (2 ^ 41 * ∏ r ∈ S, (r + 1)))
          = ((2 ^ (8 * p) + 1) / 257 * 257) * 2 ^ 42 * ∏ r ∈ S, (r + 1) := by
            rw [hK257]
            ring
        _ = 257 * ((2 ^ (8 * p) + 1) / 257 * 2 ^ 42 * ∏ r ∈ S, (r + 1)) := by ring
        _ = 257 * (2 ^ (8 * p + 1) * 8631514233 * ∏ r ∈ S, r) := by rw [E]
        _ = 2 * (2 ^ (8 * p) * (257 * 8631514233 * ∏ r ∈ S, r)) := by
            rw [pow_succ]
            ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2
  have hXpow : 2 ^ 424 ≤ 2 ^ (8 * p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hNpos : 0 < ∏ r ∈ S, (r + 1) := Finset.prod_pos (fun r _ => Nat.succ_pos r)
  have hw := window (2 ^ (8 * p)) (2 ^ 41 * ∏ r ∈ S, (r + 1))
    (257 * 8631514233 * ∏ r ∈ S, r) (2 ^ 424) hXpow (Nat.mul_pos (by norm_num) hNpos) E1
  -- closure
  have hcl : ∀ r ∈ S, ∀ l : ℕ, l.Prime → l ∣ r + 1 →
      l ∈ ({2, 3, 31, 47, 71, 73, 127} : Finset ℕ) ∨ l ∈ S := by
    intro r hr l hl hlr
    have h1 : l ∣ 2 ^ (8 * p + 1) * 8631514233 * ∏ r ∈ S, r := by
      rw [← E]
      exact Dvd.dvd.mul_left (hlr.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hr)) _
    rcases prime_dvd_rhs hSprime hl (8 * p) h1 with h | h | h
    · left
      rw [h]
      simp
    · left
      rcases h with h | h | h | h | h | h <;> rw [h] <;> simp
    · right
      exact h
  -- no square of an element of S divides the product of the r+1
  have hsq : ∀ l ∈ S, ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1) := by
    intro l hl hsqd
    have hlprime := hSprime l hl
    have hl127 := (hS l hl).1
    have h1 : l ^ 2 ∣ 2 ^ (8 * p + 1) * 8631514233 * ∏ r ∈ S, r := by
      rw [← E]
      exact Dvd.dvd.mul_left hsqd _
    have hprodl : ∏ r ∈ S, r = l * ∏ r ∈ S.erase l, r :=
      (Finset.mul_prod_erase S (fun r => r) hl).symm
    rw [hprodl] at h1
    have h2 : l * l ∣ l * (2 ^ (8 * p + 1) * 8631514233 * ∏ r ∈ S.erase l, r) := by
      have e : l * (2 ^ (8 * p + 1) * 8631514233 * ∏ r ∈ S.erase l, r) =
          2 ^ (8 * p + 1) * 8631514233 * (l * ∏ r ∈ S.erase l, r) := by ring
      rw [e, ← pow_two]
      exact h1
    have h3 := (Nat.mul_dvd_mul_iff_left hlprime.pos).mp h2
    rcases prime_dvd_rhs (S := S.erase l)
        (fun s hs => hSprime s (Finset.mem_of_mem_erase hs)) hlprime (8 * p) h3 with h | h | h
    · omega
    · rcases h with h | h | h | h | h | h <;> omega
    · exact (Finset.mem_erase.mp h).1 rfl
  -- the five constant primes are each supplied exactly once
  have hsp : ∀ l ∈ ({31, 47, 71, 73, 127} : Finset ℕ),
      l ∣ ∏ r ∈ S, (r + 1) ∧ ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1) := by
    intro l hl
    obtain ⟨hlp, hlC, hlC2, hl127, hl2⟩ := special_facts l hl
    constructor
    · have h1 : l ∣ (2 ^ (8 * p) + 1) / 257 * 2 ^ 42 * ∏ r ∈ S, (r + 1) := by
        rw [E]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hlC _) _
      rcases (Nat.Prime.dvd_mul hlp).mp h1 with h | h
      · rcases (Nat.Prime.dvd_mul hlp).mp h with h | h
        · rcases hK l hlp h with h' | h'
          · omega
          · have h'' := Nat.le_of_dvd (by omega) h'
            omega
        · have h' := (Nat.prime_dvd_prime_iff_eq hlp Nat.prime_two).mp (hlp.dvd_of_dvd_pow h)
          omega
      · exact h
    · intro hsqd
      have h1 : l ^ 2 ∣ 8631514233 * (2 ^ (8 * p + 1) * ∏ r ∈ S, r) := by
        have e : 8631514233 * (2 ^ (8 * p + 1) * ∏ r ∈ S, r) =
            (2 ^ (8 * p) + 1) / 257 * 2 ^ 42 * ∏ r ∈ S, (r + 1) := by
          rw [E]
          ring
        rw [e]
        exact Dvd.dvd.mul_left hsqd _
      have hcop : Nat.Coprime (l ^ 2) (2 ^ (8 * p + 1) * ∏ r ∈ S, r) := by
        apply Nat.Coprime.pow_left
        apply Nat.Coprime.mul_right
        · exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hlp Nat.prime_two).mpr (by omega))
        · exact Nat.Coprime.prod_right (fun r hr =>
            (Nat.coprime_primes hlp (hSprime r hr)).mpr (by have := (hS r hr).1; omega))
      exact hlC2 (hcop.dvd_of_dvd_mul_right h1)
  exact ⟨fun r hr => ⟨(hS r hr).2.1, hmin r hr, (hS r hr).2.2⟩, hcl, hsq, hsp, hw.1, hw.2⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro g1 g2 g3
  refine ⟨0, ?_⟩
  intro p S
  dsimp only
  intro hp hp53 hK hS E _ h3 hq hmem hmin
  exfalso
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := core p S hp hp53 hK hS E hmin
  obtain ⟨q, hqS, hq127, _, hcase⟩ := hq
  rcases hcase with h | h
  · exact g3 S c1 hmem c2 c3 c4 h3 ⟨q, hqS, hq127, h⟩ c5 c6
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact g1 S c1 hmem c2 c3 c4 h3 ⟨q, hqS, hq127, Or.inl h⟩ c5 c6
    · exact g1 S c1 hmem c2 c3 c4 h3 ⟨q, hqS, hq127, Or.inr h⟩ c5 c6
    · exact g2 S c1 hmem c2 c3 c4 h3 ⟨q, hqS, hq127, Or.inl h⟩ c5 c6
    · exact g2 S c1 hmem c2 c3 c4 h3 ⟨q, hqS, hq127, Or.inr h⟩ c5 c6

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1

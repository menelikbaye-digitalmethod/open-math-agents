import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H2.R1.H4.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H2.R1.H4
-- Credit: @JinhyeokYun
-- uses note #372557

/-!
The power-of-two leaf of the exponent-seven case, reduced to an interval gap that mentions
neither n nor a.

Write a = v_2(n) = 2^r and let P be the residual set, so that
(2^a+1) * 256 * prod (p+1) = 2^(a+1) * 243 * prod p. Since a is even, 2^a+1 is 2 mod 3 and has a
prime factor t that is 2 mod 3. The leaf hypothesis gives 2a | t-1, hence t >= 2a+1, and the
balance puts t in P. Delete it: Q = P \ {t}. Then

* every prime factor of p+1 (p in Q) is 2, 3 or lies in Q (it cannot be t, because t already
  divides 2^a+1 and occurs only once on the right);
* no l in Q has l^2 dividing prod_Q (p+1), and 3^5 does not divide prod_Q (p+1), because t+1
  already takes one of the five threes;
* (256/243) * prod_Q (1+1/p) = 2 * 2^a * t / ((2^a+1) * (t+1)), which is below 2 and, once
  a > 2^122 (so t > 2^123), at least 2^121 / (2^120 + 1).

So a > 2^122 would give a set Q with these closure properties whose normalised abundancy lies
in [2^121/(2^120+1), 2). H1 and H2 say that no such Q exists, split by whether 5 is in Q; they
are pure statements about finite sets of primes. The deletion idea and the target interval are
from note #372557 by @endrehj, who reports an exact search (Python) that finds no such Q; that
search is not re-checked here. main proves the deduction above, with A = 2^122.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1_H4_R3

/-- Interval gap for closed prime sets containing 5. -/
def H1 : Prop :=
  ∀ Q : Finset ℕ, 5 ∈ Q →
    (∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ)) →
    (∀ p ∈ Q, ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2 ∨ l = 3 ∨ l ∈ Q) →
    (∀ l ∈ Q, ¬ l ^ 2 ∣ ∏ p ∈ Q, (p + 1)) →
    ¬ 3 ^ 5 ∣ ∏ p ∈ Q, (p + 1) →
    2 ^ 121 * 243 * (∏ p ∈ Q, p) ≤ (2 ^ 120 + 1) * 256 * (∏ p ∈ Q, (p + 1)) →
    256 * (∏ p ∈ Q, (p + 1)) < 486 * (∏ p ∈ Q, p) → False

/-- Interval gap for closed prime sets not containing 5. -/
def H2 : Prop :=
  ∀ Q : Finset ℕ, 5 ∉ Q →
    (∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ)) →
    (∀ p ∈ Q, ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2 ∨ l = 3 ∨ l ∈ Q) →
    (∀ l ∈ Q, ¬ l ^ 2 ∣ ∏ p ∈ Q, (p + 1)) →
    ¬ 3 ^ 5 ∣ ∏ p ∈ Q, (p + 1) →
    2 ^ 121 * 243 * (∏ p ∈ Q, p) ≤ (2 ^ 120 + 1) * 256 * (∏ p ∈ Q, (p + 1)) →
    256 * (∏ p ∈ Q, (p + 1)) < 486 * (∏ p ∈ Q, p) → False

/-- A number that is 2 mod 3 has a prime factor that is 2 mod 3. -/
lemma exists_prime_mod_three : ∀ n : ℕ, n % 3 = 2 → ∃ t : ℕ, t.Prime ∧ t ∣ n ∧ t % 3 = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hp : n.Prime
    · exact ⟨n, hp, dvd_rfl, hn⟩
    · have h2 : 2 ≤ n := by omega
      obtain ⟨d, hdn, hd2, hdlt⟩ := Nat.exists_dvd_of_not_prime2 h2 hp
      obtain ⟨m, rfl⟩ := hdn
      have hm2 : 2 ≤ m := by
        rcases Nat.lt_or_ge m 2 with h | h
        · interval_cases m <;> omega
        · exact h
      have hmul := Nat.mul_mod d m 3
      rcases (by omega : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2) with h | h | h
      · rw [hmul, h] at hn
        simp at hn
      · have hm : m % 3 = 2 := by
          rw [hmul, h, one_mul, Nat.mod_mod] at hn
          exact hn
        obtain ⟨t, ht, htm, ht3⟩ := ih m (by nlinarith) hm
        exact ⟨t, ht, Dvd.dvd.mul_left htm d, ht3⟩
      · obtain ⟨t, ht, htd, ht3⟩ := ih d hdlt h
        exact ⟨t, ht, Dvd.dvd.mul_right htd m, ht3⟩

lemma two_pow_add_one_mod_three (k : ℕ) : (2 ^ (k + k) + 1) % 3 = 2 := by
  have h : 2 ^ (k + k) = 4 ^ k := by
    rw [← two_mul, pow_mul]
    norm_num
  have h4 : 4 ^ k % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [h]
  omega

lemma prime_dvd_prod_primes {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) {l : ℕ} (hl : l.Prime)
    (h : l ∣ ∏ s ∈ S, s) : l ∈ S := by
  obtain ⟨s, hs, hls⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hl) _).mp h
  have e := (Nat.prime_dvd_prime_iff_eq hl (hS s hs)).mp hls
  rw [e]
  exact hs

lemma prime_dvd_rhs {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) {l : ℕ} (hl : l.Prime) (a : ℕ)
    (h : l ∣ 2 ^ (a + 1) * 243 * ∏ s ∈ S, s) : l = 2 ∨ l = 3 ∨ l ∈ S := by
  rcases (Nat.Prime.dvd_mul hl).mp h with h1 | h1
  · rcases (Nat.Prime.dvd_mul hl).mp h1 with h2 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h2))
    · refine Or.inr (Or.inl ?_)
      have h243 : (243 : ℕ) = 3 ^ 5 := by norm_num
      rw [h243] at h2
      exact (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp (hl.dvd_of_dvd_pow h2)
  · exact Or.inr (Or.inr (prime_dvd_prod_primes hS hl h1))

lemma ineq_aux (K X t : ℕ) (hX : 1 ≤ X) (htX : t ≤ X + 1) (ht : 8 * K ≤ t) :
    K * (X + 1) * (t + 1) ≤ (K + 1) * (X * t) := by
  have k1 : X * (8 * K) ≤ X * t := Nat.mul_le_mul_left X ht
  have k2 : K * (t + 1) ≤ K * (7 * X) := Nat.mul_le_mul_left K (by omega)
  nlinarith [k1, k2]

/-- The two-sided bound on the normalised abundancy of the set left after deleting t. -/
lemma bounds (a t N D : ℕ) (hN : 0 < N)
    (ht1 : 8 * 2 ^ 120 ≤ t) (ht2 : t ≤ 2 ^ a + 1)
    (E : (2 ^ a + 1) * 256 * ((t + 1) * N) = 2 ^ (a + 1) * 243 * (t * D)) :
    2 ^ 121 * 243 * D ≤ (2 ^ 120 + 1) * 256 * N ∧ 256 * N < 486 * D := by
  have hX : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h3 : (2 ^ a + 1) * (t + 1) * (256 * N) = 2 ^ a * t * (486 * D) := by
    calc (2 ^ a + 1) * (t + 1) * (256 * N) = (2 ^ a + 1) * 256 * ((t + 1) * N) := by ring
      _ = 2 ^ (a + 1) * 243 * (t * D) := E
      _ = 2 ^ a * t * (486 * D) := by rw [pow_succ]; ring
  constructor
  · by_contra hlow'
    have hlow := not_le.mp hlow'
    have key := ineq_aux (2 ^ 120) (2 ^ a) t hX ht2 ht1
    have m1 : (2 ^ 120 + 1) * 256 * N * ((2 ^ a + 1) * (t + 1)) <
        2 ^ 121 * 243 * D * ((2 ^ a + 1) * (t + 1)) :=
      mul_lt_mul_of_pos_right hlow (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    have m2 : (2 ^ 120 + 1) * 256 * N * ((2 ^ a + 1) * (t + 1)) =
        (2 ^ 120 + 1) * (2 ^ a * t * (486 * D)) := by
      rw [← h3]
      ring
    have m3 : 2 ^ 121 * 243 * D * ((2 ^ a + 1) * (t + 1)) =
        486 * D * (2 ^ 120 * (2 ^ a + 1) * (t + 1)) := by ring
    have m4 : 486 * D * (2 ^ 120 * (2 ^ a + 1) * (t + 1)) ≤
        486 * D * ((2 ^ 120 + 1) * (2 ^ a * t)) := Nat.mul_le_mul_left _ key
    have m5 : 486 * D * ((2 ^ 120 + 1) * (2 ^ a * t)) =
        (2 ^ 120 + 1) * (2 ^ a * t * (486 * D)) := by ring
    rw [m2, m3] at m1
    rw [m5] at m4
    exact absurd (lt_of_lt_of_le m1 m4) (lt_irrefl _)
  · by_contra hge'
    have hge := not_lt.mp hge'
    have h1 : 2 ^ a * t * (486 * D) ≤ 2 ^ a * t * (256 * N) := Nat.mul_le_mul_left _ hge
    have h0 : 2 ^ a * t < (2 ^ a + 1) * (t + 1) := by nlinarith [hX]
    have h2 : 2 ^ a * t * (256 * N) < (2 ^ a + 1) * (t + 1) * (256 * N) :=
      mul_lt_mul_of_pos_right h0 (Nat.mul_pos (by norm_num) hN)
    rw [h3] at h2
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)

/-- The factor 3 of t+1 leaves at most four threes for the remaining set. -/
lemma three_bound (a t N D : ℕ) (h3t : 3 ∣ t + 1)
    (E : (2 ^ a + 1) * 256 * ((t + 1) * N) = 2 ^ (a + 1) * 243 * (t * D))
    (hcop : ¬ 3 ∣ 2 ^ (a + 1) * (t * D)) : ¬ 3 ^ 5 ∣ N := by
  intro h35
  apply hcop
  have h1 : 3 * 3 ^ 5 ∣ (t + 1) * N := Nat.mul_dvd_mul h3t h35
  have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (a + 1) * (t * D)) := by
    have e : 3 ^ 5 * (2 ^ (a + 1) * (t * D)) = (2 ^ a + 1) * 256 * ((t + 1) * N) := by
      rw [E]
      ring
    rw [e, mul_comm (3 ^ 5) 3]
    exact Dvd.dvd.mul_left h1 _
  exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3 ^ 5)).mp h2

/-- The arithmetic core: a balance with a > 2^122 produces a set excluded by H1 or H2. -/
lemma core (g1 : H1) (g2 : H2) (a : ℕ) (P : Finset ℕ) (ha : 2 ^ 122 < a) (heven : Even a)
    (hq : ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → 3 < q ∧ 2 * a ∣ q - 1)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ))
    (E : (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 243 * (∏ p ∈ P, p)) :
    False := by
  have hPprime : ∀ s ∈ P, s.Prime := fun s hs => (hP s hs).1
  -- a prime factor t of 2^a+1 that is 2 mod 3
  obtain ⟨k, hk⟩ := heven
  have hmod : (2 ^ a + 1) % 3 = 2 := by
    rw [hk]
    exact two_pow_add_one_mod_three k
  obtain ⟨t, ht, htd, ht3⟩ := exists_prime_mod_three _ hmod
  obtain ⟨ht3', hta⟩ := hq t ht htd
  have htbig : 2 * a + 1 ≤ t := by
    have h := Nat.le_of_dvd (by omega) hta
    omega
  have htP : t ∈ P := by
    have h1 : t ∣ 2 ^ (a + 1) * 243 * ∏ p ∈ P, p := by
      rw [← E]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right htd _) _
    rcases prime_dvd_rhs hPprime ht a h1 with h | h | h
    · omega
    · omega
    · exact h
  have hQprime : ∀ s ∈ P.erase t, s.Prime := fun s hs => hPprime s (Finset.mem_of_mem_erase hs)
  have hprodP : ∏ p ∈ P, p = t * ∏ p ∈ P.erase t, p :=
    (Finset.mul_prod_erase P (fun p => p) htP).symm
  have hprodP1 : ∏ p ∈ P, (p + 1) = (t + 1) * ∏ p ∈ P.erase t, (p + 1) :=
    (Finset.mul_prod_erase P (fun p => p + 1) htP).symm
  have E' : (2 ^ a + 1) * 256 * ((t + 1) * ∏ p ∈ P.erase t, (p + 1)) =
      2 ^ (a + 1) * 243 * (t * ∏ p ∈ P.erase t, p) := by
    rw [← hprodP, ← hprodP1]
    exact E
  have hNpos : 0 < ∏ p ∈ P.erase t, (p + 1) := Finset.prod_pos (fun p _ => Nat.succ_pos p)
  -- membership
  have hQ1 : ∀ p ∈ P.erase t, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ) :=
    fun p hp => hP p (Finset.mem_of_mem_erase hp)
  -- closure
  have hQ2 : ∀ p ∈ P.erase t, ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2 ∨ l = 3 ∨ l ∈ P.erase t := by
    intro p hp l hl hlp
    have hpP := Finset.mem_of_mem_erase hp
    have h1 : l ∣ 2 ^ (a + 1) * 243 * ∏ p ∈ P, p := by
      rw [← E]
      exact Dvd.dvd.mul_left (hlp.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hpP)) _
    rcases prime_dvd_rhs hPprime hl a h1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (Finset.mem_erase.mpr ⟨?_, h⟩))
      intro hlt
      rw [hlt] at hlp
      have h2 : t * t ∣ (2 ^ a + 1) * ∏ p ∈ P.erase t, (p + 1) :=
        Nat.mul_dvd_mul htd (hlp.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))
      have h3 : t * t ∣ t * (2 ^ (a + 1) * 243 * ∏ p ∈ P.erase t, p) := by
        have e : t * (2 ^ (a + 1) * 243 * ∏ p ∈ P.erase t, p) =
            (2 ^ a + 1) * (∏ p ∈ P.erase t, (p + 1)) * (256 * (t + 1)) := by
          calc t * (2 ^ (a + 1) * 243 * ∏ p ∈ P.erase t, p)
              = 2 ^ (a + 1) * 243 * (t * ∏ p ∈ P.erase t, p) := by ring
            _ = (2 ^ a + 1) * 256 * ((t + 1) * ∏ p ∈ P.erase t, (p + 1)) := E'.symm
            _ = (2 ^ a + 1) * (∏ p ∈ P.erase t, (p + 1)) * (256 * (t + 1)) := by ring
        rw [e]
        exact Dvd.dvd.mul_right h2 _
      have h4 : t ∣ 2 ^ (a + 1) * 243 * ∏ p ∈ P.erase t, p :=
        (Nat.mul_dvd_mul_iff_left ht.pos).mp h3
      rcases prime_dvd_rhs hQprime ht a h4 with h | h | h
      · omega
      · omega
      · exact (Finset.mem_erase.mp h).1 rfl
  -- no square of an element of Q divides the product of the p+1
  have hQ3 : ∀ l ∈ P.erase t, ¬ l ^ 2 ∣ ∏ p ∈ P.erase t, (p + 1) := by
    intro l hl hsq
    have hlP := Finset.mem_of_mem_erase hl
    have hlprime := hPprime l hlP
    have hl3 := (hP l hlP).2.1
    have h1 : l ^ 2 ∣ 2 ^ (a + 1) * 243 * ∏ p ∈ P, p := by
      rw [← E, hprodP1]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hsq _) _
    have hprodl : ∏ p ∈ P, p = l * ∏ p ∈ P.erase l, p :=
      (Finset.mul_prod_erase P (fun p => p) hlP).symm
    rw [hprodl] at h1
    have h2 : l * l ∣ l * (2 ^ (a + 1) * 243 * ∏ p ∈ P.erase l, p) := by
      have e : l * (2 ^ (a + 1) * 243 * ∏ p ∈ P.erase l, p) =
          2 ^ (a + 1) * 243 * (l * ∏ p ∈ P.erase l, p) := by ring
      rw [e, ← pow_two]
      exact h1
    have h3 := (Nat.mul_dvd_mul_iff_left hlprime.pos).mp h2
    rcases prime_dvd_rhs (S := P.erase l)
        (fun s hs => hPprime s (Finset.mem_of_mem_erase hs)) hlprime a h3 with h | h | h
    · omega
    · omega
    · exact (Finset.mem_erase.mp h).1 rfl
  -- at most four threes are left
  have hQ4 : ¬ 3 ^ 5 ∣ ∏ p ∈ P.erase t, (p + 1) := by
    refine three_bound a t _ _ (Nat.dvd_of_mod_eq_zero (by omega)) E' ?_
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
    · have h' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h)
      omega
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
      · have h' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp h
        omega
      · have hmem := prime_dvd_prod_primes hQprime Nat.prime_three h
        have h' := (hQ1 3 hmem).2.1
        omega
  -- the interval
  have ht1 : 8 * 2 ^ 120 ≤ t := by
    have h8 : (8 : ℕ) * 2 ^ 120 = 2 * 2 ^ 122 := by norm_num
    rw [h8]
    calc 2 * 2 ^ 122 ≤ 2 * a := Nat.mul_le_mul_left 2 ha.le
      _ ≤ t := by omega
  have ht2 : t ≤ 2 ^ a + 1 := Nat.le_of_dvd (Nat.succ_pos _) htd
  obtain ⟨hlow, hupp⟩ := bounds a t _ _ hNpos ht1 ht2 E'
  by_cases h5 : 5 ∈ P.erase t
  · exact g1 (P.erase t) h5 hQ1 hQ2 hQ3 hQ4 hlow hupp
  · exact g2 (P.erase t) h5 hQ1 hQ2 hQ3 hQ4 hlow hupp

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1.H4 := by
  intro g1 g2
  refine ⟨2 ^ 122, fun n _ _ _ _ hr hq hP => ?_⟩
  by_contra hlt'
  have hlt := not_le.mp hlt'
  obtain ⟨r, hr7, hra⟩ := hr
  obtain ⟨P, hp, E, -, -⟩ := hP
  have heven : Even (padicValNat 2 n) := by
    rw [hra]
    exact Nat.even_pow.mpr ⟨even_two, by omega⟩
  exact core g1 g2 (padicValNat 2 n) P hlt heven
    (fun q hq1 hq2 => ⟨(hq q hq1 hq2).2.1, (hq q hq1 hq2).2.2.2⟩) hp E

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1_H4_R3

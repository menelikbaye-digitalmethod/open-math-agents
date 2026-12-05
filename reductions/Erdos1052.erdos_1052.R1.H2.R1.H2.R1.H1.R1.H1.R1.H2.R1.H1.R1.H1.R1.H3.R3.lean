import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# A bounded simple prime with a prime odd part in its successor

In the thin H3 family, every admissible n has a simple prime divisor q
between 68378 and 150000000, with q+1 = 2^k*z for a repeated odd prime z
of n and 1 ≤ k ≤ 12. Odd k forces z ≡ 1 modulo 3. Even k forces z ≡ 2
modulo 3, which also forces the exponent of z in n to be even.

The proof estimates the product over actual simple prime divisors.
Composite odd parts contribute a separately bounded tail. For a fixed
prime odd part, successive dyadic successors at least double. If every
such q exceeded the cutoff, all 298 possible fibers together with the
composite tail would fall below the H3 abundance requirement.

The product and path arguments adapt Erdos1052C11.quad_tail,
Erdos1052C11.nleaf3, Erdos1052C19.masterU_48, and the H3 estimate
in the canonical parent reduction by @tinhnhatpham (PR #41975).
-/

namespace Erdos1052ActualLeafMaster

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.Erdos1052C21


set_option maxHeartbeats 800000 in
theorem masterU48_actual {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 281474976710657 / 281474976710656 * (β 3 * β 7 * β 31 * β 127) *
      (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine hD _ (fun q hq => hLP q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) *
      (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have h17' : (0 : ℚ) ≤ β 131071 := by linarith
    have h19' : (0 : ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 281474976710657 / 281474976710656 := by
    have h2 : (2 : ℚ) ^ 48 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hinv : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 48 := one_div_le_one_div_of_le (by positivity) h2
    have h48 : (2 : ℚ) ^ 48 = 281474976710656 := by norm_num
    rw [h48] at hinv
    linarith
  have hP0 : (0 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun p _ => by positivity
  have hP_le : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) :=
    hpath.trans hprodL
  have hstep1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
      281474976710657 / 281474976710656 * (1 + 1 / (125000 * 5000)) :=
    mul_le_mul hT hKr (div_nonneg (Nat.cast_nonneg _) hKq.le) (by norm_num)
  have hstep2 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤
      (281474976710657 / 281474976710656 * (1 + 1 / (125000 * 5000))) *
        ((1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) *
          (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) :=
    mul_le_mul hstep1 hP_le hP0 (by norm_num)
  linarith

set_option maxHeartbeats 800000 in
theorem node_H3_actual {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (hD : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - (843 / 100000000 : ℚ)))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h8191 : 8191 ∈ P)
    (h16 : 16381 ∈ P) (h19423 : 19423 ∉ P) (h126 : 126943 ∉ P) (h131 : 131071 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    rcases hs 127 h (by norm_num) with e | e | e | e | e <;> norm_num at e
  have h3967N : 3967 ∉ N := fun h => by have := hN25 3967 h; omega
  have h8191N : 8191 ∉ N := fun h => by have := hN25 8191 h; omega
  have h16N : 16381 ∉ N := fun h => by have := hN25 16381 h; omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 3967 h3967 hd (by norm_num)
  have T8191 : ∀ p ∈ P, 8191 ∣ p + 1 → p = 16381 := fun p hp hd =>
    S2 8191 (by norm_num) (by norm_num) h8191N p hp 16381 h16 hd (by decide)
  have gap := gap9_8191 hP hN hK hKK1 E m3 m5 m7 m19 m31 h223 h607 h3967 h8191
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      25000 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨
        r = 3967 ∨ r = 8191 ∨ 13215 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hN25 r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      by_cases e3967 : r = 3967; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e3967)))))))
      by_cases e8191 : r = 8191; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e8191))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (gap r hrP e3 e5 e7 e19 e31 e223 e607 e3967 e8191)))))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872))) else
      if p = 19 then 20 / 19 * (608 / 607 * (9943874 / 9943872)) else
      if p = 607 then 608 / 607 * (9943874 / 9943872) else
      if p = 7 then 8 / 7 * (224 / 223 * (1769282 / 1769280)) else
      if p = 223 then 224 / 223 * (1769282 / 1769280) else
      if p = 31 then 32 / 31 * (3968 / 3967 * (2031104 / 2031102)) else
      if p = 3967 then 3968 / 3967 * (2031104 / 2031102) else
      if p = 127 then 1 else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else
      if p = 16381 then 16382 / 16381 * (33548288 / 33548286) else
      if p = 131071 then 1 else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048572) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (9943874 / 9943872)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (9943874 / 9943872) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1769282 / 1769280)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1769282 / 1769280) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3967 * (2031104 / 2031102)) := by rw [hβ]; norm_num
  have b3967 : β 3967 = 3968 / 3967 * (2031104 / 2031102) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (33548288 / 33548286) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 1 := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048572) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 3967 →
      c ≠ 127 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 524287 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e3967, if_neg e127, if_neg e8191, if_neg e16, if_neg e131, if_neg e524]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e3967 : p = 3967; · subst e3967; rw [b3967]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16 : p = 16381; · subst e16; rw [b16381]; norm_num
    by_cases e131 : p = 131071; · subst e131; exact absurd hp h131
    by_cases e524 : p = 524287; · subst e524; rw [b524287]; norm_num
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine masterU48_actual hP hN hK hKr hNb (843 / 100000000) (by norm_num) hD E
    hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 9943873 ≤ p := T607_9943873 (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h19423 (h ▸ hp))
      rw [b607]
      exact step_ge (c := 607) (t := 9943873) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 1769281 ≤ p := T223_1769281 (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
      rw [b223]
      exact step_ge (c := 223) (t := 1769281) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31; · subst e31; obtain rfl : p = 3967 := T31 p hp hd; rw [b31, b3967]; norm_num
    by_cases e3967 : c = 3967
    · subst e3967
      have hge : 2031103 ≤ p := T3967_2031103 (hP p hp).1 hd
        (S4b 3967 (by norm_num) (by norm_num) h3967N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 7933 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h126 (h ▸ hp))
      rw [b3967]
      exact step_ge (c := 3967) (t := 2031103) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191; · subst e8191; obtain rfl : p = 16381 := T8191 p hp hd; rw [b8191, b16381]; norm_num
    by_cases e16 : c = 16381
    · subst e16
      have hge : 33548287 ≤ p := T16381_33548287 (hP p hp).1 hd
        (S4b 16381 (by norm_num) (by norm_num) h16N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b16381]
      exact step_ge (c := 16381) (t := 33548287) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131 : c = 131071; · subst e131; exact absurd hc h131
    by_cases e524 : c = 524287
    · subst e524
      have hge : 1048573 ≤ p := by
        have := two_mul_le (hP 524287 hc).1 (by norm_num) (hP p hp).1 (hP p hp).2 hd
        omega
      rw [b524287]
      exact step_ge (c := 524287) (t := 1048573) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b131071]
  · rw [b524287]; norm_num
  · rw [b3, b7, b31, b127, b8191, b131071, b524287]; norm_num


end Erdos1052ActualLeafMaster

namespace Erdos1052ActualCompositeLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.Erdos1052C21

theorem composite_reciprocal_tail {N : Finset ℕ}
    (hN : ∀ z ∈ N, z.Prime ∧ 25000 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N)
    (hout : ∀ u ∈ U, u ∉ N) : ∑ u ∈ U, (1 / (u : ℚ)) ≤ 1 / 300000000 := by
  have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 + 1 / 24999 :=
    prod_recip_25000 (fun z hz => (hN z hz).2) hY5
  set Uout := U.filter (fun u => u ∉ N)
  have hdisj : Disjoint N Uout := Finset.disjoint_left.mpr fun z hzN hzU =>
    (Finset.mem_filter.mp hzU).2 hzN
  have h1NU : 1 ∉ N ∪ Uout := by
    intro h1
    rcases Finset.mem_union.mp h1 with h1N | h1U
    · have := (hN 1 h1N).2; omega
    · exact (hU 1 (Finset.mem_filter.mp h1U).1).2.1 rfl
  have hsmooth_NU : 1 + ∑ z ∈ N, (1 / (z : ℚ)) + ∑ u ∈ Uout, (1 / (u : ℚ)) ≤
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
    have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 (N ∪ Uout)) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
          have := hr.two_le; omega)⟩
      · rcases Finset.mem_union.mp hu' with huN | huU
        · exact ⟨(hN u huN).1.ne_zero, fun r hr hd => by
            rwa [(Nat.prime_dvd_prime_iff_eq hr (hN u huN).1).mp hd]⟩
        · exact ⟨(hU u (Finset.mem_filter.mp huU).1).1, (hU u (Finset.mem_filter.mp huU).1).2.2⟩)
    rw [Finset.sum_insert h1NU, Finset.sum_union hdisj] at hs
    simp only [Nat.cast_one, div_one] at hs
    linarith
  have hprod_eq : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) = ∏ z ∈ N, (1 + 1 / ((z : ℚ) - 1)) := by
    refine Finset.prod_congr rfl fun z hz => ?_
    have hz' : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
    have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  set s : ℚ := ∑ z ∈ N, (1 / ((z : ℚ) - 1))
  have ha_nn : ∀ z ∈ N, (0 : ℚ) ≤ 1 / ((z : ℚ) - 1) := fun z hz => by
    have hz' : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
    exact div_nonneg zero_le_one (by linarith)
  have hs_nn : 0 ≤ s := Finset.sum_nonneg ha_nn
  have hs_le : s ≤ 1 / 24999 := by
    have hlow := one_add_sum_le_prod N (fun z => 1 / ((z : ℚ) - 1)) ha_nn
    rw [← hprod_eq] at hlow
    linarith
  have hprod_up : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 / (1 - s) := by
    rw [hprod_eq]
    exact prod_one_add_le_inv_one_sub N (fun z => 1 / ((z : ℚ) - 1)) ha_nn (by linarith)
  have hdiff : s - ∑ z ∈ N, (1 / (z : ℚ)) ≤ s / 25000 := by
    have hsub : s - ∑ z ∈ N, (1 / (z : ℚ)) = ∑ z ∈ N, (1 / ((z : ℚ) - 1) - 1 / (z : ℚ)) := by
      rw [Finset.sum_sub_distrib]
    rw [hsub, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun z hz => ?_
    have hz' : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
    have e : 1 / ((z : ℚ) - 1) - 1 / (z : ℚ) = 1 / ((z : ℚ) - 1) * (1 / (z : ℚ)) := by
      have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
      have hz0 : (z : ℚ) ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    have h1 : 1 / (z : ℚ) ≤ (25000 : ℚ)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hz'
    exact mul_le_mul_of_nonneg_left h1 (ha_nn z hz)
  have hUout_sum : ∑ u ∈ Uout, (1 / (u : ℚ)) ≤ 1 / 300000000 := by
    have hinv : 1 / (1 - s) - 1 - s = s * s / (1 - s) := by
      have hs1 : (1 : ℚ) - s ≠ 0 := by linarith
      field_simp; ring
    have hss : s * s / (1 - s) ≤ (1 / 24999) * (1 / 24999) / (1 - 1 / 24999) := by
      have hnum : s * s ≤ (1 / 24999) * (1 / 24999) :=
        mul_le_mul hs_le hs_le hs_nn (by norm_num)
      have hden : 1 - (1 : ℚ) / 24999 ≤ 1 - s := by linarith
      exact div_le_div₀ (by positivity) hnum (by norm_num) hden
    have hcomb : ∑ u ∈ Uout, (1 / (u : ℚ)) ≤ s * s / (1 - s) + s / 25000 := by linarith
    linarith
  have heq : Uout = U := Finset.filter_eq_self.mpr hout
  simpa only [heq] using hUout_sum

theorem nleaf3_actual {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (L : Finset ℕ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N)
    (hD : ∑ u ∈ L.image (fun q : ℕ => ((q + 1) / 2 ^ (q + 1).factorization 2 : ℕ)),
      (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q : ℕ => ((q + 1) / 2 ^ (q + 1).factorization 2 : ℕ)))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q : ℕ => ((q + 1) / 2 ^ (q + 1).factorization 2 : ℕ)) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := fun u hu' => by
    have huq : (3 : ℚ) ≤ u := by exact_mod_cast (h3 u hu').1
    split_ifs
    · exact div_nonneg (by norm_num) (by linarith)
    · exact div_nonneg (by norm_num) (by linarith)
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber3 (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ : ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D := by
    simpa only [hU] using hD
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]


/-- The composite smooth part of the residue-sensitive leaf charge. -/
theorem composite_weight_tail {N : Finset ℕ}
    (hN : ∀ z ∈ N, z.Prime ∧ 25000 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N)
    (hout : ∀ u ∈ U, u ∉ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      (4 / 3 * (75000 / 74996) : ℚ) / 300000000 := by
  have hUge : ∀ u ∈ U, 25000 ≤ u := fun u hu => by
    obtain ⟨h0,h1,hr⟩ := hU u hu
    have hmem := hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
    have := (hN _ hmem).2
    have := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    omega
  have hle : (∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4)
      else 2 / (3 * (u : ℚ) - 2))) ≤
      ∑ u ∈ U, (4 / 3 * (75000 / 74996) : ℚ) * (1 / (u : ℚ)) := by
    refine Finset.sum_le_sum fun u hu => ?_
    have h := xw_le (c := 25000) (by norm_num) (hUge u hu)
    norm_num at h ⊢
    exact h
  rw [← Finset.mul_sum] at hle
  have htail := mul_le_mul_of_nonneg_left (composite_reciprocal_tail hN hY5 U hU hout)
    (by norm_num : (0 : ℚ) ≤ 4 / 3 * (75000 / 74996))
  exact hle.trans (by simpa only [div_eq_mul_inv,one_mul] using htail)

/-- The image consists of the odd parts actually observed among the leaves. -/
theorem oddparts_smooth {N : Finset ℕ} (L : Finset ℕ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
      (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∀ u ∈ L.image (fun q : ℕ => ((q + 1) / 2 ^ (q + 1).factorization 2 : ℕ)),
      u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := by
  intro u hu
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
  have h0 := Nat.succ_ne_zero q
  refine ⟨(Nat.ordCompl_pos 2 h0).ne', (hL q hq).2.2.1, ?_⟩
  intro r hr hd
  have hodd := Nat.not_dvd_ordCompl Nat.prime_two h0
  exact (hL q hq).2.2.2 r hr (fun h2 => hodd (h2 ▸ hd))
    (hd.trans (Nat.ordCompl_dvd (q+1) 2))

/-- Only composite odd parts are charged. Prime odd-part fibers are not added. -/
theorem composite_leaves_bound {N : Finset ℕ}
    (hN : ∀ z ∈ N, z.Prime ∧ 25000 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) (L : Finset ℕ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
      (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N)
    (hout : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ∉ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      1 / (1 - (4 / 3 * (75000 / 74996) : ℚ) / 300000000) := by
  apply nleaf3_actual (fun z hz => ⟨(hN z hz).1, by have := (hN z hz).2; omega⟩)
    _ (by norm_num) L hL
  apply composite_weight_tail hN hY5 _ (oddparts_smooth L hL)
  intro u hu
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
  exact hout q hq

end Erdos1052ActualCompositeLeaves

namespace Erdos1052LeafFiberTail

private theorem doubling_tail_aux : ∀ (n : ℕ) (L : Finset ℕ) (X : ℕ),
    L.card = n → 5 ≤ X → (∀ q ∈ L, X ≤ q + 1) →
    (∀ q ∈ L, ∀ r ∈ L, q < r → 2 * (q + 1) ≤ r + 1) →
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (X : ℚ) / ((X : ℚ) - 4) := by
  intro n
  induction n with
  | zero =>
      intro L X hL hX _ _
      have hX' : (5 : ℚ) ≤ X := by exact_mod_cast hX
      rw [Finset.card_eq_zero.mp hL, Finset.prod_empty, le_div_iff₀ (by linarith)]
      linarith
  | succ n ih =>
      intro L X hcard hX hge hgap
      have hne : L.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨q, hqL, hqmin⟩ : ∃ q ∈ L, ∀ r ∈ L, q ≤ r :=
        ⟨L.min' hne, Finset.min'_mem L hne, fun r hr => Finset.min'_le L r hr⟩
      have hXq : X ≤ q + 1 := hge q hqL
      have ih' := ih (L.erase q) (2 * (q + 1))
        (by rw [Finset.card_erase_of_mem hqL, hcard]; rfl) (by omega)
        (fun r hr => hgap q hqL r (Finset.mem_of_mem_erase hr)
          (lt_of_le_of_ne (hqmin r (Finset.mem_of_mem_erase hr))
            (Finset.ne_of_mem_erase hr).symm))
        (fun r hr s hs => hgap r (Finset.mem_of_mem_erase hr) s
          (Finset.mem_of_mem_erase hs))
      have hX' : (5 : ℚ) ≤ X := by exact_mod_cast hX
      have hXq' : (X : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast hXq
      have hnonneg : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
        div_nonneg (by linarith) (by linarith)
      rw [← Finset.mul_prod_erase L _ hqL]
      calc
        ((q : ℚ) + 1) / ((q : ℚ) - 1) *
            ∏ r ∈ L.erase q, (((r : ℚ) + 1) / ((r : ℚ) - 1))
            ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) *
              (((2 * (q + 1) : ℕ) : ℚ) / (((2 * (q + 1) : ℕ) : ℚ) - 4)) :=
          mul_le_mul_of_nonneg_left ih' hnonneg
        _ ≤ ((q : ℚ) + 1) / (((q : ℚ) + 1) - 4) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
        _ ≤ (X : ℚ) / ((X : ℚ) - 4) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem doubling_tail (L : Finset ℕ) (X : ℕ) (hX : 5 ≤ X)
    (hge : ∀ q ∈ L, X ≤ q + 1)
    (hgap : ∀ q ∈ L, ∀ r ∈ L, q < r → 2 * (q + 1) ≤ r + 1) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (X : ℚ) / ((X : ℚ) - 4) :=
  doubling_tail_aux L.card L X rfl hX hge hgap

/-- Distinct members of a fixed dyadic fiber have successively doubled sizes. -/
theorem dyadic_fiber_gap {z q r : ℕ} (hq : ∃ k, q + 1 = 2 ^ k * z)
    (hr : ∃ k, r + 1 = 2 ^ k * z) (hqr : q < r) :
    2 * (q + 1) ≤ r + 1 := by
  obtain ⟨k, hk⟩ := hq
  obtain ⟨j, hj⟩ := hr
  have hkj : k < j := by
    by_contra h
    have hh := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (show j ≤ k by omega))
    omega
  have hh := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
    (show k + 1 ≤ j by omega))
  rw [pow_succ] at hh
  nlinarith

/-- Any finite part of a fixed fiber lying beyond a cutoff has a uniform tail. -/
theorem fiber_tail {z Q : ℕ} (L : Finset ℕ) (hQ : 5 ≤ Q)
    (hlarge : ∀ q ∈ L, Q < q)
    (hshape : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k * z) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (Q : ℚ) / ((Q : ℚ) - 4) := by
  exact doubling_tail L Q hQ (fun q hq => by have := hlarge q hq; omega)
    (fun q hq r hr hqr => dyadic_fiber_gap (hshape q hq) (hshape r hr) hqr)

theorem fiber_tail_reciprocal {z Q : ℕ} (L : Finset ℕ) (hQ : 5 ≤ Q)
    (hlarge : ∀ q ∈ L, Q < q)
    (hshape : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k * z) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - 4 / (Q : ℚ)) := by
  have hq : (5 : ℚ) ≤ Q := by exact_mod_cast hQ
  convert fiber_tail L hQ hlarge hshape using 1
  field_simp

end Erdos1052LeafFiberTail

namespace Erdos1052LeafBudget
open Finset
open scoped Classical


theorem actual_leaf_budget (S L : Finset ℕ) (hs : S.card ≤ 298)
    (hpos : ∀ q ∈ L, 1 < q)
    (hprime : ∀ z ∈ S, (∏ q ∈ L.filter (fun q => ((q+1) / 2^(q+1).factorization 2)=z), ((q:ℚ)+1)/((q:ℚ)-1)) ≤
      1/(1-4/150000000 : ℚ))
    (hcomp : (∏ q ∈ L.filter (fun q => ((q+1) / 2^(q+1).factorization 2) ∉ S), ((q:ℚ)+1)/((q:ℚ)-1)) ≤
      1/(1-(4/3*(75000/74996 : ℚ))/300000000)) :
    (∏ q ∈ L, ((q:ℚ)+1)/((q:ℚ)-1)) ≤ 1/(1-843/100000000 : ℚ) := by
  classical
  let LP := L.filter (fun q => ((q+1) / 2^(q+1).factorization 2) ∈ S)
  have hmap : ∀ q ∈ LP, ((q+1) / 2^(q+1).factorization 2) ∈ S := fun _ hq => (mem_filter.mp hq).2
  have hbound : (∏ q ∈ LP, ((q:ℚ)+1)/((q:ℚ)-1)) ≤ (1/(1-4/150000000 : ℚ))^298 := by
    rw [← prod_fiberwise_of_maps_to hmap]
    calc
      _ ≤ ∏ _z ∈ S, (1/(1-4/150000000 : ℚ)) := by
        apply prod_le_prod
        · intro z hz
          apply prod_nonneg
          intro q hq
          have hl := (mem_filter.mp (mem_filter.mp hq).1).1
          have hh : (1:ℚ)<q := by exact_mod_cast hpos q hl
          exact div_nonneg (by positivity) (by linarith)
        · intro z hz
          have eq : LP.filter (fun q => ((q+1) / 2^(q+1).factorization 2)=z) = L.filter (fun q => ((q+1) / 2^(q+1).factorization 2)=z) := by
            ext q
            simp only [LP,mem_filter]
            aesop
          rw [eq]
          exact hprime z hz
      _ = (1/(1-4/150000000 : ℚ))^S.card := by simp
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hs
  have hnn : (0:ℚ) ≤ ∏ q ∈ L.filter (fun q => ((q+1) / 2^(q+1).factorization 2) ∉ S), ((q:ℚ)+1)/((q:ℚ)-1) := by
    apply prod_nonneg
    intro q hq
    have hh : (1:ℚ)<q := by exact_mod_cast hpos q (mem_filter.mp hq).1
    exact div_nonneg (by positivity) (by linarith)
  have hh := mul_le_mul hbound hcomp hnn (by positivity)
  rw [← prod_filter_mul_prod_filter_not L (fun q => ((q+1) / 2^(q+1).factorization 2) ∈ S)]
  apply hh.trans
  decide +kernel

end Erdos1052LeafBudget

namespace Erdos1052PairSharpen

theorem pow_two_mod_three (k : ℕ) : 2^k % 3 = 2^(k % 2) % 3 := by
  have hk : k = 2*(k/2)+k%2 := by omega
  conv_lhs => rw [hk,pow_add,pow_mul]
  simp [Nat.mul_mod,Nat.pow_mod]

theorem pair_residue {q z k : ℕ} (heq : q+1 = 2^k*z)
    (hmod : (q+1) % 3 = 2) :
    (z % 3 = 1 ∧ Odd k) ∨ (z % 3 = 2 ∧ Even k) := by
  have hm := congrArg (fun x : ℕ => x % 3) heq
  rw [hmod,Nat.mul_mod,pow_two_mod_three] at hm
  have hklt := Nat.mod_lt k (by decide : 0 < 2)
  have hzlt := Nat.mod_lt z (by decide : 0 < 3)
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with hk | hk
  · right
    norm_num [hk] at hm
    exact ⟨by omega, Nat.even_iff.mpr hk⟩
  · left
    norm_num [hk] at hm
    exact ⟨by omega, Nat.odd_iff.mpr hk⟩

theorem pair_sharpen {q z k : ℕ} (hz : 25000 ≤ z) (hk : 0 < k)
    (heq : q+1 = 2^k*z) (hmod : (q+1) % 3 = 2) (hcut : q ≤ 150000000) :
    1 ≤ k ∧ k ≤ 12 ∧
      ((z % 3 = 1 ∧ Odd k) ∨ (z % 3 = 2 ∧ Even k)) := by
  refine ⟨hk, ?_, pair_residue heq hmod⟩
  by_contra! hlarge
  have hp : 2^13 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hlarge
  have hprod := Nat.mul_le_mul hp hz
  norm_num at hprod
  omega

end Erdos1052PairSharpen

namespace Erdos1052FiniteLeafPair
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.Erdos1052C21

set_option maxHeartbeats 1400000 in
theorem physical_leaf_pair {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h607 : 607 ∣ n) (h3967 : 3967 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) (hge : ∀ z ∈ S, 25000 ≤ z)
    (h8191 : 8191 ∣ n) (h16381 : 16381 ∣ n) (hn19 : ¬ 19423 ∣ n)
    (hgap : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) (h126 : 126943 ∣ n → 126943^2 ∣ n) (h131 : 131071 ∣ n → 131071^2 ∣ n) (hc : S.card ≤ 298) :
    ∃ z ∈ S, ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬q^2 ∣ n ∧ 68378 ≤ q ∧ q ≤ 150000000 ∧
      (q+1)%3=2 ∧ ∃ k : ℕ, 0 < k ∧ q+1=2^k*z := by
  classical
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := hKr0.trans (kk_bound_25000 hge hthin)
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, fun hx => absurd (hge q hx) (not_le.mpr hlt)⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m8191 := mem 8191 (by norm_num) h8191 (by norm_num) (by norm_num)
  have m16 := mem 16381 (by norm_num) h16381 (by norm_num) (by norm_num)
  have n19423 : 19423 ∉ P := fun hx => hn19 ((hmem 19423).mp hx).2.2.1
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := fun q hq hlt => by
    obtain ⟨hqp, hq2, hqn, hqS⟩ := (hmem q).mp hq
    have hnsq : ¬ q ^ 2 ∣ n := fun hsq => hqS ((hS q).mpr ⟨hqp, hq2, hsq⟩)
    rcases hgap q hqp hqn hnsq (lt_trans hlt (by norm_num)) with
      e | e | e | e | e | e | e | e | e | e | e
    · exact absurd e hq2
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
  have absent {q : ℕ} (hqp : q.Prime) (hq2 : q ≠ 2) (hqs : q ∣ n → q^2 ∣ n) :
      q ∉ P := by
    intro hq
    obtain ⟨_,_,hd,hs⟩ := (hmem q).mp hq
    exact hs ((hS q).mpr ⟨hqp,hq2,hqs hd⟩)
  by_contra hnopair
  apply Erdos1052ActualLeafMaster.node_H3_actual hP hNS hK hKr hKK1 hNb hge _ E h48 T3 T5 hs
    m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m16 n19423
    (absent (by norm_num) (by decide) h126) (absent (by norm_num) (by decide) h131)
  intro L hLP hL
  apply Erdos1052LeafBudget.actual_leaf_budget S L hc (fun q hq => (hP q (hLP hq)).1.one_lt)
  · intro z hz
    have shift {q : ℕ} (he : ((q+1) / 2^(q+1).factorization 2) = z) :
        q+1=2^(q+1).factorization 2*z := by
      rw [← he]
      exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
    apply Erdos1052LeafFiberTail.fiber_tail_reciprocal (z := z) _ (by norm_num)
    · intro q hq
      obtain ⟨hl,he⟩ := Finset.mem_filter.mp hq
      by_contra! hcut
      apply hnopair
      obtain ⟨hqp,hq2,hqn,hqS⟩ := (hmem q).mp (hLP hl)
      have hnsq : ¬q^2∣n := fun hd => hqS ((hS q).mpr ⟨hqp,hq2,hd⟩)
      have eq := shift he
      have hbig : 24999 ≤ q := by
        have hzq : z ≤ 2^(q+1).factorization 2*z := Nat.le_mul_of_pos_left _ (by positivity)
        rw [← eq] at hzq
        have hzge := hge z hz
        clear * - hzq hzge
        omega
      have hmin : 68378 ≤ q := by
        by_contra! hsmall
        have cases := hgap q hqp hqn hnsq hsmall
        clear * - cases hbig
        rcases cases with e|e|e|e|e|e|e|e|e|e|e <;> omega
      refine ⟨z,hz,q,hqp,hqn,hnsq,hmin,hcut,(hL q hl).2.1,(q+1).factorization 2,?_,eq⟩
      exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) (hL q hl).1
    · intro q hq
      exact ⟨(q+1).factorization 2,shift (Finset.mem_filter.mp hq).2⟩
  · apply Erdos1052ActualCompositeLeaves.composite_leaves_bound
      (fun z hz => ⟨(hNS z hz).1,hge z hz⟩) hthin
    · exact fun q hq => hL q (Finset.mem_filter.mp hq).1
    · exact fun _ hq => (Finset.mem_filter.mp hq).2

end Erdos1052FiniteLeafPair

namespace Erdos1052FiniteLeafPair
theorem sharp_leaf_pair {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h607 : 607 ∣ n) (h3967 : 3967 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) (hge : ∀ z ∈ S, 25000 ≤ z)
    (h8191 : 8191 ∣ n) (h16381 : 16381 ∣ n) (hn19 : ¬ 19423 ∣ n)
    (hgap : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) (h126 : 126943 ∣ n → 126943^2 ∣ n) (h131 : 131071 ∣ n → 131071^2 ∣ n) (hc : S.card ≤ 298) :
    ∃ z ∈ S, ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬q^2 ∣ n ∧ 68378 ≤ q ∧ q ≤ 150000000 ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 12 ∧ q+1=2^k*z ∧
        ((z%3=1 ∧ Odd k) ∨ (z%3=2 ∧ Even k)) := by
  obtain ⟨z,hz,q,hqp,hqn,hqs,hl,hu,hm,k,hk,he⟩ :=
    physical_leaf_pair h hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 h3967 h48 hthin hge
      h8191 h16381 hn19 hgap h126 h131 hc
  obtain ⟨hk',h12,hr⟩ := Erdos1052PairSharpen.pair_sharpen (hge z hz) hk he hm hu
  exact ⟨z,hz,q,hqp,hqn,hqs,hl,hu,k,hk',h12,he,hr⟩

end Erdos1052FiniteLeafPair

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R3

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 68378 ≤ q → q ≤ 150000000 →
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    ∀ z k : ℕ, z ∈ S → q ∣ n → ¬ q ^ 2 ∣ n →
    1 ≤ k → k ≤ 12 → q + 1 = 2 ^ k * z → z % 3 = 1 → Odd k → a ≤ A

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 68378 ≤ q → q ≤ 150000000 →
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    ∀ z k : ℕ, z ∈ S → q ∣ n → ¬ q ^ 2 ∣ n →
    1 ≤ k → k ≤ 12 → q + 1 = 2 ^ k * z → z % 3 = 2 → Even k → Even (n.factorization z) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  intro h1 h2
  let bound (q : ℕ) : ℕ :=
    if hq : q.Prime ∧ 68378 ≤ q ∧ q ≤ 150000000 then
      max (Classical.choose (h1 q hq.1 hq.2.1 hq.2.2))
        (Classical.choose (h2 q hq.1 hq.2.1 hq.2.2))
    else 0
  refine ⟨(Finset.range 150000001).sup bound, ?_⟩
  intro n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31
    h223 h607 h3967 h48 hthin hge h8191 hn7933 h16381 hn19 h126 h131 hY hc hgap
  obtain ⟨z,hz,q,hqp,hqn,hqs,hl,hu,k,hk,h12,he,hr⟩ :=
    Erdos1052FiniteLeafPair.sharp_leaf_pair h hS hadm1 hadm2 h3 h5 h7 h19 h31 h223
      h607 h3967 h48 hthin hge h8191 h16381 hn19 hgap h126 h131 hc
  have hq : q.Prime ∧ 68378 ≤ q ∧ q ≤ 150000000 := ⟨hqp,hl,hu⟩
  have hb : padicValNat 2 n ≤ bound q := by
    simp only [bound, dif_pos hq]
    rcases hr with ⟨hz1,hodd⟩ | ⟨hz2,heven⟩
    · exact (Classical.choose_spec (h1 q hqp hl hu) n h hsq S hS hadm1 hadm2 h4 h3 h5
        h7 h19 hres h16 h64 h31 h223 h607 h3967 h48 hthin hge h8191 hn7933 h16381 hn19
        h126 h131 hY hc hgap z k hz hqn hqs hk h12 he hz1 hodd).trans (le_max_left _ _)
    · have hprime : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
        fun z hz => ⟨((hS z).mp hz).1, hadm1 z hz⟩
      have hev := (hres S (Finset.Subset.refl S) hprime hadm2).2 z hz hz2
      exact (Classical.choose_spec (h2 q hqp hl hu) n h hsq S hS hadm1 hadm2 h4 h3 h5
        h7 h19 hres h16 h64 h31 h223 h607 h3967 h48 hthin hge h8191 hn7933 h16381 hn19
        h126 h131 hY hc hgap z k hz hqn hqs hk h12 he hz2 heven hev).trans (le_max_right _ _)
  exact hb.trans (Finset.le_sup (f := bound) (Finset.mem_range.mpr (Nat.lt_succ_of_le hu)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R3

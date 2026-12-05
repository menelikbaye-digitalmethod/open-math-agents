import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
Three-way valuation and Wall-set obstruction reduction for 5-exponent 4 on the 3-or-5
divisible branch of padicValNat 2 n congruent to 2 mod 4. Partitions 3 dividing a or 5
dividing a into 10 mod 20 (with 6010 <= a and forced divisors 3, 7, 41, 79, 157, 313),
6 mod 12 not 18 mod 36 (with 3606 <= a and forced divisors 7, 13, 79, 157, 313), and the
Wall residue 18 mod 36 (with 10818 <= a, all ten Wall simple primes forced, and any
additional prime divisor of n bounded below by 262145).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup)

-- Exact 5-divisible branch: padicValNat 2 n is 10 mod 20, at least 6010, with 41 -> 3, 7 forced.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 20 = 10 → 6010 ≤ padicValNat 2 n →
    (∀ p ∈ ({3, 7, 41, 79, 157, 313} : Finset ℕ), p ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n → q = 2 ∨ q = 5 ∨ 601 ≤ q) →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- Exact 3-exact branch: padicValNat 2 n is 6 mod 12 and not 18 mod 36, at least 3606, with 13 -> 7 forced.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 12 = 6 → padicValNat 2 n % 36 ≠ 18 → 3606 ≤ padicValNat 2 n →
    (∀ p ∈ ({7, 13, 79, 157, 313} : Finset ℕ), p ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n → q = 2 ∨ q = 3 ∨ 601 ≤ q) →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- Wall residue branch: padicValNat 2 n is 18 mod 36, at least 10818, forcing all ten Wall simple primes and q >= 262145.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 36 = 18 → 10818 ≤ padicValNat 2 n →
    (∀ p ∈ ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ), p ∣ n) →
    (∀ q ∈ n.primeFactors, q ∉ ({2, 3, 5, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ) →
      262145 ≤ q) →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n → q = 2 ∨ q = 3 ∨ 601 ≤ q) →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- Section 1. Prime-factor lower bound 601 for divisors of padicValNat 2 n outside {2, 3, 5}.

lemma primes_421_600 : ∀ k : Fin 180, (k.val + 421).Prime →
    k.val + 421 ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ) := by
  decide +kernel

lemma prime_dvd_a_dichotomy {a : ℕ}
    (hsv : ∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ a)
    (hns : ∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ a)
    {q : ℕ} (hq : q.Prime) (hqd : q ∣ a) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ 601 ≤ q := by
  by_cases h2 : q = 2
  · exact Or.inl h2
  by_cases h3 : q = 3
  · exact Or.inr (Or.inl h3)
  by_cases h5 : q = 5
  · exact Or.inr (Or.inr (Or.inl h5))
  right; right; right
  have hq7 : 7 ≤ q := by
    have hge2 := hq.two_le
    by_contra hlt
    rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6) with rfl | rfl | rfl | rfl | rfl
    · exact h2 rfl
    · exact h3 rfl
    · norm_num at hq
    · exact h5 rfl
    · norm_num at hq
  by_contra hlt601
  by_cases h420 : q ≤ 420
  · exact hsv q hq hq7 h420 hqd
  · have hmem := primes_421_600 ⟨q - 421, by omega⟩
      (by simpa [show q - 421 + 421 = q from by omega] using hq)
    rw [show q - 421 + 421 = q from by omega] at hmem
    exact hns q hmem hqd

lemma mul_601_le {a d m r : ℕ} (ha_eq : a = d * m) (hm_odd : m % 2 = 1) (hm_gt1 : 1 < m)
    (hqa : ∀ q : ℕ, q.Prime → q ∣ a → q = 2 ∨ q = r ∨ 601 ≤ q)
    (hnor : ¬ r ∣ m) : d * 601 ≤ a := by
  have hmp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hadvd : m.minFac ∣ a := ha_eq ▸ dvd_mul_of_dvd_right hmdvd d
  have hm601 : 601 ≤ m.minFac := by
    rcases hqa m.minFac hmp hadvd with h2 | hr | h601
    · obtain ⟨t, ht⟩ := hmdvd
      rw [h2] at ht
      omega
    · exact absurd (hr ▸ hmdvd) hnor
    · exact h601
  exact ha_eq ▸ Nat.mul_le_mul_left d (hm601.trans (Nat.le_of_dvd (by omega) hmdvd))

lemma two_pow_dvd {a d : ℕ} (ha : a % (2 * d) = d) : 2 ^ d + 1 ∣ 2 ^ a + 1 := by
  have ha_eq : d * (2 * (a / (2 * d)) + 1) = a := by
    calc d * (2 * (a / (2 * d)) + 1)
        = 2 * d * (a / (2 * d)) + d := by ring
      _ = 2 * d * (a / (2 * d)) + a % (2 * d) := by rw [ha]
      _ = a := Nat.div_add_mod a (2 * d)
  rw [← ha_eq, pow_mul]
  simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ d) 1 ⟨a / (2 * d), rfl⟩

-- Section 2. Pure natural-number Wall product obstruction for extra prime factors.

lemma wall_extra_prime_bound {a K' K u v q : ℕ} {P W : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * K * ∏ p ∈ P, p)
    (hKpos : 0 < K) (hu_pos : 0 < u) (huv : 2 * u = v + 2)
    (hWP : W ⊆ P) (hqP : q ∈ P) (hqW : q ∉ W)
    (hident : u * (K' * ∏ w ∈ W, (w + 1)) = v * (K * ∏ w ∈ W, w)) :
    u ≤ q := by
  by_contra hlt
  have h2q : 2 * q ≤ v := by omega
  have hv_ineq : 2 * u * q ≤ v * (q + 1) := by
    calc 2 * u * q = (v + 2) * q := by rw [huv]
      _ = v * q + 2 * q := by ring
      _ ≤ v * q + v := Nat.add_le_add_left h2q _
      _ = v * (q + 1) := by ring
  have hsub : insert q W ⊆ P := Finset.insert_subset hqP hWP
  set R1 := ∏ p ∈ P \ insert q W, (p + 1)
  set R0 := ∏ p ∈ P \ insert q W, p
  set C1 := K' * ∏ w ∈ W, (w + 1)
  set C0 := K * ∏ w ∈ W, w
  have hR0_pos : 0 < R0 :=
    Finset.prod_pos fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos
  have hR_le : R0 ≤ R1 := Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have hC0_pos : 0 < C0 :=
    Nat.mul_pos hKpos (Finset.prod_pos fun w hw => (hP w (hWP hw)).1.pos)
  have hq_pos : 0 < q := (hP q hqP).1.pos
  have hp1 : ∏ p ∈ P, (p + 1) = R1 * ((q + 1) * ∏ w ∈ W, (w + 1)) := by
    rw [← Finset.prod_sdiff hsub, Finset.prod_insert hqW]
  have hp0 : ∏ p ∈ P, p = R0 * (q * ∏ w ∈ W, w) := by
    rw [← Finset.prod_sdiff hsub, Finset.prod_insert hqW]
  have hE1 : (2 ^ a + 1) * R1 * (q + 1) * C1 = 2 ^ a * R0 * (2 * q) * C0 := by
    have hE0 := E
    rw [hp1, hp0, pow_succ'] at hE0
    dsimp [C1, C0]
    linear_combination hE0
  have hE2 : (2 ^ a + 1) * R1 * (v * (q + 1)) * C0 = 2 ^ a * R0 * (2 * u * q) * C0 := by
    calc (2 ^ a + 1) * R1 * (v * (q + 1)) * C0
        = (2 ^ a + 1) * R1 * (q + 1) * (v * C0) := by ring
      _ = (2 ^ a + 1) * R1 * (q + 1) * (u * C1) := by rw [← hident]
      _ = u * ((2 ^ a + 1) * R1 * (q + 1) * C1) := by ring
      _ = u * (2 ^ a * R0 * (2 * q) * C0) := by rw [hE1]
      _ = 2 ^ a * R0 * (2 * u * q) * C0 := by ring
  have hE3 : (2 ^ a + 1) * R1 * (v * (q + 1)) = 2 ^ a * R0 * (2 * u * q) :=
    Nat.eq_of_mul_eq_mul_right hC0_pos hE2
  have hpos_rhs : 0 < R0 * (2 * u * q) :=
    Nat.mul_pos hR0_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hu_pos) hq_pos)
  have hle_prod : R0 * (2 * u * q) ≤ R1 * (v * (q + 1)) :=
    Nat.mul_le_mul hR_le hv_ineq
  have hpos_lhs : 0 < R1 * (v * (q + 1)) := lt_of_lt_of_le hpos_rhs hle_prod
  have hstrict : 2 ^ a * R0 * (2 * u * q) < (2 ^ a + 1) * R1 * (v * (q + 1)) := by
    calc 2 ^ a * R0 * (2 * u * q)
        = 2 ^ a * (R0 * (2 * u * q)) := by ring
      _ ≤ 2 ^ a * (R1 * (v * (q + 1))) := Nat.mul_le_mul_left _ hle_prod
      _ < (2 ^ a + 1) * (R1 * (v * (q + 1))) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos_lhs
      _ = (2 ^ a + 1) * R1 * (v * (q + 1)) := by ring
  exact (ne_of_gt hstrict) hE3

lemma wall_ratio_ident :
    262145 * ((1 + 5 ^ 4) * ∏ w ∈ ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ), (w + 1)) =
      524288 * (5 ^ 4 * ∏ w ∈ ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ), w) := by
  norm_num

-- Section 3. Main reduction theorem.

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n h hS he ha4 hbig hsv h15 h25 h27 hns h35 => ?_⟩
  obtain ⟨hP, _, E⟩ := setup h hS
  rw [he] at E
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) :=
    fun hc hm => hc (Finset.mem_singleton.mp hm)
  obtain ⟨S1, S2, _, _, _, _, S7, _⟩ := facts hP (hK5 4) E
  have g313 : 313 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
    S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g157 : 157 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
    S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
  have g79 : 79 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
    S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
  have hdich : ∀ {q : ℕ}, q.Prime → q ∣ padicValNat 2 n → q = 2 ∨ q = 3 ∨ q = 5 ∨ 601 ≤ q :=
    fun hq hqd => prime_dvd_a_dichotomy hsv hns hq hqd
  rcases h35 with h3a | h5a
  · have hnot5a : ¬ 5 ∣ padicValNat 2 n := by
      intro h5d
      have hcop35 : Nat.Coprime 3 5 := by norm_num
      exact h15 (hcop35.mul_dvd_of_dvd_of_dvd h3a h5d)
    have hqa_no5 : ∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n → q = 2 ∨ q = 3 ∨ 601 ≤ q := by
      intro q hq hqd
      rcases hdich hq hqd with rfl | rfl | rfl | h601
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hqd hnot5a
      · exact Or.inr (Or.inr h601)
    by_cases h9a : 9 ∣ padicValNat 2 n
    · have ha36 : padicValNat 2 n % 36 = 18 := by
        obtain ⟨k9, hk9⟩ := h9a
        omega
      have ha10818 : 10818 ≤ padicValNat 2 n :=
        mul_601_le (d := 18) (m := padicValNat 2 n / 18) (r := 3)
          (by omega) (by omega) (by omega) hqa_no5
          (fun ⟨t, ht⟩ => h27 ⟨2 * t, by omega⟩)
      have hd18 : 2 ^ 18 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_dvd (d := 18) ha36
      have g13 : 13 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
        S2 13 (by norm_num) (by norm_num) (hnz (by norm_num))
          ((by norm_num : 13 ∣ 2 ^ 18 + 1).trans hd18)
      have g37 : 37 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
        S2 37 (by norm_num) (by norm_num) (hnz (by norm_num))
          ((by norm_num : 37 ∣ 2 ^ 18 + 1).trans hd18)
      have g109 : 109 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
        S2 109 (by norm_num) (by norm_num) (hnz (by norm_num))
          ((by norm_num : 109 ∣ 2 ^ 18 + 1).trans hd18)
      have g7 : 7 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
        S1 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 (by norm_num)
      have g19 : 19 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
        S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
      have g11 : 11 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
        S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 109 g109 (by norm_num)
      have g3 : 3 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
        S1 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 (by norm_num)
      have hWP : ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ) ⊆
          (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact g3
        · exact g7
        · exact g11
        · exact g13
        · exact g19
        · exact g37
        · exact g79
        · exact g109
        · exact g157
        · exact g313
      have hWall_dvd : ∀ p ∈ ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ), p ∣ n :=
        fun p hp => Nat.dvd_of_mem_primeFactors
          (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hWP hp)).1)
      have hExtra : ∀ q ∈ n.primeFactors,
          q ∉ ({2, 3, 5, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ) → 262145 ≤ q := by
        intro q hqpf hqnot
        have hq2 : q ≠ 2 := fun heq => hqnot (by simp [heq])
        have hq5 : q ≠ 5 := fun heq => hqnot (by simp [heq])
        have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, hqpf⟩, hnz hq5⟩
        have hqW : q ∉ ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ) := by
          intro hmem
          apply hqnot
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          omega
        exact wall_extra_prime_bound hP E (by norm_num) (by norm_num)
          (by norm_num : 2 * 262145 = 524288 + 2) hWP hqP hqW wall_ratio_ident
      exact (h3 n h hS he ha36 ha10818 hWall_dvd hExtra hqa_no5 hsv h15 h25 h27 hns).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · have ha12 : padicValNat 2 n % 12 = 6 := by
        obtain ⟨k3, hk3⟩ := h3a
        omega
      have ha36_ne : padicValNat 2 n % 36 ≠ 18 :=
        fun ha36 => h9a ⟨4 * (padicValNat 2 n / 36) + 2, by omega⟩
      have ha3606 : 3606 ≤ padicValNat 2 n :=
        mul_601_le (d := 6) (m := padicValNat 2 n / 6) (r := 3)
          (by omega) (by omega) (by omega) hqa_no5
          (fun ⟨t, ht⟩ => h9a ⟨2 * t, by omega⟩)
      have hd6 : 2 ^ 6 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_dvd (d := 6) ha12
      have g13 : 13 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
        S2 13 (by norm_num) (by norm_num) (hnz (by norm_num))
          ((by norm_num : 13 ∣ 2 ^ 6 + 1).trans hd6)
      have g7 : 7 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
        S1 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 (by norm_num)
      have hforced2 : ∀ p ∈ ({7, 13, 79, 157, 313} : Finset ℕ), p ∣ n := by
        intro p hp
        have hpP : p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact g7
          · exact g13
          · exact g79
          · exact g157
          · exact g313
        exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1)
      exact (h2 n h hS he ha12 ha36_ne ha3606 hforced2 hqa_no5 hsv h15 h25 h27 hns).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · have hnot3a : ¬ 3 ∣ padicValNat 2 n := by
      intro h3d
      have hcop35 : Nat.Coprime 3 5 := by norm_num
      exact h15 (hcop35.mul_dvd_of_dvd_of_dvd h3d h5a)
    have hqa_no3 : ∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n → q = 2 ∨ q = 5 ∨ 601 ≤ q := by
      intro q hq hqd
      rcases hdich hq hqd with rfl | rfl | rfl | h601
      · exact Or.inl rfl
      · exact absurd hqd hnot3a
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h601)
    have ha20 : padicValNat 2 n % 20 = 10 := by
      obtain ⟨k5, hk5⟩ := h5a
      omega
    have ha6010 : 6010 ≤ padicValNat 2 n :=
      mul_601_le (d := 10) (m := padicValNat 2 n / 10) (r := 5)
        (by omega) (by omega) (by omega) hqa_no3
        (fun ⟨t, ht⟩ => h25 ⟨2 * t, by omega⟩)
    have hd10 : 2 ^ 10 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_dvd (d := 10) ha20
    have g41 : 41 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
      S2 41 (by norm_num) (by norm_num) (hnz (by norm_num))
        ((by norm_num : 41 ∣ 2 ^ 10 + 1).trans hd10)
    have g3 : 3 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
      S1 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 (by norm_num)
    have g7 : 7 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
      S1 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 (by norm_num)
    have hforced1 : ∀ p ∈ ({3, 7, 41, 79, 157, 313} : Finset ℕ), p ∣ n := by
      intro p hp
      have hpP : p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact g3
        · exact g7
        · exact g41
        · exact g79
        · exact g157
        · exact g313
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1)
    exact (h1 n h hS he ha20 ha6010 hforced1 hqa_no3 hsv h15 h25 h27 hns).trans
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

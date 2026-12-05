import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R3.H1.R1
-- Strengthens and splits H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R3
-- (z = 3 is the only repeated odd prime, e(3) = 5, 2^33 | a, {5, 7, 11, 13, 31, 61} | n,
--  and Fermat-level prime q >= 2^34 + 1 with 3 | q + 1, q | 2^a + 1, q | n).
--
-- Proved unconditionally in main:
-- 1. 19 | n (t = 36/35 weighted parent-tree bound on P \ {5,7,11,13,31,61,q}, bound ~1.9907 < 2).
--    This closes 5 (since 5 | 19 + 1), alongside closed {7, 31, 61, q}.
-- 2. 37 | n or 43 | n:
--    * When 17 | n, remaining 3-valuation budget is 0 (t = 1, bound ~1.9876 < 2).
--    * When not 17 | n, t = 95/94 weighted bound (~1.9999 < 2).
-- 3. 17 | n or 23 | n or 47 | n (t = 95/94 weighted bound ~1.9987 < 2).
-- 4. When not 17 | n and not 23 | n (so 47 | n), sequential t = 95/94 bounds force
--    37 | n (~1.9673 < 2), 43 | n (~1.9831 < 2), and 73 | n (~1.9992 < 2).
-- Splits cleanly into 3 disjoint strengthened cases: (17 | n), (not 17 | n and 23 | n),
-- and (not 17 | n and not 23 | n, with {5, 7, 11, 13, 19, 31, 37, 43, 47, 61, 73} | n).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts B_anti B_nonneg mersenne_bound
  two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3 (master_gen_t strip_subset
  hK_strip3 v3_eq one_le_v3_of_dvd far_step_t prod_le_active close_20)

-- H1: 17 | n (remaining 3-valuation budget = 0), with 19 | n and (37 | n or 43 | n).
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    2 ^ 33 ∣ padicValNat 2 n →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 31, 61} : Finset ℕ), p ∣ n) →
    (37 ∣ n ∨ 43 ∣ n) →
    (∃ q : ℕ, q.Prime ∧ 2 ^ 34 + 1 ≤ q ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n) →
    padicValNat 2 n ≤ A

-- H2: not 17 | n and 23 | n (remaining 3-valuation budget <= 1), with 19 | n and (37 | n or 43 | n).
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    2 ^ 33 ∣ padicValNat 2 n →
    ¬ 17 ∣ n →
    (∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∣ n) →
    (37 ∣ n ∨ 43 ∣ n) →
    (∃ q : ℕ, q.Prime ∧ 2 ^ 34 + 1 ≤ q ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n) →
    padicValNat 2 n ≤ A

-- H3: not 17 | n and not 23 | n, forcing {5, 7, 11, 13, 19, 31, 37, 43, 47, 61, 73} | n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    2 ^ 33 ∣ padicValNat 2 n →
    ¬ 17 ∣ n → ¬ 23 ∣ n →
    (∀ p ∈ ({5, 7, 11, 13, 19, 31, 37, 43, 47, 61, 73} : Finset ℕ), p ∣ n) →
    (∃ q : ℕ, q.Prime ∧ 2 ^ 34 + 1 ≤ q ∧ 3 ∣ q + 1 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n) →
    padicValNat 2 n ≤ A

-- Section 1. General leaf-peeling, pure-3 leaf classification, and budget helpers.

theorem prod_le_of_unique {S : Finset ℕ} {β : ℕ → ℚ} {M : ℚ}
    (h1 : 1 ≤ M) (huniq : ∀ x ∈ S, ∀ y ∈ S, x = y) (hle : ∀ x ∈ S, β x ≤ M) :
    ∏ x ∈ S, β x ≤ M := by
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hS : S = {x} := by
      ext y
      simp only [Finset.mem_singleton]
      exact ⟨fun hy => huniq y hy x hx, fun h => h ▸ hx⟩
    rw [hS, Finset.prod_singleton]
    exact hle x hx
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
    exact h1

private lemma peel_unique {S : Finset ℕ} {β : ℕ → ℚ} {c : ℕ} {M : ℚ}
    (h1 : 1 ≤ M) (hpos : ∀ x ∈ S, 0 ≤ β x)
    (huniq : ∀ x ∈ S, ∀ y ∈ S, c ∣ x + 1 → c ∣ y + 1 → x = y)
    (hle : ∀ x ∈ S, c ∣ x + 1 → β x ≤ M) :
    ∏ x ∈ S, β x ≤ M * ∏ x ∈ S.filter (fun x => ¬ c ∣ x + 1), β x := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => c ∣ x + 1) β]
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · refine prod_le_of_unique h1 ?_ ?_
    · intro x hx y hy
      exact huniq x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    · intro x hx
      exact hle x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  · exact Finset.prod_nonneg fun x hx => hpos x (Finset.mem_filter.mp hx).1

private lemma leaf3_lt_191 {q : ℕ} (hqp : q.Prime) (hq2 : q ≠ 2) (h3 : 3 ∣ q + 1)
    (hv2 : padicValNat 3 (q + 1) ≤ 2)
    (honly : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) (hlt : q < 191) :
    q ∈ ({5, 11, 17, 23, 47, 71} : Finset ℕ) := by
  obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 3) (by omega) honly
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hodd : Odd q := hqp.odd_of_ne_two hq2
    have h3o : Odd (3 ^ j) := Odd.pow (by decide)
    rw [hk0, pow_zero, one_mul] at hkj
    rw [← hkj] at h3o
    rcases hodd with ⟨u, hu⟩; rcases h3o with ⟨v, hv⟩; omega
  have hj1 : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, mul_one] at hkj
    rw [hkj] at h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
      (Nat.prime_three.dvd_of_dvd_pow h3)
    omega
  have hjle : j ≤ 2 := by
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h2n3 : ¬ 3 ∣ 2 ^ k := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow hd)
      omega
    have hv : padicValNat 3 (q + 1) = j := by
      rw [hkj, mul_comm]
      exact v3_eq h2n3 rfl
    omega
  have hk7 : k < 7 := by
    by_contra hge
    have h2 : 128 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 7 ≤ k))
    have h3p : 3 ≤ 3 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj1)
    nlinarith
  have hqeq : q = 2 ^ k * 3 ^ j - 1 := by omega
  rw [hqeq] at hqp hlt ⊢
  interval_cases k <;> interval_cases j <;>
    first | (decide; done) | (norm_num at hqp; done) | omega

private lemma leaf3_tail_le_one_t {q N : ℕ} {t : ℚ} (hN : 2 ≤ N) (hNq : N ≤ q)
    (ht : 1 ≤ t) (h3 : 3 ∣ q + 1) (hBN : (((N : ℚ) + 1) / ((N : ℚ) - 1)) / t ≤ 1) :
    (((q : ℚ) + 1) / ((q : ℚ) - 1)) / t ^ padicValNat 3 (q + 1) ≤ 1 := by
  have htpos : (0 : ℚ) < t := lt_of_lt_of_le (by norm_num) ht
  have hv1 : 1 ≤ padicValNat 3 (q + 1) := one_le_v3_of_dvd (by omega) h3
  have htpow : t ≤ t ^ padicValNat 3 (q + 1) := by
    simpa [pow_one] using pow_le_pow_right₀ ht hv1
  have hB : ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := B_anti hN hNq
  have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := B_nonneg (by omega)
  calc (((q : ℚ) + 1) / ((q : ℚ) - 1)) / t ^ padicValNat 3 (q + 1)
      ≤ (((q : ℚ) + 1) / ((q : ℚ) - 1)) / t := div_le_div_of_nonneg_left hB0 htpos htpow
    _ ≤ (((N : ℚ) + 1) / ((N : ℚ) - 1)) / t := div_le_div_of_nonneg_right hB htpos.le
    _ ≤ 1 := hBN

private lemma budget_sdiff_le {m r s : ℕ} {P F : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p)
    (hFP : F ⊆ P) (h3F : 3 ^ s ∣ ∏ p ∈ F, (p + 1)) (hsr : 5 ≤ s + r) (hs5 : s + r = 5) :
    ∑ p ∈ P \ F, padicValNat 3 (p + 1) ≤ r := by
  by_contra hgt
  have h3PF : 3 ^ (∑ p ∈ P \ F, padicValNat 3 (p + 1)) ∣ ∏ p ∈ P \ F, (p + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_padicValNat_dvd
  have hmul : 3 ^ (s + ∑ p ∈ P \ F, padicValNat 3 (p + 1)) ∣ ∏ p ∈ P, (p + 1) := by
    rw [← Finset.prod_sdiff hFP, pow_add, mul_comm]
    exact mul_dvd_mul h3PF h3F
  have h6 : 3 ^ 6 ∣ (2 ^ m + 1) * ∏ p ∈ P, (p + 1) :=
    ((pow_dvd_pow 3 (by omega : 6 ≤ s + ∑ p ∈ P \ F, padicValNat 3 (p + 1))).trans hmul).mul_left _
  exact budget_kernel3 hP h3P E (Finset.Subset.refl P) h6

private lemma v3_le_of_sum_le {P : Finset ℕ} {r p : ℕ} (hp : p ∈ P)
    (hsum : ∑ x ∈ P, padicValNat 3 (x + 1) ≤ r) : padicValNat 3 (p + 1) ≤ r :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp).trans hsum

private lemma default_le_self {p : ℕ} {t : ℚ} (hp2 : 2 ≤ p) (ht : 0 ≤ t) :
    (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤
      (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg ht _)
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp2
  have h0 : (0 : ℚ) < p := by linarith
  have h1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  rw [one_add_div h0.ne', div_le_div_iff₀ h0 h1]
  nlinarith

private lemma mersenne_std {L : Finset ℕ} {β : ℕ → ℚ} {w127 : ℚ}
    (hP : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hno3 : ∀ x ∈ L, x ≠ 3) (hno7 : ∀ x ∈ L, x ≠ 7) (hno31 : ∀ x ∈ L, x ≠ 31)
    (honly : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → False)
    (hpos : ∀ x ∈ L, 0 < β x)
    (hB : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1))
    (h127 : 127 ∈ L → β 127 ≤ w127)
    (hw : 1 ≤ w127 ∧ w127 ≤ ((127 : ℚ) + 1) / (127 - 1)) :
    ∏ x ∈ L, β x ≤ w127 * (2048 / 2047) := by
  classical
  let β' : ℕ → ℚ := fun x =>
    if x = 3 ∨ x = 7 ∨ x = 31 then 1
    else if x = 127 then w127
    else β x
  have hle : ∏ x ∈ L, β x ≤ ∏ x ∈ L, β' x := by
    refine Finset.prod_le_prod (fun x hx => (hpos x hx).le) fun x hx => ?_
    have hx3 := hno3 x hx
    have hx7 := hno7 x hx
    have hx31 := hno31 x hx
    by_cases hx127 : x = 127
    · subst hx127
      simp only [β', show ¬ (127 = 3 ∨ 127 = 7 ∨ 127 = 31) by decide, ↓reduceIte]
      exact h127 hx
    · simp only [β', if_neg (show ¬ (x = 3 ∨ x = 7 ∨ x = 31) by rintro (rfl | rfl | rfl) <;> contradiction),
        if_neg hx127]
      exact le_refl _
  have hm := mersenne_bound β' L
    (fun x hx => (hP x hx).1)
    (fun x hx => two_pow_of_no_odd_prime (honly x hx))
    (fun x hx => by
      have hx3 := hno3 x hx; have hx7 := hno7 x hx; have hx31 := hno31 x hx
      by_cases hx127 : x = 127
      · subst hx127
        simp only [β', show ¬ (127 = 3 ∨ 127 = 7 ∨ 127 = 31) by decide, ↓reduceIte]
        exact ⟨by linarith [hw.1], hw.2⟩
      · simp only [β', if_neg (show ¬ (x = 3 ∨ x = 7 ∨ x = 31) by rintro (rfl | rfl | rfl) <;> contradiction),
          if_neg hx127]
        exact ⟨hpos x hx, hB x hx⟩)
    (by
      simp only [β', ↓reduceIte, show ¬ (127 = 3 ∨ 127 = 7 ∨ 127 = 31) by decide,
        show (3 = 3 ∨ 3 = 7 ∨ 3 = 31) by decide,
        show (7 = 3 ∨ 7 = 7 ∨ 7 = 31) by decide,
        show (31 = 3 ∨ 31 = 7 ∨ 31 = 31) by decide]
      exact ⟨by norm_num, by norm_num, by norm_num, hw.1⟩)
  have h3 : β' 3 = 1 := by simp [β']
  have h7 : β' 7 = 1 := by simp [β']
  have h31 : β' 31 = 1 := by simp [β']
  have h127' : β' 127 = w127 := by simp [β']
  rw [h3, h7, h31, h127'] at hm
  linarith

-- Section 2. Next-prime classification lemmas.

private lemma nx5_no19 {p : ℕ} (hp : p.Prime) (h19 : p ≠ 19) (hd : 5 ∣ p + 1) :
    p = 29 ∨ p = 59 ∨ 79 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 16 := by omega
  obtain rfl : p = 5 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private lemma nx11_a {p : ℕ} (hp : p.Prime) (hd : 11 ∣ p + 1) :
    p = 43 ∨ 109 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 10 := by omega
  obtain rfl : p = 11 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private lemma nx11_no43_cl57 {p : ℕ} (hp : p.Prime) (h43 : p ≠ 43) (hd : 11 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (h11sq : ¬ 11 * 11 ∣ p + 1) :
    p = 131 ∨ p = 197 ∨ p = 263 ∨ 373 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 34 := by omega
  obtain rfl : p = 11 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp) | (exact h5 (by decide)) | (exact h7 (by decide)) | (exact h11sq (by decide))

private lemma nx13_a {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) :
    p = 103 ∨ 181 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private lemma nx17_a {p : ℕ} (hp : p.Prime) (hd : 17 ∣ p + 1) :
    p = 67 ∨ 101 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 6 := by omega
  obtain rfl : p = 17 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private lemma nx19_no37_cl57 {p : ℕ} (hp : p.Prime) (h37 : p ≠ 37) (hd : 19 ∣ p + 1) :
    p = 113 ∨ 151 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private lemma nx19_a {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) :
    p = 37 ∨ p = 113 ∨ 151 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private lemma nx23_a {p : ℕ} (hp : p.Prime) (hd : 23 ∣ p + 1) :
    p = 137 ∨ 229 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 10 := by omega
  obtain rfl : p = 23 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private lemma nx23_cl5 {p : ℕ} (hp : p.Prime) (hd : 23 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    p = 137 ∨ 367 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 16 := by omega
  obtain rfl : p = 23 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp) | (exact h5 (by decide))

private lemma nx29_a {p : ℕ} (hp : p.Prime) (hd : 29 ∣ p + 1) : 173 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 6 := by omega
  obtain rfl : p = 29 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private lemma nx37_cl57 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) :
    p = 73 ∨ p = 443 ∨ 739 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 20 := by omega
  obtain rfl : p = 37 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp) | (exact h5 (by decide)) | (exact h7 (by decide))

private lemma nx43_a {p : ℕ} (hp : p.Prime) (hd : 43 ∣ p + 1) : 257 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 6 := by omega
  obtain rfl : p = 43 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private lemma nx43_cl57 {p : ℕ} (hp : p.Prime) (hd : 43 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) :
    p = 257 ∨ 601 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 43 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp) | (exact h5 (by decide)) | (exact h7 (by decide))

private lemma nx47_a {p : ℕ} (hp : p.Prime) (hd : 47 ∣ p + 1) : 281 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 6 := by omega
  obtain rfl : p = 47 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private lemma nx47_cl57 {p : ℕ} (hp : p.Prime) (hd : 47 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) :
    p = 281 ∨ p = 563 ∨ 751 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 16 := by omega
  obtain rfl : p = 47 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp) | (exact h5 (by decide)) | (exact h7 (by decide))

private lemma nx67_a {p : ℕ} (hp : p.Prime) (hd : 67 ∣ p + 1) : 401 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 6 := by omega
  obtain rfl : p = 67 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private lemma nx67_cl357 {p : ℕ} (hp : p.Prime) (hd : 67 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : 669 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 10 := by omega
  obtain rfl : p = 67 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp) | (exact h3 (by decide)) | (exact h5 (by decide)) | (exact h7 (by decide))

private lemma nx71_a {p : ℕ} (hp : p.Prime) (hd : 71 ∣ p + 1) : 283 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 4 := by omega
  obtain rfl : p = 71 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private lemma nx73_cl57 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : 1021 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
  obtain rfl : p = 73 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp) | (exact h5 (by decide)) | (exact h7 (by decide))

private lemma nx103_a {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1) : 617 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 6 := by omega
  obtain rfl : p = 103 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private lemma nx103_cl57 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : p = 617 ∨ 823 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 103 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp) | (exact h5 (by decide)) | (exact h7 (by decide))

private lemma nx127_a {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1) : 761 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 6 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private lemma nx127_cl57 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : p = 761 ∨ 1015 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp) | (exact h5 (by decide)) | (exact h7 (by decide))

private lemma nx151_cl357 {p : ℕ} (hp : p.Prime) (hd : 151 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : 1509 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 10 := by omega
  obtain rfl : p = 151 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp) | (exact h3 (by decide)) | (exact h5 (by decide)) | (exact h7 (by decide))

-- Section 3. Unconditional proof that 19 ∈ P (t = 36 / 35, bound ~1.9907 < 2).

private theorem force19 {m q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p)
    (hm20 : 2 ^ 20 ≤ m)
    (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h11P : 11 ∈ P) (h13P : 13 ∈ P)
    (h31P : 31 ∈ P) (h61P : 61 ∈ P)
    (hqp : q.Prime) (hqge : 2 ^ 34 + 1 ≤ q) (hq3 : 3 ∣ q + 1) (hqd : q ∣ 2 ^ m + 1) (hqP : q ∈ P) :
    19 ∈ P := by
  by_contra h19n
  have hK3 : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 5 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨-, -, S2, S4, -, -, -, S8⟩ := facts hP hK3 E
  have hqbig : 2097153 ≤ q := by norm_num at hqge; omega
  have hqne3 : q ≠ 3 := by omega
  set F : Finset ℕ := {5, 7, 11, 13, 31, 61, q}
  have hFP : F ⊆ P := by
    intro x hx; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (hP p (hFP hp)).1
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hK0 : 0 < 3 ^ 5 * ∏ p ∈ F, p :=
    mul_pos (by positivity) (Finset.prod_pos fun p hp => (hFp p hp).pos)
  have hE' := strip_subset hFP E
  -- Closed primes in F: 7 (via 13), 31 (via 61), 61 (via 1+3^5), q (via 2^m+1).
  have hcl7 : ∀ p ∈ P \ F, ¬ 7 ∣ p + 1 := fun p hp hd => by
    have heq := S2 7 (by norm_num) (by norm_num) (by decide) p (Finset.mem_sdiff.mp hp).1 13 h13P hd (by norm_num)
    exact (Finset.mem_sdiff.mp hp).2 (by simp [F, heq])
  have hcl31 : ∀ p ∈ P \ F, ¬ 31 ∣ p + 1 := fun p hp hd => by
    have heq := S2 31 (by norm_num) (by norm_num) (by decide) p (Finset.mem_sdiff.mp hp).1 61 h61P hd (by norm_num)
    exact (Finset.mem_sdiff.mp hp).2 (by simp [F, heq])
  have hcl61 : ∀ p ∈ P \ F, ¬ 61 ∣ p + 1 := fun p hp hd =>
    S8 61 (by norm_num) (by norm_num) (by decide) (by norm_num) p (Finset.mem_sdiff.mp hp).1 hd
  have hclq : ∀ p ∈ P \ F, ¬ q ∣ p + 1 := fun p hp hd =>
    S4 q hqp (by omega) (by simp [hqne3]) hqd p (Finset.mem_sdiff.mp hp).1 hd
  -- Remaining 3-valuation budget <= 2 (5+1=6, 11+1=12, 3 | q+1).
  have hprodF_eq : ∏ p ∈ F, (p + 1) = 6 * 8 * 12 * 14 * 32 * 62 * (q + 1) := by
    have hq5 : (5 : ℕ) ≠ q := by omega
    have hq7 : (7 : ℕ) ≠ q := by omega
    have hq11 : (11 : ℕ) ≠ q := by omega
    have hq13 : (13 : ℕ) ≠ q := by omega
    have hq31 : (31 : ℕ) ≠ q := by omega
    have hq61 : (61 : ℕ) ≠ q := by omega
    simp [F, hq5, hq7, hq11, hq13, hq31, hq61]; ring
  have hprodF_den : ∏ p ∈ F, p = 5 * 7 * 11 * 13 * 31 * 61 * q := by
    have hq5 : (5 : ℕ) ≠ q := by omega
    have hq7 : (7 : ℕ) ≠ q := by omega
    have hq11 : (11 : ℕ) ≠ q := by omega
    have hq13 : (13 : ℕ) ≠ q := by omega
    have hq31 : (31 : ℕ) ≠ q := by omega
    have hq61 : (61 : ℕ) ≠ q := by omega
    simp [F, hq5, hq7, hq11, hq13, hq31, hq61]; ring
  have h3F : 3 ^ 3 ∣ ∏ p ∈ F, (p + 1) := by
    rw [hprodF_eq]
    obtain ⟨u, hu⟩ := hq3
    rw [hu]
    exact ⟨2 * 8 * 4 * 14 * 32 * 62 * u, by ring⟩
  have hrem : ∑ p ∈ P \ F, padicValNat 3 (p + 1) ≤ 2 :=
    budget_sdiff_le hP h3P E hFP h3F (by norm_num) rfl
  -- Exact rational bound on K' / K.
  have hKK : ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ)) ≤
      (32768 : ℚ) / 19305 * (2097154 / 2097153) := by
    rw [hprodF_eq, hprodF_den]
    have hq_rat : ((q : ℚ) + 1) / (q : ℚ) ≤ 2097154 / 2097153 := by
      have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
      have hqle : (2097153 : ℚ) ≤ q := by exact_mod_cast hqbig
      rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith
    have hsplit : (((1 + 3 ^ 5) * (6 * 8 * 12 * 14 * 32 * 62 * (q + 1)) : ℕ) : ℚ) /
        ((3 ^ 5 * (5 * 7 * 11 * 13 * 31 * 61 * q) : ℕ) : ℚ) =
        (32768 : ℚ) / 19305 * (((q : ℚ) + 1) / (q : ℚ)) := by
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      push_cast; field_simp; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hq_rat (by norm_num)
  -- Weights at t = 36 / 35.
  let t : ℚ := 36 / 35
  have hv17 : padicValNat 3 18 = 2 := v3_eq (r := 2) (by decide) (by norm_num)
  have hv23 : padicValNat 3 24 = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv29 : padicValNat 3 30 = 1 := v3_eq (r := 10) (by decide) (by norm_num)
  have hv43 : padicValNat 3 44 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv47 : padicValNat 3 48 = 1 := v3_eq (r := 16) (by decide) (by norm_num)
  have hv67 : padicValNat 3 68 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv103 : padicValNat 3 104 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv127 : padicValNat 3 128 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  let β : ℕ → ℚ := fun x =>
    if x = 29 then 175 / 172
    else if x = 43 then 33 / 32
    else if x = 103 then 78 / 77
    else if x = 127 then 96 / 95
    else if x = 67 then 51 / 50
    else if x = 17 then 49 / 48
    else if x = 23 then 175 / 171
    else if x = 47 then 1
    else (((x : ℚ) + 1) / ((x : ℚ) - 1)) / t ^ padicValNat 3 (x + 1)
  have hBd : ∀ p ∈ P \ F, (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases e29 : p = 29; · subst e29; simp only [β, if_pos rfl, show 29 + 1 = 30 by norm_num, hv29]; norm_num [t]
    by_cases e43 : p = 43; · subst e43; simp only [β, if_neg e29, if_pos rfl, show 43 + 1 = 44 by norm_num, hv43]; norm_num [t]
    by_cases e103 : p = 103; · subst e103; simp only [β, if_neg e29, if_neg e43, if_pos rfl, show 103 + 1 = 104 by norm_num, hv103]; norm_num [t]
    by_cases e127 : p = 127; · subst e127; simp only [β, if_neg e29, if_neg e43, if_neg e103, if_pos rfl, show 127 + 1 = 128 by norm_num, hv127]; norm_num [t]
    by_cases e67 : p = 67; · subst e67; simp only [β, if_neg e29, if_neg e43, if_neg e103, if_neg e127, if_pos rfl, show 67 + 1 = 68 by norm_num, hv67]; norm_num [t]
    by_cases e17 : p = 17; · subst e17; simp only [β, if_neg e29, if_neg e43, if_neg e103, if_neg e127, if_neg e67, if_pos rfl, show 17 + 1 = 18 by norm_num, hv17]; norm_num [t]
    by_cases e23 : p = 23; · subst e23; simp only [β, if_neg e29, if_neg e43, if_neg e103, if_neg e127, if_neg e67, if_neg e17, if_pos rfl, show 23 + 1 = 24 by norm_num, hv23]; norm_num [t]
    by_cases e47 : p = 47; · subst e47; simp only [β, if_neg e29, if_neg e43, if_neg e103, if_neg e127, if_neg e67, if_neg e17, if_neg e23, if_pos rfl, show 47 + 1 = 48 by norm_num, hv47]; norm_num [t]
    simp only [β, if_neg e29, if_neg e43, if_neg e103, if_neg e127, if_neg e67, if_neg e17, if_neg e23, if_neg e47]
    exact ⟨default_le_self (hP' p hp).1.two_le (by norm_num [t]), le_refl _⟩
  have h4β : ∀ p ∈ P \ F, ∀ c ∈ P \ F, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert 3 F → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c hc hd _ hne
    have hpp := (hP' p hp).1
    have hwp := (hBd p hp).2
    have hcases : c = 29 ∨ c = 43 ∨ c = 103 ∨ c = 127 ∨ c = 67 ∨ c = 17 ∨ c = 23 ∨ c = 47 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8])
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show 29 + 1 = 30 by norm_num, hv29, show β 29 = 175 / 172 by simp [β]]
      exact far_step_t (c := 29) (N := 173) (vc := 1) (vp := 0) (by norm_num) (nx29_a hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [t])
    · rw [show 43 + 1 = 44 by norm_num, hv43, show β 43 = 33 / 32 by simp [β]]
      exact far_step_t (c := 43) (N := 257) (vc := 0) (vp := 0) (by norm_num) (nx43_a hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [t])
    · rw [show 103 + 1 = 104 by norm_num, hv103, show β 103 = 78 / 77 by simp [β]]
      exact far_step_t (c := 103) (N := 617) (vc := 0) (vp := 0) (by norm_num) (nx103_a hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [t])
    · rw [show 127 + 1 = 128 by norm_num, hv127, show β 127 = 96 / 95 by simp [β]]
      exact far_step_t (c := 127) (N := 761) (vc := 0) (vp := 0) (by norm_num) (nx127_a hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [t])
    · rw [show 67 + 1 = 68 by norm_num, hv67, show β 67 = 51 / 50 by simp [β]]
      exact far_step_t (c := 67) (N := 401) (vc := 0) (vp := 0) (by norm_num) (nx67_a hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [t])
    · rw [show 17 + 1 = 18 by norm_num, hv17, show β 17 = 49 / 48 by simp [β]]
      rcases nx17_a hpp hd with rfl | hfar
      · rw [show β 67 = 51 / 50 by simp [β]]; norm_num [t]
      · exact far_step_t (c := 17) (N := 101) (vc := 2) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [t])
    · rw [show 23 + 1 = 24 by norm_num, hv23, show β 23 = 175 / 171 by simp [β]]
      rcases nx23_a hpp hd with rfl | hfar
      · exact far_step_t (c := 23) (N := 137) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [t])
      · exact far_step_t (c := 23) (N := 229) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [t])
    · rw [show 47 + 1 = 48 by norm_num, hv47, show β 47 = 1 by simp [β]]
      exact far_step_t (c := 47) (N := 281) (vc := 1) (vp := 0) (by norm_num) (nx47_a hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [t])
  obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen_t hP' (hK_strip3 hFp) hK0 hE'
    (t := t) (by norm_num [t]) hrem β hBd h4β
  have hposL : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (div_pos (by positivity) (pow_pos (by norm_num [t]) _)) (hBd x (hLP' hx)).1
  have hposL0 : ∀ x ∈ L, 0 ≤ β x := fun x hx => (hposL x hx).le
  -- Peel leaves using 5, then 11, then 13.
  have hpeel5 : ∏ x ∈ L, β x ≤ (40 / 39) * ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x := by
    refine peel_unique (by norm_num) hposL0 ?_ ?_
    · intro x hx y hy hdx hdy
      exact S2 5 (by norm_num) (by norm_num) (by decide) x (Finset.mem_sdiff.mp (hLP' hx)).1
        y (Finset.mem_sdiff.mp (hLP' hy)).1 hdx hdy
    · intro x hx hd
      have hxp := (hP' x (hLP' hx)).1
      have hx19 : x ≠ 19 := fun h => h19n (h ▸ (Finset.mem_sdiff.mp (hLP' hx)).1)
      rcases nx5_no19 hxp hx19 hd with rfl | rfl | hfar
      · rw [show β 29 = 175 / 172 by simp [β]]; norm_num
      · have hv59 : 1 ≤ padicValNat 3 (59 + 1) := one_le_v3_of_dvd (by norm_num) (by decide)
        have h1 : (((59 : ℚ) + 1) / ((59 : ℚ) - 1)) / t ^ padicValNat 3 (59 + 1) ≤
            (((59 : ℚ) + 1) / ((59 : ℚ) - 1)) / t :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num [t])
            (by simpa [pow_one] using pow_le_pow_right₀ (by norm_num [t] : (1 : ℚ) ≤ t) hv59)
        exact ((hBd 59 (hLP' hx)).2.trans h1).trans (by norm_num [t])
      · have h1 : (((x : ℚ) + 1) / ((x : ℚ) - 1)) / t ^ padicValNat 3 (x + 1) ≤
            ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
          div_le_self (B_nonneg (by omega)) (one_le_pow₀ (by norm_num [t]))
        exact ((hBd x (hLP' hx)).2.trans h1).trans ((B_anti (by norm_num) hfar).trans (by norm_num))
  set L1 := L.filter (fun x => ¬ 5 ∣ x + 1)
  have hL1L : L1 ⊆ L := Finset.filter_subset _ _
  have hpeel11 : ∏ x ∈ L1, β x ≤ (33 / 32) * ∏ x ∈ L1.filter (fun x => ¬ 11 ∣ x + 1), β x := by
    refine peel_unique (by norm_num) (fun x hx => hposL0 x (hL1L hx)) ?_ ?_
    · intro x hx y hy hdx hdy
      exact S2 11 (by norm_num) (by norm_num) (by decide) x (Finset.mem_sdiff.mp (hLP' (hL1L hx))).1
        y (Finset.mem_sdiff.mp (hLP' (hL1L hy))).1 hdx hdy
    · intro x hx hd
      rcases nx11_a (hP' x (hLP' (hL1L hx))).1 hd with rfl | hfar
      · rw [show β 43 = 33 / 32 by simp [β]]
      · have h1 : (((x : ℚ) + 1) / ((x : ℚ) - 1)) / t ^ padicValNat 3 (x + 1) ≤
            ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
          div_le_self (B_nonneg (by omega)) (one_le_pow₀ (by norm_num [t]))
        exact ((hBd x (hLP' (hL1L hx))).2.trans h1).trans ((B_anti (by norm_num) hfar).trans (by norm_num))
  set L2 := L1.filter (fun x => ¬ 11 ∣ x + 1)
  have hL2L1 : L2 ⊆ L1 := Finset.filter_subset _ _
  have hL2L : L2 ⊆ L := hL2L1.trans hL1L
  have hpeel13 : ∏ x ∈ L2, β x ≤ (78 / 77) * ∏ x ∈ L2.filter (fun x => ¬ 13 ∣ x + 1), β x := by
    refine peel_unique (by norm_num) (fun x hx => hposL0 x (hL2L hx)) ?_ ?_
    · intro x hx y hy hdx hdy
      exact S2 13 (by norm_num) (by norm_num) (by decide) x (Finset.mem_sdiff.mp (hLP' (hL2L hx))).1
        y (Finset.mem_sdiff.mp (hLP' (hL2L hy))).1 hdx hdy
    · intro x hx hd
      rcases nx13_a (hP' x (hLP' (hL2L hx))).1 hd with rfl | hfar
      · rw [show β 103 = 78 / 77 by simp [β]]
      · have h1 : (((x : ℚ) + 1) / ((x : ℚ) - 1)) / t ^ padicValNat 3 (x + 1) ≤
            ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
          div_le_self (B_nonneg (by omega)) (one_le_pow₀ (by norm_num [t]))
        exact ((hBd x (hLP' (hL2L hx))).2.trans h1).trans ((B_anti (by norm_num) hfar).trans (by norm_num))
  set L3 := L2.filter (fun x => ¬ 13 ∣ x + 1)
  have hL3L : L3 ⊆ L := (Finset.filter_subset _ _).trans hL2L
  have hL3only : ∀ x ∈ L3, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 3 := by
    intro x hx c hc hc2 hd
    have hx2 := Finset.mem_filter.mp hx
    have hx1 := Finset.mem_filter.mp hx2.1
    have hx0 := Finset.mem_filter.mp hx1.1
    have hmem := hLleaf x hx0.1 c hc hc2 hd
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hd hx0.2
    · exact absurd hd (hcl7 x (hLP' hx0.1))
    · exact absurd hd hx1.2
    · exact absurd hd hx2.2
    · exact absurd hd (hcl31 x (hLP' hx0.1))
    · exact absurd hd (hcl61 x (hLP' hx0.1))
    · exact absurd hd (hclq x (hLP' hx0.1))
  -- Mersenne part of L3.
  have hM : ∏ x ∈ L3.filter (fun x => ¬ 3 ∣ x + 1), β x ≤ (96 / 95) * (2048 / 2047) := by
    refine mersenne_std (fun x hx => hP' x (hLP' (hL3L (Finset.mem_filter.mp hx).1)))
      (fun x hx h => h3P (h ▸ (Finset.mem_sdiff.mp (hLP' (hL3L (Finset.mem_filter.mp hx).1))).1))
      (fun x hx h => (Finset.mem_sdiff.mp (hLP' (hL3L (Finset.mem_filter.mp hx).1))).2 (by simp [F, h]))
      (fun x hx h => (Finset.mem_sdiff.mp (hLP' (hL3L (Finset.mem_filter.mp hx).1))).2 (by simp [F, h]))
      (fun x hx c hc hc2 hd => (Finset.mem_filter.mp hx).2 (hL3only x (Finset.mem_filter.mp hx).1 c hc hc2 hd ▸ hd))
      (fun x hx => hposL x (hL3L (Finset.mem_filter.mp hx).1))
      (fun x hx => by
        have hxL := hL3L (Finset.mem_filter.mp hx).1
        have hv0 : padicValNat 3 (x + 1) = 0 := padicValNat.eq_zero_of_not_dvd (Finset.mem_filter.mp hx).2
        simpa [hv0] using (hBd x (hLP' hxL)).2)
      (fun _ => by rw [show β 127 = 96 / 95 by simp [β]])
      (by norm_num)
  -- Pure-3 part of L3: at most one of {17, 23} can be in L3 (since v3(18)+v3(24) = 3 > 2),
  -- and every other pure-3 leaf has β <= 1.
  set LZ := L3.filter (fun x => 3 ∣ x + 1)
  have hLZle1 : ∀ x ∈ LZ, x ≠ 17 → x ≠ 23 → β x ≤ 1 := by
    intro x hx hx17 hx23
    have hx3 := Finset.mem_filter.mp hx
    have hxL := hL3L hx3.1
    have hxPF := hLP' hxL
    by_cases hlt : x < 191
    · have hmem := leaf3_lt_191 (hP' x hxPF).1 (hP' x hxPF).2 hx3.2
        (v3_le_of_sum_le hxPF hrem) (hL3only x hx3.1) hlt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by simp [F]) (Finset.mem_sdiff.mp hxPF).2
      · exact absurd (by simp [F]) (Finset.mem_sdiff.mp hxPF).2
      · exact absurd rfl hx17
      · exact absurd rfl hx23
      · rw [show β 47 = 1 by simp [β]]
      · exact (hBd 71 hxPF).2.trans (leaf3_tail_le_one_t (N := 71) (by norm_num) (le_refl _)
          (by norm_num [t]) hx3.2 (by norm_num [t]))
    · exact (hBd x hxPF).2.trans (leaf3_tail_le_one_t (N := 71) (by norm_num) (by omega)
        (by norm_num [t]) hx3.2 (by norm_num [t]))
  have hnot1723 : ¬ (17 ∈ LZ ∧ 23 ∈ LZ) := by
    rintro ⟨h17, h23⟩
    have h17PF := hLP' (hL3L (Finset.mem_filter.mp h17).1)
    have h23PF := hLP' (hL3L (Finset.mem_filter.mp h23).1)
    have hsub : ({17, 23} : Finset ℕ) ⊆ P \ F := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => padicValNat 3 (p + 1))
      hsub (fun _ _ _ => Nat.zero_le _)
    have hval : ∑ p ∈ ({17, 23} : Finset ℕ), padicValNat 3 (p + 1) = 3 := by
      simp [show 17 + 1 = 18 by norm_num, show 23 + 1 = 24 by norm_num, hv17, hv23]
    omega
  have hZ : ∏ x ∈ LZ, β x ≤ 175 / 171 := by
    by_cases h17 : 17 ∈ LZ
    · have h23 : 23 ∉ LZ := fun h => hnot1723 ⟨h17, h⟩
      rw [← Finset.mul_prod_erase LZ β h17]
      have hrest : ∏ x ∈ LZ.erase 17, β x ≤ 1 :=
        Finset.prod_le_one (fun x hx => hposL0 x (hL3L (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1))
          (fun x hx => hLZle1 x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) (fun h => h23 (h ▸ Finset.mem_of_mem_erase hx)))
      rw [show β 17 = 49 / 48 by simp [β]]
      have h0 : 0 ≤ ∏ x ∈ LZ.erase 17, β x :=
        Finset.prod_nonneg fun x hx => hposL0 x (hL3L (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1)
      nlinarith
    · by_cases h23 : 23 ∈ LZ
      · rw [← Finset.mul_prod_erase LZ β h23]
        have hrest : ∏ x ∈ LZ.erase 23, β x ≤ 1 :=
          Finset.prod_le_one (fun x hx => hposL0 x (hL3L (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1))
            (fun x hx => hLZle1 x (Finset.mem_of_mem_erase hx) (fun h => h17 (h ▸ Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx))
        rw [show β 23 = 175 / 171 by simp [β]]
        have h0 : 0 ≤ ∏ x ∈ LZ.erase 23, β x :=
          Finset.prod_nonneg fun x hx => hposL0 x (hL3L (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1)
        nlinarith
      · have hrest : ∏ x ∈ LZ, β x ≤ 1 :=
          Finset.prod_le_one (fun x hx => hposL0 x (hL3L (Finset.mem_filter.mp hx).1))
            (fun x hx => hLZle1 x hx (fun h => h17 (h ▸ hx)) (fun h => h23 (h ▸ hx)))
        linarith
  have hL3 : ∏ x ∈ L3, β x ≤ ((96 / 95) * (2048 / 2047)) * (175 / 171) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L3 (fun x => 3 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun x hx => hposL0 x (hL3L (Finset.mem_filter.mp hx).1)) (by norm_num)
  have hL_all : ∏ x ∈ L, β x ≤ (40 / 39) * ((33 / 32) * ((78 / 77) * (((96 / 95) * (2048 / 2047)) * (175 / 171)))) := by
    calc ∏ x ∈ L, β x
        ≤ (40 / 39) * ∏ x ∈ L1, β x := hpeel5
      _ ≤ (40 / 39) * ((33 / 32) * ∏ x ∈ L2, β x) := mul_le_mul_of_nonneg_left hpeel11 (by norm_num)
      _ ≤ (40 / 39) * ((33 / 32) * ((78 / 77) * ∏ x ∈ L3, β x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpeel13 (by norm_num)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL3 (by norm_num)) (by norm_num)) (by norm_num)
  have hprod0 : 0 ≤ t ^ 2 * ∏ x ∈ L, β x :=
    mul_nonneg (by norm_num [t]) (Finset.prod_nonneg hposL0)
  have hmain1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) *
      ((32768 : ℚ) / 19305 * (2097154 / 2097153) * t ^ 2) *
      ((40 / 39) * ((33 / 32) * ((78 / 77) * (((96 / 95) * (2048 / 2047)) * (175 / 171))))) := by
    have hmul1 := mul_le_mul_of_nonneg_left hKK (by positivity : (0 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ m)
    have hstep1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((32768 : ℚ) / 19305 * (2097154 / 2097153)) * t ^ 2 * ∏ x ∈ L, β x := by
      calc (2 : ℚ)
          ≤ (1 + 1 / (2 : ℚ) ^ m) * ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
              ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ)) * t ^ 2 * ∏ x ∈ L, β x := hmain
        _ = ((1 + 1 / (2 : ℚ) ^ m) * ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
              ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ))) * (t ^ 2 * ∏ x ∈ L, β x) := by ring
        _ ≤ ((1 + 1 / (2 : ℚ) ^ m) * ((32768 : ℚ) / 19305 * (2097154 / 2097153))) * (t ^ 2 * ∏ x ∈ L, β x) :=
              mul_le_mul_of_nonneg_right hmul1 hprod0
        _ = _ := by ring
    exact (hstep1.trans (mul_le_mul_of_nonneg_left hL_all (by norm_num [t]; positivity))).trans (le_of_eq (by ring))
  exact close_20 hm20 hmain1 (by norm_num [t]) (by norm_num) (by norm_num [t])

-- Section 4. When 17 ∈ P and 19 ∈ P, remaining 3-valuation budget is 0, forcing 37 ∈ P or 43 ∈ P.

private theorem force37_43_of_17 {m q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p)
    (hm20 : 2 ^ 20 ≤ m)
    (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h11P : 11 ∈ P) (h13P : 13 ∈ P)
    (h17P : 17 ∈ P) (h19P : 19 ∈ P) (h31P : 31 ∈ P) (h61P : 61 ∈ P)
    (hqp : q.Prime) (hqge : 2 ^ 34 + 1 ≤ q) (hq3 : 3 ∣ q + 1) (hqd : q ∣ 2 ^ m + 1) (hqP : q ∈ P) :
    37 ∈ P ∨ 43 ∈ P := by
  by_contra hcon; push Not at hcon; obtain ⟨h37n, h43n⟩ := hcon
  have hK3 : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 5 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨-, -, S2, S4, -, S6, -, S8⟩ := facts hP hK3 E
  have hqbig : 2097153 ≤ q := by norm_num at hqge; omega
  have hqne3 : q ≠ 3 := by omega
  set F : Finset ℕ := {5, 7, 11, 13, 17, 19, 31, 61, q}
  have hFP : F ⊆ P := by
    intro x hx; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (hP p (hFP hp)).1
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hK0 : 0 < 3 ^ 5 * ∏ p ∈ F, p :=
    mul_pos (by positivity) (Finset.prod_pos fun p hp => (hFp p hp).pos)
  have hE' := strip_subset hFP E
  -- Closed primes: 5 (via 19), 7 (via 13), 31 (via 61), 61 (via 1+3^5), q (via 2^m+1).
  have hcl5 : ∀ p ∈ P \ F, ¬ 5 ∣ p + 1 := fun p hp hd => by
    have heq := S2 5 (by norm_num) (by norm_num) (by decide) p (Finset.mem_sdiff.mp hp).1 19 h19P hd (by norm_num)
    exact (Finset.mem_sdiff.mp hp).2 (by simp [F, heq])
  have hcl7 : ∀ p ∈ P \ F, ¬ 7 ∣ p + 1 := fun p hp hd => by
    have heq := S2 7 (by norm_num) (by norm_num) (by decide) p (Finset.mem_sdiff.mp hp).1 13 h13P hd (by norm_num)
    exact (Finset.mem_sdiff.mp hp).2 (by simp [F, heq])
  have hcl31 : ∀ p ∈ P \ F, ¬ 31 ∣ p + 1 := fun p hp hd => by
    have heq := S2 31 (by norm_num) (by norm_num) (by decide) p (Finset.mem_sdiff.mp hp).1 61 h61P hd (by norm_num)
    exact (Finset.mem_sdiff.mp hp).2 (by simp [F, heq])
  have hcl61 : ∀ p ∈ P \ F, ¬ 61 ∣ p + 1 := fun p hp hd =>
    S8 61 (by norm_num) (by norm_num) (by decide) (by norm_num) p (Finset.mem_sdiff.mp hp).1 hd
  have hclq : ∀ p ∈ P \ F, ¬ q ∣ p + 1 := fun p hp hd =>
    S4 q hqp (by omega) (by simp [hqne3]) hqd p (Finset.mem_sdiff.mp hp).1 hd
  have hprodF_eq : ∏ p ∈ F, (p + 1) = 6 * 8 * 12 * 14 * 18 * 20 * 32 * 62 * (q + 1) := by
    have hq5 : (5 : ℕ) ≠ q := by omega
    have hq7 : (7 : ℕ) ≠ q := by omega
    have hq11 : (11 : ℕ) ≠ q := by omega
    have hq13 : (13 : ℕ) ≠ q := by omega
    have hq17 : (17 : ℕ) ≠ q := by omega
    have hq19 : (19 : ℕ) ≠ q := by omega
    have hq31 : (31 : ℕ) ≠ q := by omega
    have hq61 : (61 : ℕ) ≠ q := by omega
    simp [F, hq5, hq7, hq11, hq13, hq17, hq19, hq31, hq61]; ring
  have hprodF_den : ∏ p ∈ F, p = 5 * 7 * 11 * 13 * 17 * 19 * 31 * 61 * q := by
    have hq5 : (5 : ℕ) ≠ q := by omega
    have hq7 : (7 : ℕ) ≠ q := by omega
    have hq11 : (11 : ℕ) ≠ q := by omega
    have hq13 : (13 : ℕ) ≠ q := by omega
    have hq17 : (17 : ℕ) ≠ q := by omega
    have hq19 : (19 : ℕ) ≠ q := by omega
    have hq31 : (31 : ℕ) ≠ q := by omega
    have hq61 : (61 : ℕ) ≠ q := by omega
    simp [F, hq5, hq7, hq11, hq13, hq17, hq19, hq31, hq61]; ring
  have h3F : 3 ^ 5 ∣ ∏ p ∈ F, (p + 1) := by
    rw [hprodF_eq]
    obtain ⟨u, hu⟩ := hq3
    rw [hu]
    exact ⟨2 * 8 * 4 * 14 * 2 * 20 * 32 * 62 * u, by ring⟩
  have hrem : ∑ p ∈ P \ F, padicValNat 3 (p + 1) ≤ 0 :=
    budget_sdiff_le hP h3P E hFP h3F (by norm_num) rfl
  -- Hence NO p ∈ P \ F has 3 ∣ p + 1!
  have hcl3 : ∀ p ∈ P \ F, ¬ 3 ∣ p + 1 := fun p hp hd => by
    have hv1 := one_le_v3_of_dvd (by omega) hd
    have hv0 := v3_le_of_sum_le hp hrem
    omega
  have hKK : ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ)) ≤
      (32768 * 18 * 20 : ℚ) / (19305 * 17 * 19) * (2097154 / 2097153) := by
    rw [hprodF_eq, hprodF_den]
    have hq_rat : ((q : ℚ) + 1) / (q : ℚ) ≤ 2097154 / 2097153 := by
      have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
      have hqle : (2097153 : ℚ) ≤ q := by exact_mod_cast hqbig
      rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith
    have hsplit : (((1 + 3 ^ 5) * (6 * 8 * 12 * 14 * 18 * 20 * 32 * 62 * (q + 1)) : ℕ) : ℚ) /
        ((3 ^ 5 * (5 * 7 * 11 * 13 * 17 * 19 * 31 * 61 * q) : ℕ) : ℚ) =
        (32768 * 18 * 20 : ℚ) / (19305 * 17 * 19) * (((q : ℚ) + 1) / (q : ℚ)) := by
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      push_cast; field_simp; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hq_rat (by norm_num)
  -- Weights at t = 1 (4 exceptional primes: 67, 103, 127, 151).
  let β : ℕ → ℚ := fun x =>
    if x = 67 then (68 / 67) * (670 / 668)
    else if x = 103 then (104 / 103) * (824 / 822)
    else if x = 127 then (128 / 127) * (1016 / 1014)
    else if x = 151 then (152 / 151) * (1510 / 1508)
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P \ F, (1 + 1 / (p : ℚ)) / (1 : ℚ) ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / (1 : ℚ) ^ padicValNat 3 (p + 1) := by
    intro p hp
    simp only [one_pow, div_one]
    by_cases e67 : p = 67; · subst e67; simp only [β, if_pos rfl]; norm_num
    by_cases e103 : p = 103; · subst e103; simp only [β, if_neg e67, if_pos rfl]; norm_num
    by_cases e127 : p = 127; · subst e127; simp only [β, if_neg e67, if_neg e103, if_pos rfl]; norm_num
    by_cases e151 : p = 151; · subst e151; simp only [β, if_neg e67, if_neg e103, if_neg e127, if_pos rfl]; norm_num
    simp only [β, if_neg e67, if_neg e103, if_neg e127, if_neg e151]
    have h := default_le_self (t := 1) (hP' p hp).1.two_le (by norm_num)
    simp only [one_pow, div_one] at h
    exact ⟨h, le_refl _⟩
  have h4β : ∀ p ∈ P \ F, ∀ c ∈ P \ F, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert 3 F → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / (1 : ℚ) ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / (1 : ℚ) ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c hc hd _ hne
    simp only [one_pow, div_one] at hne ⊢
    have hpp := (hP' p hp).1
    have hwp : β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / (1 : ℚ) ^ padicValNat 3 (p + 1) := (hBd p hp).2
    have hcases : c = 67 ∨ c = 103 ∨ c = 127 ∨ c = 151 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4])
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [show β 67 = (68 / 67) * (670 / 668) by simp [β]]
      have hge := nx67_cl357 hpp hd (hcl3 p hp) (hcl5 p hp) (hcl7 p hp)
      simpa using far_step_t (c := 67) (N := 669) (vc := 0) (vp := 0) (t := 1) (by norm_num) hge
        (le_refl _) (Nat.zero_le _) hwp (by norm_num)
    · rw [show β 103 = (104 / 103) * (824 / 822) by simp [β]]
      rcases nx103_cl57 hpp hd (hcl5 p hp) (hcl7 p hp) with rfl | hge
      · exact absurd (by decide : 3 ∣ 617 + 1) (hcl3 617 hp)
      · simpa using far_step_t (c := 103) (N := 823) (vc := 0) (vp := 0) (t := 1) (by norm_num) hge
          (le_refl _) (Nat.zero_le _) hwp (by norm_num)
    · rw [show β 127 = (128 / 127) * (1016 / 1014) by simp [β]]
      rcases nx127_cl57 hpp hd (hcl5 p hp) (hcl7 p hp) with rfl | hge
      · exact absurd (by decide : 3 ∣ 761 + 1) (hcl3 761 hp)
      · simpa using far_step_t (c := 127) (N := 1015) (vc := 0) (vp := 0) (t := 1) (by norm_num) hge
          (le_refl _) (Nat.zero_le _) hwp (by norm_num)
    · rw [show β 151 = (152 / 151) * (1510 / 1508) by simp [β]]
      have hge := nx151_cl357 hpp hd (hcl3 p hp) (hcl5 p hp) (hcl7 p hp)
      simpa using far_step_t (c := 151) (N := 1509) (vc := 0) (vp := 0) (t := 1) (by norm_num) hge
        (le_refl _) (Nat.zero_le _) hwp (by norm_num)
  obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen_t hP' (hK_strip3 hFp) hK0 hE'
    (t := 1) (le_refl _) hrem β hBd h4β
  have hposL : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by simp only [one_pow, div_one]; positivity) (hBd x (hLP' hx)).1
  have hposL0 : ∀ x ∈ L, 0 ≤ β x := fun x hx => (hposL x hx).le
  -- Peel leaves using 11, 13, 17, 19.
  have hpeel11 : ∏ x ∈ L, β x ≤ (374 / 372) * ∏ x ∈ L.filter (fun x => ¬ 11 ∣ x + 1), β x := by
    refine peel_unique (by norm_num) hposL0 ?_ ?_
    · intro x hx y hy hdx hdy
      exact S2 11 (by norm_num) (by norm_num) (by decide) x (Finset.mem_sdiff.mp (hLP' hx)).1
        y (Finset.mem_sdiff.mp (hLP' hy)).1 hdx hdy
    · intro x hx hd
      have hxPF := hLP' hx
      have hx43 : x ≠ 43 := fun h => h43n (h ▸ (Finset.mem_sdiff.mp hxPF).1)
      have h11sq : ¬ 11 * 11 ∣ x + 1 :=
        S6 11 (by norm_num) (by norm_num) (by decide) x (Finset.mem_sdiff.mp hxPF).1
      rcases nx11_no43_cl57 (hP' x hxPF).1 hx43 hd (hcl5 x hxPF) (hcl7 x hxPF) h11sq with rfl | rfl | rfl | hge
      · exact absurd (by decide : 3 ∣ 131 + 1) (hcl3 131 hxPF)
      · exact absurd (by decide : 3 ∣ 197 + 1) (hcl3 197 hxPF)
      · exact absurd (by decide : 3 ∣ 263 + 1) (hcl3 263 hxPF)
      · have hbx : β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by simpa using (hBd x hxPF).2
        exact hbx.trans ((B_anti (by norm_num) hge).trans (by norm_num))
  set L1 := L.filter (fun x => ¬ 11 ∣ x + 1)
  have hL1L : L1 ⊆ L := Finset.filter_subset _ _
  have hpeel13 : ∏ x ∈ L1, β x ≤ ((104 / 103) * (824 / 822)) * ∏ x ∈ L1.filter (fun x => ¬ 13 ∣ x + 1), β x := by
    refine peel_unique (by norm_num) (fun x hx => hposL0 x (hL1L hx)) ?_ ?_
    · intro x hx y hy hdx hdy
      exact S2 13 (by norm_num) (by norm_num) (by decide) x (Finset.mem_sdiff.mp (hLP' (hL1L hx))).1
        y (Finset.mem_sdiff.mp (hLP' (hL1L hy))).1 hdx hdy
    · intro x hx hd
      have hxPF := hLP' (hL1L hx)
      rcases nx13_a (hP' x hxPF).1 hd with rfl | hge
      · rw [show β 103 = (104 / 103) * (824 / 822) by simp [β]]
      · have hbx : β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by simpa using (hBd x hxPF).2
        exact hbx.trans ((B_anti (by norm_num) hge).trans (by norm_num))
  set L2 := L1.filter (fun x => ¬ 13 ∣ x + 1)
  have hL2L : L2 ⊆ L := (Finset.filter_subset _ _).trans hL1L
  have hpeel17 : ∏ x ∈ L2, β x ≤ ((68 / 67) * (670 / 668)) * ∏ x ∈ L2.filter (fun x => ¬ 17 ∣ x + 1), β x := by
    refine peel_unique (by norm_num) (fun x hx => hposL0 x (hL2L hx)) ?_ ?_
    · intro x hx y hy hdx hdy
      exact S2 17 (by norm_num) (by norm_num) (by decide) x (Finset.mem_sdiff.mp (hLP' (hL2L hx))).1
        y (Finset.mem_sdiff.mp (hLP' (hL2L hy))).1 hdx hdy
    · intro x hx hd
      have hxPF := hLP' (hL2L hx)
      rcases nx17_a (hP' x hxPF).1 hd with rfl | hge
      · rw [show β 67 = (68 / 67) * (670 / 668) by simp [β]]
      · by_cases h101 : x = 101
        · subst h101; exact absurd (by decide : 3 ∣ 101 + 1) (hcl3 101 hxPF)
        · have hge' : 135 ≤ x := by
            by_contra hlt; push Not at hlt
            obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
            obtain rfl : x = 17 * k - 1 := by omega
            have hxp := (hP' (17 * k - 1) hxPF).1
            interval_cases k <;> first | omega | (norm_num at hxp; done) | (exact hcl3 _ hxPF (by decide))
          have hbx : β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by simpa using (hBd x hxPF).2
          exact hbx.trans ((B_anti (by norm_num) hge').trans (by norm_num))
  set L3 := L2.filter (fun x => ¬ 17 ∣ x + 1)
  have hL3L : L3 ⊆ L := (Finset.filter_subset _ _).trans hL2L
  have hpeel19 : ∏ x ∈ L3, β x ≤ ((152 / 151) * (1510 / 1508)) * ∏ x ∈ L3.filter (fun x => ¬ 19 ∣ x + 1), β x := by
    refine peel_unique (by norm_num) (fun x hx => hposL0 x (hL3L hx)) ?_ ?_
    · intro x hx y hy hdx hdy
      exact S2 19 (by norm_num) (by norm_num) (by decide) x (Finset.mem_sdiff.mp (hLP' (hL3L hx))).1
        y (Finset.mem_sdiff.mp (hLP' (hL3L hy))).1 hdx hdy
    · intro x hx hd
      have hxPF := hLP' (hL3L hx)
      have hx37 : x ≠ 37 := fun h => h37n (h ▸ (Finset.mem_sdiff.mp hxPF).1)
      rcases nx19_no37_cl57 (hP' x hxPF).1 hx37 hd with rfl | hge
      · exact absurd (by decide : 3 ∣ 113 + 1) (hcl3 113 hxPF)
      · by_cases h151 : x = 151
        · subst h151; rw [show β 151 = (152 / 151) * (1510 / 1508) by simp [β]]
        · have hge' : 265 ≤ x := by
            by_contra hlt; push Not at hlt
            obtain ⟨k, hk⟩ := hd; have hklt : k < 14 := by omega
            obtain rfl : x = 19 * k - 1 := by omega
            have hxp := (hP' (19 * k - 1) hxPF).1
            interval_cases k <;>
              first | omega | (norm_num at hxp; done) | (exact hcl3 _ hxPF (by decide)) | (exact hcl5 _ hxPF (by decide))
          have hbx : β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by simpa using (hBd x hxPF).2
          exact hbx.trans ((B_anti (by norm_num) hge').trans (by norm_num))
  set L4 := L3.filter (fun x => ¬ 19 ∣ x + 1)
  have hL4L : L4 ⊆ L := (Finset.filter_subset _ _).trans hL3L
  -- Every x ∈ L4 has NO odd prime divisor of x + 1 at all!
  have hL4none : ∀ x ∈ L4, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → False := by
    intro x hx c hc hc2 hd
    have hx4 := Finset.mem_filter.mp hx
    have hx3 := Finset.mem_filter.mp hx4.1
    have hx2 := Finset.mem_filter.mp hx3.1
    have hx1 := Finset.mem_filter.mp hx2.1
    have hmem := hLleaf x hx1.1 c hc hc2 hd
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcl3 x (hLP' hx1.1) hd
    · exact hcl5 x (hLP' hx1.1) hd
    · exact hcl7 x (hLP' hx1.1) hd
    · exact hx1.2 hd
    · exact hx2.2 hd
    · exact hx3.2 hd
    · exact hx4.2 hd
    · exact hcl31 x (hLP' hx1.1) hd
    · exact hcl61 x (hLP' hx1.1) hd
    · exact hclq x (hLP' hx1.1) hd
  have hM : ∏ x ∈ L4, β x ≤ ((128 / 127) * (1016 / 1014)) * (2048 / 2047) := by
    refine mersenne_std (fun x hx => hP' x (hLP' (hL4L hx)))
      (fun x hx h => h3P (h ▸ (Finset.mem_sdiff.mp (hLP' (hL4L hx))).1))
      (fun x hx h => (Finset.mem_sdiff.mp (hLP' (hL4L hx))).2 (by simp [F, h]))
      (fun x hx h => (Finset.mem_sdiff.mp (hLP' (hL4L hx))).2 (by simp [F, h]))
      hL4none
      (fun x hx => hposL x (hL4L hx))
      (fun x hx => by simpa using (hBd x (hLP' (hL4L hx))).2)
      (fun _ => by rw [show β 127 = (128 / 127) * (1016 / 1014) by simp [β]])
      (by norm_num)
  have hL_all : ∏ x ∈ L, β x ≤ (374 / 372) * (((104 / 103) * (824 / 822)) *
      (((68 / 67) * (670 / 668)) * (((152 / 151) * (1510 / 1508)) *
        (((128 / 127) * (1016 / 1014)) * (2048 / 2047))))) := by
    calc ∏ x ∈ L, β x
        ≤ (374 / 372) * ∏ x ∈ L1, β x := hpeel11
      _ ≤ (374 / 372) * (((104 / 103) * (824 / 822)) * ∏ x ∈ L2, β x) := mul_le_mul_of_nonneg_left hpeel13 (by norm_num)
      _ ≤ (374 / 372) * (((104 / 103) * (824 / 822)) * (((68 / 67) * (670 / 668)) * ∏ x ∈ L3, β x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpeel17 (by norm_num)) (by norm_num)
      _ ≤ (374 / 372) * (((104 / 103) * (824 / 822)) * (((68 / 67) * (670 / 668)) *
            (((152 / 151) * (1510 / 1508)) * ∏ x ∈ L4, β x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpeel19 (by norm_num)) (by norm_num)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)
  have hprod0 : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg hposL0
  have hmain1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) *
      ((32768 * 18 * 20 : ℚ) / (19305 * 17 * 19) * (2097154 / 2097153)) *
      ((374 / 372) * (((104 / 103) * (824 / 822)) *
        (((68 / 67) * (670 / 668)) * (((152 / 151) * (1510 / 1508)) *
          (((128 / 127) * (1016 / 1014)) * (2048 / 2047)))))) := by
    have hmul1 := mul_le_mul_of_nonneg_left hKK (by positivity : (0 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ m)
    simp only [pow_zero, mul_one] at hmain
    have hstep1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) *
        ((32768 * 18 * 20 : ℚ) / (19305 * 17 * 19) * (2097154 / 2097153)) * ∏ x ∈ L, β x :=
      hmain.trans (mul_le_mul_of_nonneg_right hmul1 hprod0)
    exact hstep1.trans (mul_le_mul_of_nonneg_left hL_all (by positivity))
  exact close_20 hm20 hmain1 (by norm_num) (by norm_num) (by norm_num)

-- Section 5. Unified t = 95 / 94 engine (not 17 ∈ P, 19 ∈ P).
-- Proves: (a) 37 ∈ P or 43 ∈ P, (b) 23 ∈ P or 47 ∈ P,
-- (c) when not 23 ∈ P (so 47 ∈ P), forces 37 ∈ P, 43 ∈ P, and 73 ∈ P.

private theorem kill_95_94 {m q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p)
    (hm20 : 2 ^ 20 ≤ m)
    (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h11P : 11 ∈ P) (h13P : 13 ∈ P)
    (h19P : 19 ∈ P) (h31P : 31 ∈ P) (h61P : 61 ∈ P)
    (h17n : 17 ∉ P)
    (hqp : q.Prime) (hqge : 2 ^ 34 + 1 ≤ q) (hq3 : 3 ∣ q + 1) (hqd : q ∣ 2 ^ m + 1) (hqP : q ∈ P)
    (no23 no37 no43 no47 no73 : Prop)
    [Decidable no23] [Decidable no37] [Decidable no43] [Decidable no47] [Decidable no73]
    (hno23 : no23 → 23 ∉ P) (hno37 : no37 → 37 ∉ P) (hno43 : no43 → 43 ∉ P)
    (hno47 : no47 → 47 ∉ P) (hno73 : no73 → 73 ∉ P)
    (w11 w19 w23 w47 : ℚ)
    (hw11 : w11 = if no43 then 374 / 372 else (44 / 43) * (602 / 600))
    (hw19 : w19 = if no37 then 152 / 150
      else if no73 then (38 / 37) * (740 / 738)
      else (38 / 37) * ((74 / 73) * (1022 / 1020)))
    (hw23 : w23 = if no23 then 1 else (24 / 23 / (95 / 94)) * (368 / 366))
    (hw47 : w47 = if no47 then 1 else (48 / 47 / (95 / 94)) * (752 / 750))
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) *
      ((32768 * 20 : ℚ) / (19305 * 19) * (2097154 / 2097153) * (95 / 94) ^ 2) *
      (w11 * (((104 / 103) * (824 / 822)) * (w19 *
        ((((128 / 127) * (1016 / 1014)) * (2048 / 2047)) * (w23 * w47))))) < 2) :
    False := by
  classical
  have hK3 : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 5 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨-, -, S2, S4, -, S6, -, S8⟩ := facts hP hK3 E
  have hqbig : 2097153 ≤ q := by norm_num at hqge; omega
  have hqne3 : q ≠ 3 := by omega
  set F : Finset ℕ := {5, 7, 11, 13, 19, 31, 61, q}
  have hFP : F ⊆ P := by
    intro x hx; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (hP p (hFP hp)).1
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hK0 : 0 < 3 ^ 5 * ∏ p ∈ F, p :=
    mul_pos (by positivity) (Finset.prod_pos fun p hp => (hFp p hp).pos)
  have hE' := strip_subset hFP E
  have hcl5 : ∀ p ∈ P \ F, ¬ 5 ∣ p + 1 := fun p hp hd => by
    have heq := S2 5 (by norm_num) (by norm_num) (by decide) p (Finset.mem_sdiff.mp hp).1 19 h19P hd (by norm_num)
    exact (Finset.mem_sdiff.mp hp).2 (by simp [F, heq])
  have hcl7 : ∀ p ∈ P \ F, ¬ 7 ∣ p + 1 := fun p hp hd => by
    have heq := S2 7 (by norm_num) (by norm_num) (by decide) p (Finset.mem_sdiff.mp hp).1 13 h13P hd (by norm_num)
    exact (Finset.mem_sdiff.mp hp).2 (by simp [F, heq])
  have hcl31 : ∀ p ∈ P \ F, ¬ 31 ∣ p + 1 := fun p hp hd => by
    have heq := S2 31 (by norm_num) (by norm_num) (by decide) p (Finset.mem_sdiff.mp hp).1 61 h61P hd (by norm_num)
    exact (Finset.mem_sdiff.mp hp).2 (by simp [F, heq])
  have hcl61 : ∀ p ∈ P \ F, ¬ 61 ∣ p + 1 := fun p hp hd =>
    S8 61 (by norm_num) (by norm_num) (by decide) (by norm_num) p (Finset.mem_sdiff.mp hp).1 hd
  have hclq : ∀ p ∈ P \ F, ¬ q ∣ p + 1 := fun p hp hd =>
    S4 q hqp (by omega) (by simp [hqne3]) hqd p (Finset.mem_sdiff.mp hp).1 hd
  have hprodF_eq : ∏ p ∈ F, (p + 1) = 6 * 8 * 12 * 14 * 20 * 32 * 62 * (q + 1) := by
    have hq5 : (5 : ℕ) ≠ q := by omega
    have hq7 : (7 : ℕ) ≠ q := by omega
    have hq11 : (11 : ℕ) ≠ q := by omega
    have hq13 : (13 : ℕ) ≠ q := by omega
    have hq19 : (19 : ℕ) ≠ q := by omega
    have hq31 : (31 : ℕ) ≠ q := by omega
    have hq61 : (61 : ℕ) ≠ q := by omega
    simp [F, hq5, hq7, hq11, hq13, hq19, hq31, hq61]; ring
  have hprodF_den : ∏ p ∈ F, p = 5 * 7 * 11 * 13 * 19 * 31 * 61 * q := by
    have hq5 : (5 : ℕ) ≠ q := by omega
    have hq7 : (7 : ℕ) ≠ q := by omega
    have hq11 : (11 : ℕ) ≠ q := by omega
    have hq13 : (13 : ℕ) ≠ q := by omega
    have hq19 : (19 : ℕ) ≠ q := by omega
    have hq31 : (31 : ℕ) ≠ q := by omega
    have hq61 : (61 : ℕ) ≠ q := by omega
    simp [F, hq5, hq7, hq11, hq13, hq19, hq31, hq61]; ring
  have h3F : 3 ^ 3 ∣ ∏ p ∈ F, (p + 1) := by
    rw [hprodF_eq]
    obtain ⟨u, hu⟩ := hq3
    rw [hu]
    exact ⟨2 * 8 * 4 * 14 * 20 * 32 * 62 * u, by ring⟩
  have hrem : ∑ p ∈ P \ F, padicValNat 3 (p + 1) ≤ 2 :=
    budget_sdiff_le hP h3P E hFP h3F (by norm_num) rfl
  have hKK : ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ)) ≤
      (32768 * 20 : ℚ) / (19305 * 19) * (2097154 / 2097153) := by
    rw [hprodF_eq, hprodF_den]
    have hq_rat : ((q : ℚ) + 1) / (q : ℚ) ≤ 2097154 / 2097153 := by
      have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
      have hqle : (2097153 : ℚ) ≤ q := by exact_mod_cast hqbig
      rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith
    have hsplit : (((1 + 3 ^ 5) * (6 * 8 * 12 * 14 * 20 * 32 * 62 * (q + 1)) : ℕ) : ℚ) /
        ((3 ^ 5 * (5 * 7 * 11 * 13 * 19 * 31 * 61 * q) : ℕ) : ℚ) =
        (32768 * 20 : ℚ) / (19305 * 19) * (((q : ℚ) + 1) / (q : ℚ)) := by
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      push_cast; field_simp; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hq_rat (by norm_num)
  let t : ℚ := 95 / 94
  have hv23 : padicValNat 3 24 = 1 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv37 : padicValNat 3 38 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv43 : padicValNat 3 44 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv47 : padicValNat 3 48 = 1 := v3_eq (r := 16) (by decide) (by norm_num)
  have hv71 : padicValNat 3 72 = 2 := v3_eq (r := 8) (by decide) (by norm_num)
  have hv73 : padicValNat 3 74 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv103 : padicValNat 3 104 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv127 : padicValNat 3 128 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  let b73 : ℚ := (74 / 73) * (1022 / 1020)
  let b37 : ℚ := if no73 then (38 / 37) * (740 / 738) else (38 / 37) * b73
  let b43 : ℚ := (44 / 43) * (602 / 600)
  let b103 : ℚ := (104 / 103) * (824 / 822)
  let b127 : ℚ := (128 / 127) * (1016 / 1014)
  let b23 : ℚ := (24 / 23 / t) * (368 / 366)
  let b47 : ℚ := (48 / 47 / t) * (752 / 750)
  let b71 : ℚ := (72 / 71 / t ^ 2) * (284 / 282)
  let β : ℕ → ℚ := fun x =>
    if x = 73 then b73
    else if x = 37 then b37
    else if x = 43 then b43
    else if x = 103 then b103
    else if x = 127 then b127
    else if x = 23 then b23
    else if x = 47 then b47
    else if x = 71 then b71
    else (((x : ℚ) + 1) / ((x : ℚ) - 1)) / t ^ padicValNat 3 (x + 1)
  have hBd : ∀ p ∈ P \ F, (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases e73 : p = 73; · subst e73; simp only [β, if_pos rfl, show 73 + 1 = 74 by norm_num, hv73]; norm_num [b73, t]
    by_cases e37 : p = 37
    · subst e37; simp only [β, if_neg e73, if_pos rfl, show 37 + 1 = 38 by norm_num, hv37]
      by_cases h73c : no73 <;> simp only [b37, if_pos, if_neg, h73c] <;> norm_num [b73, t]
    by_cases e43 : p = 43; · subst e43; simp only [β, if_neg e73, if_neg e37, if_pos rfl, show 43 + 1 = 44 by norm_num, hv43]; norm_num [b43, t]
    by_cases e103 : p = 103; · subst e103; simp only [β, if_neg e73, if_neg e37, if_neg e43, if_pos rfl, show 103 + 1 = 104 by norm_num, hv103]; norm_num [b103, t]
    by_cases e127 : p = 127; · subst e127; simp only [β, if_neg e73, if_neg e37, if_neg e43, if_neg e103, if_pos rfl, show 127 + 1 = 128 by norm_num, hv127]; norm_num [b127, t]
    by_cases e23 : p = 23; · subst e23; simp only [β, if_neg e73, if_neg e37, if_neg e43, if_neg e103, if_neg e127, if_pos rfl, show 23 + 1 = 24 by norm_num, hv23]; norm_num [b23, t]
    by_cases e47 : p = 47; · subst e47; simp only [β, if_neg e73, if_neg e37, if_neg e43, if_neg e103, if_neg e127, if_neg e23, if_pos rfl, show 47 + 1 = 48 by norm_num, hv47]; norm_num [b47, t]
    by_cases e71 : p = 71; · subst e71; simp only [β, if_neg e73, if_neg e37, if_neg e43, if_neg e103, if_neg e127, if_neg e23, if_neg e47, if_pos rfl, show 71 + 1 = 72 by norm_num, hv71]; norm_num [b71, t]
    simp only [β, if_neg e73, if_neg e37, if_neg e43, if_neg e103, if_neg e127, if_neg e23, if_neg e47, if_neg e71]
    exact ⟨default_le_self (hP' p hp).1.two_le (by norm_num [t]), le_refl _⟩
  have h4β : ∀ p ∈ P \ F, ∀ c ∈ P \ F, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert 3 F → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c hc hd _ hne
    have hpp := (hP' p hp).1
    have hwp := (hBd p hp).2
    have hcases : c = 73 ∨ c = 37 ∨ c = 43 ∨ c = 103 ∨ c = 127 ∨ c = 23 ∨ c = 47 ∨ c = 71 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8])
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show 73 + 1 = 74 by norm_num, hv73, show β 73 = b73 by simp [β]]
      exact far_step_t (c := 73) (N := 1021) (vc := 0) (vp := 0) (by norm_num)
        (nx73_cl57 hpp hd (hcl5 p hp) (hcl7 p hp)) (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b73, t])
    · rw [show 37 + 1 = 38 by norm_num, hv37, show β 37 = b37 by simp [β]]
      by_cases h73c : no73
      · rw [show b37 = (38 / 37) * (740 / 738) by simp [b37, h73c]]
        rcases nx37_cl57 hpp hd (hcl5 p hp) (hcl7 p hp) with rfl | rfl | hfar
        · exact absurd (Finset.mem_sdiff.mp hp).1 (hno73 h73c)
        · exact far_step_t (c := 37) (N := 443) (vc := 0) (vp := 1) (by norm_num) (le_refl _)
            (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [t])
        · exact far_step_t (c := 37) (N := 739) (vc := 0) (vp := 0) (by norm_num) hfar
            (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [t])
      · rw [show b37 = (38 / 37) * b73 by simp [b37, h73c]]
        rcases nx37_cl57 hpp hd (hcl5 p hp) (hcl7 p hp) with rfl | rfl | hfar
        · rw [show β 73 = b73 by simp [β]]; norm_num [b73, t]
        · exact far_step_t (c := 37) (N := 443) (vc := 0) (vp := 1) (by norm_num) (le_refl _)
            (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b73, t])
        · exact far_step_t (c := 37) (N := 739) (vc := 0) (vp := 0) (by norm_num) hfar
            (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b73, t])
    · rw [show 43 + 1 = 44 by norm_num, hv43, show β 43 = b43 by simp [β]]
      rcases nx43_cl57 hpp hd (hcl5 p hp) (hcl7 p hp) with rfl | hfar
      · exact far_step_t (c := 43) (N := 257) (vc := 0) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b43, t])
      · exact far_step_t (c := 43) (N := 601) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b43, t])
    · rw [show 103 + 1 = 104 by norm_num, hv103, show β 103 = b103 by simp [β]]
      rcases nx103_cl57 hpp hd (hcl5 p hp) (hcl7 p hp) with rfl | hfar
      · exact far_step_t (c := 103) (N := 617) (vc := 0) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b103, t])
      · exact far_step_t (c := 103) (N := 823) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b103, t])
    · rw [show 127 + 1 = 128 by norm_num, hv127, show β 127 = b127 by simp [β]]
      rcases nx127_cl57 hpp hd (hcl5 p hp) (hcl7 p hp) with rfl | hfar
      · exact far_step_t (c := 127) (N := 761) (vc := 0) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b127, t])
      · exact far_step_t (c := 127) (N := 1015) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b127, t])
    · rw [show 23 + 1 = 24 by norm_num, hv23, show β 23 = b23 by simp [β]]
      rcases nx23_cl5 hpp hd (hcl5 p hp) with rfl | hfar
      · exact far_step_t (c := 23) (N := 137) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b23, t])
      · exact far_step_t (c := 23) (N := 367) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b23, t])
    · rw [show 47 + 1 = 48 by norm_num, hv47, show β 47 = b47 by simp [β]]
      rcases nx47_cl57 hpp hd (hcl5 p hp) (hcl7 p hp) with rfl | rfl | hfar
      · exact far_step_t (c := 47) (N := 281) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b47, t])
      · exact far_step_t (c := 47) (N := 563) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [t]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [b47, t])
      · exact far_step_t (c := 47) (N := 751) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b47, t])
    · rw [show 71 + 1 = 72 by norm_num, hv71, show β 71 = b71 by simp [β]]
      exact far_step_t (c := 71) (N := 283) (vc := 2) (vp := 0) (by norm_num) (nx71_a hpp hd)
        (by norm_num [t]) (Nat.zero_le _) hwp (by norm_num [b71, t])
  obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen_t hP' (hK_strip3 hFp) hK0 hE'
    (t := t) (by norm_num [t]) hrem β hBd h4β
  have hposL : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (div_pos (by positivity) (pow_pos (by norm_num [t]) _)) (hBd x (hLP' hx)).1
  have hposL0 : ∀ x ∈ L, 0 ≤ β x := fun x hx => (hposL x hx).le
  have hw11_ge1 : 1 ≤ w11 := by rw [hw11]; split_ifs <;> norm_num
  have hw19_ge1 : 1 ≤ w19 := by rw [hw19]; split_ifs <;> norm_num
  have hw23_ge1 : 1 ≤ w23 := by rw [hw23]; split_ifs <;> norm_num
  have hw47_ge1 : 1 ≤ w47 := by rw [hw47]; split_ifs <;> norm_num
  -- Peel leaves using 11, then 13, then 19.
  have hpeel11 : ∏ x ∈ L, β x ≤ w11 * ∏ x ∈ L.filter (fun x => ¬ 11 ∣ x + 1), β x := by
    refine peel_unique hw11_ge1 hposL0 ?_ ?_
    · intro x hx y hy hdx hdy
      exact S2 11 (by norm_num) (by norm_num) (by decide) x (Finset.mem_sdiff.mp (hLP' hx)).1
        y (Finset.mem_sdiff.mp (hLP' hy)).1 hdx hdy
    · intro x hx hd
      have hxPF := hLP' hx
      by_cases h43c : no43
      · rw [hw11, if_pos h43c]
        have hx43 : x ≠ 43 := fun h => hno43 h43c (h ▸ (Finset.mem_sdiff.mp hxPF).1)
        have h11sq : ¬ 11 * 11 ∣ x + 1 :=
          S6 11 (by norm_num) (by norm_num) (by decide) x (Finset.mem_sdiff.mp hxPF).1
        rcases nx11_no43_cl57 (hP' x hxPF).1 hx43 hd (hcl5 x hxPF) (hcl7 x hxPF) h11sq with rfl | rfl | rfl | hge
        · have hv := one_le_v3_of_dvd (by norm_num : 0 < 131 + 1) (by decide)
          have h1 : (((131 : ℚ) + 1) / ((131 : ℚ) - 1)) / t ^ padicValNat 3 (131 + 1) ≤
              (((131 : ℚ) + 1) / ((131 : ℚ) - 1)) / t :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num [t])
              (by simpa [pow_one] using pow_le_pow_right₀ (by norm_num [t] : (1 : ℚ) ≤ t) hv)
          exact ((hBd 131 hxPF).2.trans h1).trans (by norm_num [t])
        · have hv := one_le_v3_of_dvd (by norm_num : 0 < 197 + 1) (by decide)
          have h1 : (((197 : ℚ) + 1) / ((197 : ℚ) - 1)) / t ^ padicValNat 3 (197 + 1) ≤
              (((197 : ℚ) + 1) / ((197 : ℚ) - 1)) / t :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num [t])
              (by simpa [pow_one] using pow_le_pow_right₀ (by norm_num [t] : (1 : ℚ) ≤ t) hv)
          exact ((hBd 197 hxPF).2.trans h1).trans (by norm_num [t])
        · have hv := one_le_v3_of_dvd (by norm_num : 0 < 263 + 1) (by decide)
          have h1 : (((263 : ℚ) + 1) / ((263 : ℚ) - 1)) / t ^ padicValNat 3 (263 + 1) ≤
              (((263 : ℚ) + 1) / ((263 : ℚ) - 1)) / t :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num [t])
              (by simpa [pow_one] using pow_le_pow_right₀ (by norm_num [t] : (1 : ℚ) ≤ t) hv)
          exact ((hBd 263 hxPF).2.trans h1).trans (by norm_num [t])
        · have h1 : (((x : ℚ) + 1) / ((x : ℚ) - 1)) / t ^ padicValNat 3 (x + 1) ≤
              ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
            div_le_self (B_nonneg (by omega)) (one_le_pow₀ (by norm_num [t]))
          exact ((hBd x hxPF).2.trans h1).trans ((B_anti (by norm_num) hge).trans (by norm_num))
      · rw [hw11, if_neg h43c]
        rcases nx11_a (hP' x hxPF).1 hd with rfl | hge
        · rw [show β 43 = b43 by simp [β]]
        · have h1 : (((x : ℚ) + 1) / ((x : ℚ) - 1)) / t ^ padicValNat 3 (x + 1) ≤
              ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
            div_le_self (B_nonneg (by omega)) (one_le_pow₀ (by norm_num [t]))
          exact ((hBd x hxPF).2.trans h1).trans ((B_anti (by norm_num) hge).trans (by norm_num))
  set L1 := L.filter (fun x => ¬ 11 ∣ x + 1)
  have hL1L : L1 ⊆ L := Finset.filter_subset _ _
  have hpeel13 : ∏ x ∈ L1, β x ≤ b103 * ∏ x ∈ L1.filter (fun x => ¬ 13 ∣ x + 1), β x := by
    refine peel_unique (by norm_num [b103]) (fun x hx => hposL0 x (hL1L hx)) ?_ ?_
    · intro x hx y hy hdx hdy
      exact S2 13 (by norm_num) (by norm_num) (by decide) x (Finset.mem_sdiff.mp (hLP' (hL1L hx))).1
        y (Finset.mem_sdiff.mp (hLP' (hL1L hy))).1 hdx hdy
    · intro x hx hd
      have hxPF := hLP' (hL1L hx)
      rcases nx13_a (hP' x hxPF).1 hd with rfl | hge
      · rw [show β 103 = b103 by simp [β]]
      · have h1 : (((x : ℚ) + 1) / ((x : ℚ) - 1)) / t ^ padicValNat 3 (x + 1) ≤
            ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
          div_le_self (B_nonneg (by omega)) (one_le_pow₀ (by norm_num [t]))
        exact ((hBd x hxPF).2.trans h1).trans ((B_anti (by norm_num) hge).trans (by norm_num [b103]))
  set L2 := L1.filter (fun x => ¬ 13 ∣ x + 1)
  have hL2L : L2 ⊆ L := (Finset.filter_subset _ _).trans hL1L
  have hpeel19 : ∏ x ∈ L2, β x ≤ w19 * ∏ x ∈ L2.filter (fun x => ¬ 19 ∣ x + 1), β x := by
    refine peel_unique hw19_ge1 (fun x hx => hposL0 x (hL2L hx)) ?_ ?_
    · intro x hx y hy hdx hdy
      exact S2 19 (by norm_num) (by norm_num) (by decide) x (Finset.mem_sdiff.mp (hLP' (hL2L hx))).1
        y (Finset.mem_sdiff.mp (hLP' (hL2L hy))).1 hdx hdy
    · intro x hx hd
      have hxPF := hLP' (hL2L hx)
      rcases nx19_a (hP' x hxPF).1 hd with rfl | rfl | hge
      · by_cases h37c : no37
        · exact absurd (Finset.mem_sdiff.mp hxPF).1 (hno37 h37c)
        · rw [show β 37 = b37 by simp [β], hw19, if_neg h37c]
      · have hv := one_le_v3_of_dvd (by norm_num : 0 < 113 + 1) (by decide)
        have h1 : (((113 : ℚ) + 1) / ((113 : ℚ) - 1)) / t ^ padicValNat 3 (113 + 1) ≤
            (((113 : ℚ) + 1) / ((113 : ℚ) - 1)) / t :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num [t])
            (by simpa [pow_one] using pow_le_pow_right₀ (by norm_num [t] : (1 : ℚ) ≤ t) hv)
        have h2 : (((113 : ℚ) + 1) / ((113 : ℚ) - 1)) / t ≤ w19 := by
          rw [hw19]; split_ifs <;> norm_num [t]
        exact ((hBd 113 hxPF).2.trans h1).trans h2
      · have h1 : (((x : ℚ) + 1) / ((x : ℚ) - 1)) / t ^ padicValNat 3 (x + 1) ≤
            ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
          div_le_self (B_nonneg (by omega)) (one_le_pow₀ (by norm_num [t]))
        have h2 : (((151 : ℚ) + 1) / ((151 : ℚ) - 1)) ≤ w19 := by
          rw [hw19]; split_ifs <;> norm_num
        exact ((hBd x hxPF).2.trans h1).trans ((B_anti (by norm_num) hge).trans h2)
  set L3 := L2.filter (fun x => ¬ 19 ∣ x + 1)
  have hL3L : L3 ⊆ L := (Finset.filter_subset _ _).trans hL2L
  have hL3only : ∀ x ∈ L3, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 3 := by
    intro x hx c hc hc2 hd
    have hx3 := Finset.mem_filter.mp hx
    have hx2 := Finset.mem_filter.mp hx3.1
    have hx1 := Finset.mem_filter.mp hx2.1
    have hmem := hLleaf x hx1.1 c hc hc2 hd
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hd (hcl5 x (hLP' hx1.1))
    · exact absurd hd (hcl7 x (hLP' hx1.1))
    · exact absurd hd hx1.2
    · exact absurd hd hx2.2
    · exact absurd hd hx3.2
    · exact absurd hd (hcl31 x (hLP' hx1.1))
    · exact absurd hd (hcl61 x (hLP' hx1.1))
    · exact absurd hd (hclq x (hLP' hx1.1))
  have hM : ∏ x ∈ L3.filter (fun x => ¬ 3 ∣ x + 1), β x ≤ b127 * (2048 / 2047) := by
    refine mersenne_std (fun x hx => hP' x (hLP' (hL3L (Finset.mem_filter.mp hx).1)))
      (fun x hx h => h3P (h ▸ (Finset.mem_sdiff.mp (hLP' (hL3L (Finset.mem_filter.mp hx).1))).1))
      (fun x hx h => (Finset.mem_sdiff.mp (hLP' (hL3L (Finset.mem_filter.mp hx).1))).2 (by simp [F, h]))
      (fun x hx h => (Finset.mem_sdiff.mp (hLP' (hL3L (Finset.mem_filter.mp hx).1))).2 (by simp [F, h]))
      (fun x hx c hc hc2 hd => (Finset.mem_filter.mp hx).2 (hL3only x (Finset.mem_filter.mp hx).1 c hc hc2 hd ▸ hd))
      (fun x hx => hposL x (hL3L (Finset.mem_filter.mp hx).1))
      (fun x hx => by
        have hxL := hL3L (Finset.mem_filter.mp hx).1
        have hv0 : padicValNat 3 (x + 1) = 0 := padicValNat.eq_zero_of_not_dvd (Finset.mem_filter.mp hx).2
        simpa [hv0] using (hBd x (hLP' hxL)).2)
      (fun _ => by rw [show β 127 = b127 by simp [β]])
      (by norm_num [b127])
  -- Pure-3 part of L3: active set is {23, 47} (since 5, 11 ∈ F, 17 ∉ P, b71 ≤ 1, ≥ 191 has B/t ≤ 1).
  set LZ := L3.filter (fun x => 3 ∣ x + 1)
  let βZ : ℕ → ℚ := fun x => if x = 23 then w23 else if x = 47 then w47 else β x
  have hZ_eq : ∏ x ∈ LZ, β x = ∏ x ∈ LZ, βZ x := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hxPF := hLP' (hL3L (Finset.mem_filter.mp hx).1)
    by_cases hx23 : x = 23
    · subst hx23
      have hn23 : ¬ no23 := fun h => hno23 h (Finset.mem_sdiff.mp hxPF).1
      simp [βZ, β, hw23, hn23, b23, t]
    by_cases hx47 : x = 47
    · subst hx47
      have hn47 : ¬ no47 := fun h => hno47 h (Finset.mem_sdiff.mp hxPF).1
      simp [βZ, β, hw47, hn47, b47, t]
    simp [βZ, hx23, hx47]
  have hZ : ∏ x ∈ LZ, β x ≤ w23 * w47 := by
    rw [hZ_eq]
    have hleA : ∏ x ∈ LZ, βZ x ≤ ∏ x ∈ ({23, 47} : Finset ℕ), βZ x := by
      refine prod_le_active ?_ ?_ ?_
      · intro x hx
        by_cases hx23 : x = 23
        · subst hx23; simp [βZ]; linarith [hw23_ge1]
        by_cases hx47 : x = 47
        · subst hx47; simp [βZ]; linarith [hw47_ge1]
        simp only [βZ, if_neg hx23, if_neg hx47]
        exact hposL0 x (hL3L (Finset.mem_filter.mp hx).1)
      · intro x hx hxA
        have hx3 := Finset.mem_filter.mp hx
        have hxPF := hLP' (hL3L hx3.1)
        have hx23 : x ≠ 23 := fun h => hxA (by simp [h])
        have hx47 : x ≠ 47 := fun h => hxA (by simp [h])
        simp only [βZ, if_neg hx23, if_neg hx47]
        by_cases hlt : x < 191
        · have hmem := leaf3_lt_191 (hP' x hxPF).1 (hP' x hxPF).2 hx3.2
            (v3_le_of_sum_le hxPF hrem) (hL3only x hx3.1) hlt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (by simp [F]) (Finset.mem_sdiff.mp hxPF).2
          · exact absurd (by simp [F]) (Finset.mem_sdiff.mp hxPF).2
          · exact absurd (Finset.mem_sdiff.mp hxPF).1 h17n
          · exact absurd rfl hx23
          · exact absurd rfl hx47
          · rw [show β 71 = b71 by simp [β]]; norm_num [b71, t]
        · exact (hBd x hxPF).2.trans (leaf3_tail_le_one_t (N := 191) (by norm_num) (by omega)
            (by norm_num [t]) hx3.2 (by norm_num [t]))
      · intro x hxA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
        rcases hxA with rfl | rfl
        · simp [βZ, hw23_ge1]
        · simp [βZ, hw47_ge1]
    have hexp : ∏ x ∈ ({23, 47} : Finset ℕ), βZ x = w23 * w47 := by simp [βZ]
    exact hleA.trans (le_of_eq hexp)
  have hL3 : ∏ x ∈ L3, β x ≤ (b127 * (2048 / 2047)) * (w23 * w47) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L3 (fun x => 3 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun x hx => hposL0 x (hL3L (Finset.mem_filter.mp hx).1)) (by norm_num [b127])
  have hL_all : ∏ x ∈ L, β x ≤ w11 * (b103 * (w19 * ((b127 * (2048 / 2047)) * (w23 * w47)))) := by
    calc ∏ x ∈ L, β x
        ≤ w11 * ∏ x ∈ L1, β x := hpeel11
      _ ≤ w11 * (b103 * ∏ x ∈ L2, β x) := mul_le_mul_of_nonneg_left hpeel13 (by linarith)
      _ ≤ w11 * (b103 * (w19 * ∏ x ∈ L3, β x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpeel19 (by norm_num [b103])) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL3 (by linarith)) (by norm_num [b103])) (by linarith)
  have hprod0 : 0 ≤ t ^ 2 * ∏ x ∈ L, β x :=
    mul_nonneg (by norm_num [t]) (Finset.prod_nonneg hposL0)
  have hmain1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) *
      ((32768 * 20 : ℚ) / (19305 * 19) * (2097154 / 2097153) * (95 / 94) ^ 2) *
      (w11 * (((104 / 103) * (824 / 822)) * (w19 *
        ((((128 / 127) * (1016 / 1014)) * (2048 / 2047)) * (w23 * w47))))) := by
    have hmul1 := mul_le_mul_of_nonneg_left hKK (by positivity : (0 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ m)
    have hstep1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) *
        ((32768 * 20 : ℚ) / (19305 * 19) * (2097154 / 2097153)) * t ^ 2 * ∏ x ∈ L, β x := by
      calc (2 : ℚ)
          ≤ (1 + 1 / (2 : ℚ) ^ m) * ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
              ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ)) * t ^ 2 * ∏ x ∈ L, β x := hmain
        _ = ((1 + 1 / (2 : ℚ) ^ m) * ((((1 + 3 ^ 5) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) /
              ((3 ^ 5 * ∏ p ∈ F, p : ℕ) : ℚ))) * (t ^ 2 * ∏ x ∈ L, β x) := by ring
        _ ≤ ((1 + 1 / (2 : ℚ) ^ m) * ((32768 * 20 : ℚ) / (19305 * 19) * (2097154 / 2097153))) * (t ^ 2 * ∏ x ∈ L, β x) :=
              mul_le_mul_of_nonneg_right hmul1 hprod0
        _ = _ := by ring
    exact (hstep1.trans (mul_le_mul_of_nonneg_left hL_all (by norm_num [t]; positivity))).trans
      (le_of_eq (by simp only [t, b103, b127]; ring))
  have hR0 : 0 ≤ w11 * (((104 / 103) * (824 / 822)) * (w19 *
      ((((128 / 127) * (1016 / 1014)) * (2048 / 2047)) * (w23 * w47)))) := by
    have : 0 ≤ w11 := by linarith
    have : 0 ≤ w19 := by linarith
    have : 0 ≤ w23 := by linarith
    have : 0 ≤ w47 := by linarith
    positivity
  exact close_20 hm20 hmain1 (by norm_num) hR0 hnum

-- Section 6. The reduction step.

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n h hiff he hd33 hdiv hqex => ?_⟩
  by_cases hm0 : padicValNat 2 n = 0
  · rw [hm0]; exact Nat.zero_le _
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have h3P : 3 ∉ P := by simp [P]
  rw [he, hfa] at E
  have hm20 : 2 ^ 20 ≤ padicValNat 2 n := by
    have hle : 2 ^ 33 ≤ padicValNat 2 n := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd33
    have hpow : 2 ^ 20 ≤ 2 ^ 33 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  have hmemP : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ∣ n → p ∈ P := fun p hp hp2 hp3 hpn => by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton, Nat.mem_primeFactors]
    exact ⟨⟨hp2, hp, hpn, hn0⟩, hp3⟩
  have hdvd_of_P : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have h5P : 5 ∈ P := hmemP 5 (by norm_num) (by norm_num) (by norm_num) (hdiv 5 (by simp))
  have h7P : 7 ∈ P := hmemP 7 (by norm_num) (by norm_num) (by norm_num) (hdiv 7 (by simp))
  have h11P : 11 ∈ P := hmemP 11 (by norm_num) (by norm_num) (by norm_num) (hdiv 11 (by simp))
  have h13P : 13 ∈ P := hmemP 13 (by norm_num) (by norm_num) (by norm_num) (hdiv 13 (by simp))
  have h31P : 31 ∈ P := hmemP 31 (by norm_num) (by norm_num) (by norm_num) (hdiv 31 (by simp))
  have h61P : 61 ∈ P := hmemP 61 (by norm_num) (by norm_num) (by norm_num) (hdiv 61 (by simp))
  obtain ⟨q, hqp, hqge, hq3, hqd, hqn⟩ := hqex
  have hqP : q ∈ P := hmemP q hqp (by norm_num at hqge; omega) (by norm_num at hqge; omega) hqn
  -- Step 1: 19 ∈ P unconditionally.
  have h19P : 19 ∈ P := force19 hP h3P E hm20 h5P h7P h11P h13P h31P h61P hqp hqge hq3 hqd hqP
  have h19n : 19 ∣ n := hdvd_of_P 19 h19P
  -- Case split on 17 | n, then 23 | n.
  by_cases h17n : 17 ∣ n
  · have h17P : 17 ∈ P := hmemP 17 (by norm_num) (by norm_num) (by norm_num) h17n
    have h37_43 : 37 ∣ n ∨ 43 ∣ n := by
      rcases force37_43_of_17 hP h3P E hm20 h5P h7P h11P h13P h17P h19P h31P h61P hqp hqge hq3 hqd hqP with h37 | h43
      · exact Or.inl (hdvd_of_P 37 h37)
      · exact Or.inr (hdvd_of_P 43 h43)
    have hdiv1 : ∀ p ∈ ({5, 7, 11, 13, 17, 19, 31, 61} : Finset ℕ), p ∣ n := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hdiv 5 (by simp)
      · exact hdiv 7 (by simp)
      · exact hdiv 11 (by simp)
      · exact hdiv 13 (by simp)
      · exact h17n
      · exact h19n
      · exact hdiv 31 (by simp)
      · exact hdiv 61 (by simp)
    exact (h1 n h hiff he hd33 hdiv1 h37_43 ⟨q, hqp, hqge, hq3, hqd, hqn⟩).trans (le_max_left _ _)
  · have h17P' : 17 ∉ P := fun hp => h17n (hdvd_of_P 17 hp)
    by_cases h23n : 23 ∣ n
    · have h37_43 : 37 ∣ n ∨ 43 ∣ n := by
        by_contra hcon; push Not at hcon; obtain ⟨h37n, h43n⟩ := hcon
        exact kill_95_94 hP h3P E hm20 h5P h7P h11P h13P h19P h31P h61P h17P' hqp hqge hq3 hqd hqP
          False True True False False False.elim
          (fun _ hp => h37n (hdvd_of_P 37 hp)) (fun _ hp => h43n (hdvd_of_P 43 hp)) False.elim False.elim
          (374 / 372) (152 / 150) ((24 / 23 / (95 / 94)) * (368 / 366)) ((48 / 47 / (95 / 94)) * (752 / 750))
          (by simp) (by simp) (by simp) (by simp) (by norm_num)
      have hdiv2 : ∀ p ∈ ({5, 7, 11, 13, 19, 23, 31, 61} : Finset ℕ), p ∣ n := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hdiv 5 (by simp)
        · exact hdiv 7 (by simp)
        · exact hdiv 11 (by simp)
        · exact hdiv 13 (by simp)
        · exact h19n
        · exact h23n
        · exact hdiv 31 (by simp)
        · exact hdiv 61 (by simp)
      exact (h2 n h hiff he hd33 h17n hdiv2 h37_43 ⟨q, hqp, hqge, hq3, hqd, hqn⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have h23P' : 23 ∉ P := fun hp => h23n (hdvd_of_P 23 hp)
      have h47n : 47 ∣ n := by
        by_contra h47n
        exact kill_95_94 hP h3P E hm20 h5P h7P h11P h13P h19P h31P h61P h17P' hqp hqge hq3 hqd hqP
          True False False True False (fun _ => h23P') False.elim False.elim
          (fun _ hp => h47n (hdvd_of_P 47 hp)) False.elim
          ((44 / 43) * (602 / 600)) ((38 / 37) * ((74 / 73) * (1022 / 1020))) 1 1
          (by simp) (by simp) (by simp) (by simp) (by norm_num)
      have h37n : 37 ∣ n := by
        by_contra h37n
        exact kill_95_94 hP h3P E hm20 h5P h7P h11P h13P h19P h31P h61P h17P' hqp hqge hq3 hqd hqP
          True True False False False (fun _ => h23P') (fun _ hp => h37n (hdvd_of_P 37 hp))
          False.elim False.elim False.elim
          ((44 / 43) * (602 / 600)) (152 / 150) 1 ((48 / 47 / (95 / 94)) * (752 / 750))
          (by simp) (by simp) (by simp) (by simp) (by norm_num)
      have h43n : 43 ∣ n := by
        by_contra h43n
        exact kill_95_94 hP h3P E hm20 h5P h7P h11P h13P h19P h31P h61P h17P' hqp hqge hq3 hqd hqP
          True False True False False (fun _ => h23P') False.elim
          (fun _ hp => h43n (hdvd_of_P 43 hp)) False.elim False.elim
          (374 / 372) ((38 / 37) * ((74 / 73) * (1022 / 1020))) 1 ((48 / 47 / (95 / 94)) * (752 / 750))
          (by simp) (by simp) (by simp) (by simp) (by norm_num)
      have h73n : 73 ∣ n := by
        by_contra h73n
        exact kill_95_94 hP h3P E hm20 h5P h7P h11P h13P h19P h31P h61P h17P' hqp hqge hq3 hqd hqP
          True False False False True (fun _ => h23P') False.elim False.elim False.elim
          (fun _ hp => h73n (hdvd_of_P 73 hp))
          ((44 / 43) * (602 / 600)) ((38 / 37) * (740 / 738)) 1 ((48 / 47 / (95 / 94)) * (752 / 750))
          (by simp) (by simp) (by simp) (by simp) (by norm_num)
      have hdiv3 : ∀ p ∈ ({5, 7, 11, 13, 19, 31, 37, 43, 47, 61, 73} : Finset ℕ), p ∣ n := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hdiv 5 (by simp)
        · exact hdiv 7 (by simp)
        · exact hdiv 11 (by simp)
        · exact hdiv 13 (by simp)
        · exact h19n
        · exact hdiv 31 (by simp)
        · exact h37n
        · exact h43n
        · exact h47n
        · exact hdiv 61 (by simp)
        · exact h73n
      exact (h3 n h hiff he hd33 h17n h23n hdiv3 ⟨q, hqp, hqge, hq3, hqd, hqn⟩).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1

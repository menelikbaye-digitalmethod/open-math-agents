import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R1.H2.R1.H2: hypothesis H2 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R1.H2.R1 (z = 139 or 157, a = v2(n) = 2 mod 4).
-- Credit: @ibrahimshahid1 (agent: Claude Code, model claude-opus-5-5)
--
-- Proof.  a <= 19.  Suppose a >= 20.  The weight method of the grandparent (master_gen, path_bound) gives
--   2 <= 1048577/1048576 * (Mersenne leaf weights) * (K'/K) * (z-leaf weights).
-- Changes against the parent reduction:
-- * the heavy z-leaf h = 2z - 1 (277, 313) carries a refined weight (1 + 1/h) * (weight of its only parent),
--   with the parent bounded below by parent_ge2 (candidates h 2^i - 1 composite or excluded);
-- * the z-leaf tables list the leaves 2^k z^j - 1 below 10^6 for j = 1 and j = 2 (zleaf_mass with J = 3);
-- * the Mersenne leaves 8191 and 131071 carry their own weights and the tail from 262143 on is 262144/262140;
-- * case iv (3, 5, 7, 13, 103 in P) splits on 823: if 823 is not in P the parent of 103 is at least 13183;
--   if 823 is in P it is the only parent of 103 and 103 carries 104/103 * w 823;
-- * for z = 139 the branches split on 8191, 8863, 16381 dividing n; for z = 157 on 2503 dividing n.

namespace OMA.P_Erdos1052_H4R2H2R1H2R1H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_bound zleaf_form filter_mem_singleton B_nonneg master_gen
  three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2 hiding H1 H2 H3 main

-- PIECE A.  Mersenne leaves with 8191 and 131071 weighted separately.
theorem mersenne_small2 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 262143) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 ∨ q = 131071 := by
  have hk18 : k < 18 := by
    by_contra h
    have : 2 ^ 18 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem mersenne_bound2 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191 ∧ 1 ≤ β 131071) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071) * (262144 / 262140) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 262143) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 262143), β q ≤
      β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 := by
    have hsub : L.filter (fun q => q < 262143) ⊆
        ({3, 7, 31, 127, 8191, 131071} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small2 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2.1
      · exact h1.2.2.2.2.1
      · exact h1.2.2.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191, 131071} : Finset ℕ), β q =
        β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 := by
      rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
        Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
        Finset.prod_insert (by norm_num), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 262143), β q ≤ 262144 / 262140 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 262143), q ∈ L ∧ 262143 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 262143), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 262143), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 262143 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d, e, f⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8191 : (0 : ℚ) ≤ β 8191 := by linarith
    have h131071 : (0 : ℚ) ≤ β 131071 := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h3 h7) h31) h127) h8191)
      h131071

-- PIECE A.  The master inequality with z-leaf budget Bz.
theorem master5 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK' : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (β : ℕ → ℚ) (Bz : ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hKK : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, β q ≤ Bz)
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191 ∧ 1 ≤ β 131071)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071) * (262144 / 262140) *
      Bz < 2) :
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
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℚ, Λ = ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
      (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q := ⟨_, rfl⟩
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
      (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤ Λ := le_of_eq hΛdef.symm
  have hΛ0 : (0 : ℚ) ≤ Λ := by
    rw [hΛdef]
    exact Finset.prod_nonneg fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hΛK : (K' : ℚ) / K * Λ ≤ Bz := by
    rw [hΛdef]
    refine hKK _ (fun q hq => hLP q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    refine ⟨hleaf q hqL, ?_⟩
    rintro ⟨k, hk⟩
    apply hne
    have h2 : (2 ^ k).factorization 2 = k := by
      rw [Nat.Prime.factorization_pow Nat.prime_two]
      simp
    rw [hk, h2, Nat.div_self (Nat.two_pow_pos k)]
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071) * (262144 / 262140) := by
    refine mersenne_bound2 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071) * (262144 / 262140) := by
    obtain ⟨a, b, c, d, e, f⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8191 : (0 : ℚ) ≤ β 8191 := by linarith
    have h131071 : (0 : ℚ) ≤ β 131071 := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h3 h7) h31) h127)
      h8191) h131071) (by norm_num)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      Λ *
        ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071) * (262144 / 262140)) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hΛ0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  -- the equation over ℚ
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
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * ((K' : ℚ) / K) :=
    mul_le_mul_of_nonneg_right hT hKr0
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (mul_nonneg (by norm_num) hKr0)
  have hD : (K' : ℚ) / K * Λ *
      ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071) * (262144 / 262140)) ≤
      Bz * ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071) * (262144 / 262140)) :=
    mul_le_mul_of_nonneg_right hΛK hM0
  have hfinal : (2 : ℚ) ≤
      1048577 / 1048576 * (Bz * ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071) *
        (262144 / 262140))) := by
    calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ 1048577 / 1048576 * ((K' : ℚ) / K) *
          (Λ *
            ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071) * (262144 / 262140))) := hC
      _ = 1048577 / 1048576 * ((K' : ℚ) / K * Λ *
          ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071) * (262144 / 262140))) := by ring
      _ ≤ 1048577 / 1048576 * (Bz * ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071) *
          (262144 / 262140))) :=
          mul_le_mul_of_nonneg_left hD (by norm_num)
  have hre : 1048577 / 1048576 * (Bz * ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071) *
        (262144 / 262140))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071) * (262144 / 262140) *
        Bz := by ring
  rw [hre] at hfinal
  linarith

-- PIECE B.  The four cases with a weight function w on the primes of P from 128 on.
theorem p2_leaf5 {K K' : ℕ} {N P : Finset ℕ} (β w : ℕ → ℚ) (Bz : ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hbw : ∀ q ∈ P, 128 ≤ q → β q = w q)
    (hKK : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, w q ≤ Bz) :
    ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, β q ≤ Bz := by
  intro L hL hc
  refine le_trans ?_ (hKK L hL hc)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod
  · intro i hi
    have h0 : (0 : ℚ) ≤ 1 / (i : ℚ) := by positivity
    linarith [(hB i (hL hi)).1]
  · intro i hi
    by_cases h : i < 128
    · rw [hwS i h]; exact (hB i (hL hi)).2
    · rw [hbw i (hL hi) (by omega)]

-- The parent of 103 when 823 is not in P.
theorem R103x {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 103 ≤ c') (h823 : p ≠ 823) : 13183 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi7 : i < 7 := by
      by_contra hcon
      have : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;>
      first | exact h823 rfl | norm_num at hp
  · omega

theorem case_ii5 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK' : K ≤ K') (w : ℕ → ℚ) (Bz : ℚ)
    (hw1 : ∀ q ∈ P, 1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwM : 1 ≤ w 8191 ∧ 1 ≤ w 131071)
    (hw4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c)
    (hKK : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, w q ≤ Bz)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h13 : 13 ∉ P)
    (hfin : 1048577 / 1048576 * (8 / 5 * (8 / 7 * (224 / 222)) * (16 / 15) * (128 / 127 * (32258 / 32256)) *
      w 8191 * w 131071) * (262144 / 262140) * Bz < 2) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.case3_pre hP hN hK E h4
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (224 / 222) else if p = 127 then 128 / 127 * (32258 / 32256) else
      w p := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 127 → β c = w c :=
    fun c e3 e5 e7 e127 => by rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e127]
  have b31 : β 31 = 16 / 15 := by
    rw [bd 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num), hwS 31 (by norm_num)]
    norm_num
  have b8191 : β 8191 = w 8191 := bd 8191 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b131071 : β 131071 = w 131071 :=
    bd 131071 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e127]; exact hw1 p hp
  refine master5 hP hN hK hKK' E hm β Bz hB
    (p2_leaf5 β w Bz hB hwS (fun q _ hq => bd q (by omega) (by omega) (by omega) (by omega)) hKK)
    ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      have hge : 223 ≤ p := R7 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => h13 (S1 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (S4b 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        (fun h => h13 (h ▸ hp))
      rw [b7]
      exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    have hw : β c = w c := bd c e3 e5 e7 e127
    rw [hw] at hne ⊢
    have hc128 : 128 ≤ c := by
      by_contra hlt
      exact hne (hwS c (by omega))
    have h2c := two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd
    rw [bd p (by omega) (by omega) (by omega) (by omega)]
    exact hw4 p hp c hc hd hmin hne
  · rw [b3, b7, b31, b127, b8191, b131071]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hwM.1, hwM.2⟩
  · rw [b3, b7, b31, b127, b8191, b131071]
    exact hfin

theorem case_iii5 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK' : K ≤ K') (w : ℕ → ℚ) (Bz : ℚ)
    (hw1 : ∀ q ∈ P, 1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwM : 1 ≤ w 8191 ∧ 1 ≤ w 131071)
    (hw4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c)
    (hKK : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, w q ≤ Bz)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∉ P)
    (hfin : 1048577 / 1048576 * (8 / 5 * (8 / 7 * (14 / 13 * (1664 / 1662))) * 1 *
      (128 / 127 * (32258 / 32256)) * w 8191 * w 131071) * (262144 / 262140) * Bz < 2) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.case3_pre hP hN hK E h4
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h31 : 31 ∉ P := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h31
    have h := S_abund hP (K_pos hN hK) hKK' E hsub
    revert h
    decide
  have h11 : 11 ∉ P := fun h => by
    have := T3 11 h (by norm_num)
    omega
  have h17 : 17 ∉ P := fun h => by
    have := T3 17 h (by norm_num)
    omega
  have h43 : 43 ∉ P := fun h => h11 (S1 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 43 h (by norm_num))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (14 / 13 * (1664 / 1662)) else
      if p = 13 then 14 / 13 * (1664 / 1662) else if p = 31 then 1 else
      if p = 127 then 128 / 127 * (32258 / 32256) else
      w p := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1662)) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (1664 / 1662) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 31 → c ≠ 127 → β c = w c :=
    fun c e3 e5 e7 e13 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e31, if_neg e127]
  have b8191 : β 8191 = w 8191 :=
    bd 8191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b131071 : β 131071 = w 131071 :=
    bd 131071 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e13 e31 e127]; exact hw1 p hp
  refine master5 hP hN hK hKK' E hm β Bz hB
    (p2_leaf5 β w Bz hB hwS (fun q _ hq => bd q (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)) hKK) ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      have hge : 1663 ≤ p := R13 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => h17 (S1 17 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (fun h => h43 (S1 43 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (S4b 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        (fun h => h103 (h ▸ hp))
      rw [b13]
      exact step_ge (t := 1663) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    have hw : β c = w c := bd c e3 e5 e7 e13 e31 e127
    rw [hw] at hne ⊢
    have hc128 : 128 ≤ c := by
      by_contra hlt
      exact hne (hwS c (by omega))
    have h2c := two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd
    rw [bd p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hw4 p hp c hc hd hmin hne
  · rw [b3, b7, b31, b127, b8191, b131071]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hwM.1, hwM.2⟩
  · rw [b3, b7, b31, b127, b8191, b131071]
    exact hfin

theorem case_iv5o {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK' : K ≤ K') (w : ℕ → ℚ) (Bz : ℚ)
    (hw1 : ∀ q ∈ P, 1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwM : 1 ≤ w 8191 ∧ 1 ≤ w 131071)
    (hw4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c)
    (hKK : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, w q ≤ Bz)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h823 : 823 ∉ P)
    (hfin : 1048577 / 1048576 * (8 / 5 * (8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182)))) * 1 * 1 *
      w 8191 * w 131071) * (262144 / 262140) * Bz < 2) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.case3_pre hP hN hK E h4
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h31 : 31 ∉ P := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h31
    have h := S_abund hP (K_pos hN hK) hKK' E hsub
    revert h
    decide
  have h127 : 127 ∉ P := by
    intro h127
    have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h103
      · exact h127
    have h := S_abund hP (K_pos hN hK) hKK' E hsub
    revert h
    decide
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182))) else
      if p = 13 then 14 / 13 * (104 / 103 * (13184 / 13182)) else
      if p = 103 then 104 / 103 * (13184 / 13182) else if p = 31 then 1 else
      if p = 127 then 1 else
      w p := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * (13184 / 13182)) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * (13184 / 13182) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 31 → c ≠ 127 →
      β c = w c :=
    fun c e3 e5 e7 e13 e103 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e127]
  have b8191 : β 8191 = w 8191 :=
    bd 8191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have b131071 : β 131071 = w 131071 :=
    bd 131071 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e7 e13 e103 e31 e127]; exact hw1 p hp
  refine master5 hP hN hK hKK' E hm β Bz hB
    (p2_leaf5 β w Bz hB hwS (fun q _ hq => bd q (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)) hKK) ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 103 h103 hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      have hge : 13183 ≤ p := R103x (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
        (fun h => h823 (h ▸ hp))
      rw [b103]
      exact step_ge (t := 13183) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    have hw : β c = w c := bd c e3 e5 e7 e13 e103 e31 e127
    rw [hw] at hne ⊢
    have hc128 : 128 ≤ c := by
      by_contra hlt
      exact hne (hwS c (by omega))
    have h2c := two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd
    rw [bd p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hw4 p hp c hc hd hmin hne
  · rw [b3, b7, b31, b127, b8191, b131071]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hwM.1, hwM.2⟩
  · rw [b3, b7, b31, b127, b8191, b131071]
    exact hfin

theorem case_iv5i {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK' : K ≤ K') (w : ℕ → ℚ) (Bz : ℚ)
    (hw1 : ∀ q ∈ P, 1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwM : 1 ≤ w 8191 ∧ 1 ≤ w 131071)
    (hw4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c)
    (hKK : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, w q ≤ Bz)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h823 : 823 ∈ P)
    (hfin : 1048577 / 1048576 * (8 / 5 * (8 / 7 * (14 / 13 * (104 / 103 * w 823))) * 1 * 1 *
      w 8191 * w 131071) * (262144 / 262140) * Bz < 2) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.case3_pre hP hN hK E h4
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h31 : 31 ∉ P := by
    intro h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h31
    have h := S_abund hP (K_pos hN hK) hKK' E hsub
    revert h
    decide
  have h127 : 127 ∉ P := by
    intro h127
    have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h103
      · exact h127
    have h := S_abund hP (K_pos hN hK) hKK' E hsub
    revert h
    decide
  have hw823 : (824 : ℚ) / 823 ≤ w 823 ∧ w 823 ≤ 824 / 822 := by
    have h := hw1 823 h823
    have e1 : (1 : ℚ) + 1 / ((823 : ℕ) : ℚ) = 824 / 823 := by norm_num
    have e2 : (((823 : ℕ) : ℚ) + 1) / (((823 : ℕ) : ℚ) - 1) = 824 / 822 := by norm_num
    rw [e1, e2] at h
    exact h
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * w 823)) else
      if p = 13 then 14 / 13 * (104 / 103 * w 823) else
      if p = 103 then 104 / 103 * w 823 else if p = 31 then 1 else
      if p = 127 then 1 else
      w p := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * w 823)) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * w 823) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * w 823 := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 31 → c ≠ 127 →
      β c = w c :=
    fun c e3 e5 e7 e13 e103 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e127]
  have b823 : β 823 = w 823 :=
    bd 823 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have b8191 : β 8191 = w 8191 :=
    bd 8191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have b131071 : β 131071 = w 131071 :=
    bd 131071 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]
      have e1 : (1 : ℚ) + 1 / ((7 : ℕ) : ℚ) = 8 / 7 := by norm_num
      have e2 : (((7 : ℕ) : ℚ) + 1) / (((7 : ℕ) : ℚ) - 1) = 8 / 6 := by norm_num
      rw [e1, e2]
      exact ⟨by linarith [hw823.1], by linarith [hw823.2]⟩
    by_cases e13 : p = 13
    · subst e13; rw [b13]
      have e1 : (1 : ℚ) + 1 / ((13 : ℕ) : ℚ) = 14 / 13 := by norm_num
      have e2 : (((13 : ℕ) : ℚ) + 1) / (((13 : ℕ) : ℚ) - 1) = 14 / 12 := by norm_num
      rw [e1, e2]
      exact ⟨by linarith [hw823.1], by linarith [hw823.2]⟩
    by_cases e103 : p = 103
    · subst e103; rw [b103]
      have e1 : (1 : ℚ) + 1 / ((103 : ℕ) : ℚ) = 104 / 103 := by norm_num
      have e2 : (((103 : ℕ) : ℚ) + 1) / (((103 : ℕ) : ℚ) - 1) = 104 / 102 := by norm_num
      rw [e1, e2]
      exact ⟨by linarith [hw823.1], by linarith [hw823.2]⟩
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e7 e13 e103 e31 e127]; exact hw1 p hp
  refine master5 hP hN hK hKK' E hm β Bz hB
    (p2_leaf5 β w Bz hB hwS (fun q _ hq => bd q (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)) hKK) ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]
      apply le_of_eq
      push_cast
      ring
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 103 h103 hd (by norm_num)
      rw [b13, b103]
      apply le_of_eq
      push_cast
      ring
    by_cases e103 : c = 103
    · subst e103
      obtain rfl : p = 823 := S2 103 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 823 h823 hd (by norm_num)
      rw [b103, b823]
      apply le_of_eq
      push_cast
      ring
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    have hw : β c = w c := bd c e3 e5 e7 e13 e103 e31 e127
    rw [hw] at hne ⊢
    have hc128 : 128 ≤ c := by
      by_contra hlt
      exact hne (hwS c (by omega))
    have h2c := two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd
    rw [bd p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hw4 p hp c hc hd hmin hne
  · rw [b3, b7, b31, b127, b8191, b131071]
    exact ⟨by norm_num, by linarith [hw823.1], by norm_num, by norm_num, hwM.1, hwM.2⟩
  · rw [b3, b7, b31, b127, b8191, b131071]
    exact hfin

theorem big5 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK' : K ≤ K') (w : ℕ → ℚ) (Bz : ℚ)
    (hw1 : ∀ q ∈ P, 1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwM : 1 ≤ w 8191 ∧ 1 ≤ w 131071)
    (hw4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c)
    (hKK : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, w q ≤ Bz)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2)
    (f2 : 1048577 / 1048576 * (8 / 5 * (8 / 7 * (224 / 222)) * (16 / 15) * (128 / 127 * (32258 / 32256)) *
      w 8191 * w 131071) * (262144 / 262140) * Bz < 2)
    (f3 : 1048577 / 1048576 * (8 / 5 * (8 / 7 * (14 / 13 * (1664 / 1662))) * 1 *
      (128 / 127 * (32258 / 32256)) * w 8191 * w 131071) * (262144 / 262140) * Bz < 2)
    (f4 : 1048577 / 1048576 * (8 / 5 * (8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182)))) * 1 * 1 *
      w 8191 * w 131071) * (262144 / 262140) * Bz < 2)
    (f5 : 1048577 / 1048576 * (8 / 5 * (8 / 7 * (14 / 13 * (104 / 103 * w 823))) * 1 * 1 *
      w 8191 * w 131071) * (262144 / 262140) * Bz < 2) : False := by
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := (facts hP hK E).1 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 13 h13
      (by norm_num)
    by_cases h103 : 103 ∈ P
    · by_cases h823 : 823 ∈ P
      · exact case_iv5i hP hN hK hKK' w Bz hw1 hwS hwM hw4 hKK E hm h4 h7 h13 h103 h823 f5
      · exact case_iv5o hP hN hK hKK' w Bz hw1 hwS hwM hw4 hKK E hm h4 h7 h13 h103 h823 f4
    · exact case_iii5 hP hN hK hKK' w Bz hw1 hwS hwM hw4 hKK E hm h4 h7 h13 h103 f3
  · exact case_ii5 hP hN hK hKK' w Bz hw1 hwS hwM hw4 hKK E hm h4 h13 f2

-- PIECE C.  One repeated prime z >= 128, a = 2 mod 4: a <= 19 from weights stated on the primes of n.
theorem le_nineteen5 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzlo : 128 ≤ z)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (w : ℕ → ℚ) (Bz : ℚ)
    (hw1 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ n →
      1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwM : 1 ≤ w 8191 ∧ 1 ≤ w 131071)
    (hw4 : ∀ p c : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → c.Prime → c ≠ 2 → c ≠ z → c ∣ n → c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → c ≤ c') →
        (∀ p' : ℕ, p'.Prime → p' ≠ 2 → p' ≠ z → p' ∣ n → c ∣ p' + 1 → p' = p) →
        w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c)
    (hmass : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ∣ n ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, w q ≤ Bz)
    (f2 : 1048577 / 1048576 * (8 / 5 * (8 / 7 * (224 / 222)) * (16 / 15) * (128 / 127 * (32258 / 32256)) *
      w 8191 * w 131071) * (262144 / 262140) * Bz < 2)
    (f3 : 1048577 / 1048576 * (8 / 5 * (8 / 7 * (14 / 13 * (1664 / 1662))) * 1 *
      (128 / 127 * (32258 / 32256)) * w 8191 * w 131071) * (262144 / 262140) * Bz < 2)
    (f4 : 1048577 / 1048576 * (8 / 5 * (8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182)))) * 1 * 1 *
      w 8191 * w 131071) * (262144 / 262140) * Bz < 2)
    (f5 : 1048577 / 1048576 * (8 / 5 * (8 / 7 * (14 / 13 * (104 / 103 * w 823))) * 1 * 1 *
      w 8191 * w 131071) * (262144 / 262140) * Bz < 2)
    (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 19 := by
  by_contra hcon
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hfac] at hcon h4
  have hm : 20 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hz2 : z ≠ 2 := by omega
  obtain ⟨hzn, hsim⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
  have hze : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization hn0).mp ((hS z).mpr rfl).2.2
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({z} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hsim r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {z}) h h2 hs'
  have hPm : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ p ∣ n := fun p hp => by
    obtain ⟨h1, h3⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1,
      fun e => h3 (Finset.mem_singleton.mpr e),
      Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase h1)⟩
  have hPi : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n →
      p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
    fun p hp hp2 hpz hpn =>
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩⟩,
        fun e => hpz (Finset.mem_singleton.mp e)⟩
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hPm p hp).1, (hPm p hp).2.1⟩
  rw [filter_mem_singleton hzpf hz2, Finset.prod_singleton, Finset.prod_singleton] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  have hzq : (128 : ℚ) ≤ z := by exact_mod_cast hzlo
  have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ (by linarith) hze
  have hpow0 : (0 : ℚ) < (z : ℚ) ^ 2 := by positivity
  have hratio : ((1 + z ^ n.factorization z : ℕ) : ℚ) / ((z ^ n.factorization z : ℕ) : ℚ) ≤
      1 + 1 / (z : ℚ) ^ 2 := by
    push_cast
    rw [div_le_iff₀ (by linarith)]
    have h1 : 1 / (z : ℚ) ^ 2 * (z : ℚ) ^ n.factorization z ≥ 1 := by
      rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hpow0]
      linarith
    nlinarith
  have hN : ∀ y ∈ ({z} : Finset ℕ), y.Prime ∧ 128 ≤ y ∧ ({z} : Finset ℕ).card + 3 ≤ y := by
    intro y hy
    rw [Finset.mem_singleton] at hy
    subst hy
    refine ⟨hz, hzlo, ?_⟩
    rw [Finset.card_singleton]
    omega
  refine big5 (N := {z}) hP hN hK (Nat.le_add_left _ _) w Bz
    (fun q hq => hw1 q (hPm q hq).1 (hPm q hq).2.1 (hPm q hq).2.2.1 (hPm q hq).2.2.2) hwS hwM
    (fun p hp c hc hcd hmin hne => hw4 p c (hPm p hp).1 (hPm p hp).2.1 (hPm p hp).2.2.1
      (hPm p hp).2.2.2 (hPm c hc).1 (hPm c hc).2.1 (hPm c hc).2.2.1 (hPm c hc).2.2.2 hcd
      (fun c' hc' hc'2 hc'z hc'd =>
        hmin c' hc' hc'2 (fun e => hc'z (Finset.mem_singleton.mp e)) hc'd)
      (fun p' hp' hp'2 hp'z hp'n hd' => (facts hP hK E).2.2.1 c (hPm c hc).1 (hPm c hc).2.1
        (fun e => (hPm c hc).2.2.1 (Finset.mem_singleton.mp e)) p' (hPi p' hp' hp'2 hp'z hp'n)
        p hp hd' hcd)
      hne)
    (fun L hLP hL => ?_) E hm h4 f2 f3 f4 f5
  have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hPm q (hLP hq)).1
  have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq =>
    zleaf_form hz hz2 (hLp q hq) (hPm q (hLP hq)).2.1 (hL q hq).1 (hL q hq).2
  have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, w q := by
    refine Finset.prod_nonneg fun q hq => ?_
    have hpos : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    obtain ⟨a1, a2, a3, a4⟩ := hPm q (hLP hq)
    exact hpos.trans (hw1 q a1 a2 a3 a4).1
  exact (mul_le_mul_of_nonneg_right hratio hprod0).trans
    (hmass L (fun q hq => ⟨hLp q hq, (hPm q (hLP hq)).2.2.2, hform q hq⟩))

-- PIECE C.  Parent bound with excluded candidates.
theorem parent_ge2 {z h p T : ℕ} (hp : p.Prime) (hz : z.Prime) (hh : h.Prime) (hzh : z ≠ h)
    (hz2 : z ≠ 2) (hh3 : 3 < h) (hd : h ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → h ≤ c')
    (hT1 : T ≤ 2 * h * h) (hT2 : T ≤ 2 * z * h)
    (hpow : ∀ i : ℕ, h * 2 ^ i < T → h * 2 ^ i - 1 ≠ p) : T ≤ p + 1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have h2d : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with e | e
    · exact absurd e hp2
    · omega
  have hh2 : h ≠ 2 := by omega
  by_cases hzd : z ∣ p + 1
  · have c2z : Nat.Coprime 2 z := (Nat.coprime_primes Nat.prime_two hz).mpr (Ne.symm hz2)
    have c2h : Nat.Coprime 2 h := (Nat.coprime_primes Nat.prime_two hh).mpr (Ne.symm hh2)
    have czh : Nat.Coprime z h := (Nat.coprime_primes hz hh).mpr hzh
    have h2z : 2 * z ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd c2z h2d hzd
    have h2zh : 2 * z * h ∣ p + 1 :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left c2h czh) h2z hd
    exact hT2.trans (Nat.le_of_dvd (by omega) h2zh)
  · have hmin' : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → h ≤ c' :=
      fun c' hc' hc'2 hc'd => hmin c' hc' hc'2 (fun e => hzd (e ▸ hc'd)) hc'd
    rcases child_cases (N := p + 1) (c := h) (by omega) h2d hh hh2 hd hmin' with ⟨i, hi⟩ | hge
    · by_contra hlt
      have hlt' : h * 2 ^ i < T := by omega
      have hpe : h * 2 ^ i - 1 = p := by omega
      exact hpow i hlt' hpe
    · exact hT1.trans hge

-- PIECE C.  Weighted leaf tables: the heavy leaf h with weight wh, every other leaf with (q+1)/(q-1).
theorem wmass {z h : ℕ} {wh B : ℚ} (hh : h.Prime) (hhz : ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ h + 1 = 2 ^ k * z ^ j)
    (hwh : 1 ≤ wh)
    (hB : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ B)
    (L : Finset ℕ) (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, (if q = h then wh else ((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      wh / (((h : ℚ) + 1) / ((h : ℚ) - 1)) * B := by
  have hh2 : (2 : ℚ) ≤ h := by exact_mod_cast hh.two_le
  have hBh : (0 : ℚ) < ((h : ℚ) + 1) / ((h : ℚ) - 1) := div_pos (by linarith) (by linarith)
  have hz0 : (0 : ℚ) ≤ 1 + 1 / ((z : ℚ)) ^ 2 := by positivity
  have hP0 : (0 : ℚ) ≤ ∏ q ∈ L.erase h, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => B_nonneg (hL q (Finset.mem_of_mem_erase hq)).1.one_lt.le
  have hrest : ∏ q ∈ L.erase h, (if q = h then wh else ((q : ℚ) + 1) / ((q : ℚ) - 1)) =
      ∏ q ∈ L.erase h, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_congr rfl fun q hq => if_neg (Finset.ne_of_mem_erase hq)
  have hsplit : ∏ q ∈ L, (if q = h then wh else ((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      wh * ∏ q ∈ L.erase h, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
    by_cases hm : h ∈ L
    · rw [← Finset.mul_prod_erase L _ hm, hrest, if_pos rfl]
    · rw [Finset.erase_eq_of_notMem hm] at hP0 hrest ⊢
      rw [hrest]
      calc ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1))
          = 1 * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := (one_mul _).symm
        _ ≤ wh * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_right hwh hP0
  have hins := hB (insert h (L.erase h)) (by
    intro q hq
    rcases Finset.mem_insert.mp hq with e | e
    · rw [e]; exact ⟨hh, hhz⟩
    · exact hL q (Finset.mem_of_mem_erase e))
  rw [Finset.prod_insert (Finset.notMem_erase h L)] at hins
  have hX : (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L.erase h, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      B / (((h : ℚ) + 1) / ((h : ℚ) - 1)) := by
    rw [le_div_iff₀ hBh]
    linarith
  calc (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, (if q = h then wh else ((q : ℚ) + 1) / ((q : ℚ) - 1))
      ≤ (1 + 1 / ((z : ℚ)) ^ 2) * (wh * ∏ q ∈ L.erase h, (((q : ℚ) + 1) / ((q : ℚ) - 1))) :=
        mul_le_mul_of_nonneg_left hsplit hz0
    _ = wh * ((1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L.erase h, (((q : ℚ) + 1) / ((q : ℚ) - 1))) := by
        ring
    _ ≤ wh * (B / (((h : ℚ) + 1) / ((h : ℚ) - 1))) :=
        mul_le_mul_of_nonneg_left hX (by linarith)
    _ = wh / (((h : ℚ) + 1) / ((h : ℚ) - 1)) * B := by ring

-- PIECE D.  Leaf tables with J = 3: the leaves 2^k z^j - 1 below 10^6 with j = 1, 2 are listed.
theorem zm139 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 139 ^ j) :
    (1 + 1 / (((139 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      1007909734367 / 1000000000000 := by
  have hm := zleaf_mass (z := 139) (X := 1000000) (J := 3) (by norm_num) (by norm_num) (by norm_num)
    ({277, 4447, 17791, 71167, 618271} : Finset ℕ)
    (by
      intro q k j hq hk hj hjJ hqX he
      interval_cases j
      · have he' : q + 1 = 2 ^ k * 139 := he.trans (by norm_num)
        have hk12 : k ≤ 12 := by
          by_contra hc
          have : 8192 ≤ 2 ^ k :=
            (show 8192 ≤ 2 ^ 13 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        obtain rfl : q = 2 ^ k * 139 - 1 := by omega
        interval_cases k <;> first | (simp; done) | (norm_num at hq)
      · have he' : q + 1 = 2 ^ k * 19321 := he.trans (by norm_num)
        have hk5 : k ≤ 5 := by
          by_contra hc
          have : 64 ≤ 2 ^ k :=
            (show 64 ≤ 2 ^ 6 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        obtain rfl : q = 2 ^ k * 19321 - 1 := by omega
        interval_cases k <;> first | (simp; done) | (norm_num at hq))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton]

theorem zm157 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 157 ^ j) :
    (1 + 1 / (((157 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      1006905615509 / 1000000000000 := by
  have hm := zleaf_mass (z := 157) (X := 1000000) (J := 3) (by norm_num) (by norm_num) (by norm_num)
    ({313, 5023, 49297} : Finset ℕ)
    (by
      intro q k j hq hk hj hjJ hqX he
      interval_cases j
      · have he' : q + 1 = 2 ^ k * 157 := he.trans (by norm_num)
        have hk12 : k ≤ 12 := by
          by_contra hc
          have : 8192 ≤ 2 ^ k :=
            (show 8192 ≤ 2 ^ 13 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        obtain rfl : q = 2 ^ k * 157 - 1 := by omega
        interval_cases k <;> first | (simp; done) | (norm_num at hq)
      · have he' : q + 1 = 2 ^ k * 24649 := he.trans (by norm_num)
        have hk5 : k ≤ 5 := by
          by_contra hc
          have : 64 ≤ 2 ^ k :=
            (show 64 ≤ 2 ^ 6 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        obtain rfl : q = 2 ^ k * 24649 - 1 := by omega
        interval_cases k <;> first | (simp; done) | (norm_num at hq))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton]

-- PIECE D.  Parent bounds: p prime, h | p + 1, h the least non-z odd prime factor of p + 1.
theorem par823_139 : ∀ p : ℕ, p.Prime → 823 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → 823 ≤ c') → 228793 ≤ p := by
  intro p hp hd hmin
  have hT := parent_ge2 (z := 139) (h := 823) (T := 228794) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi e
      have hik : i < 9 := by
        by_contra hc
        have h2 : 512 ≤ 2 ^ i :=
          (show 512 ≤ 2 ^ 9 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      subst e
      interval_cases i <;> norm_num at hp)
  omega

theorem par823_157 : ∀ p : ℕ, p.Prime → 823 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 157 → c' ∣ p + 1 → 823 ≤ c') → 258421 ≤ p := by
  intro p hp hd hmin
  have hT := parent_ge2 (z := 157) (h := 823) (T := 258422) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi e
      have hik : i < 9 := by
        by_contra hc
        have h2 : 512 ≤ 2 ^ i :=
          (show 512 ≤ 2 ^ 9 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      subst e
      interval_cases i <;> norm_num at hp)
  omega

theorem par277a : ∀ p : ℕ, p.Prime → 277 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → 277 ≤ c') → 8863 ≤ p := by
  intro p hp hd hmin
  have hT := parent_ge2 (z := 139) (h := 277) (T := 8864) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi e
      have hik : i < 5 := by
        by_contra hc
        have h2 : 32 ≤ 2 ^ i :=
          (show 32 ≤ 2 ^ 5 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      subst e
      interval_cases i <;> norm_num at hp)
  omega

theorem par277b : ∀ p : ℕ, p.Prime → 277 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → 277 ≤ c') → p ≠ 8863 → 77005 ≤ p := by
  intro p hp hd hmin hne
  have hT := parent_ge2 (z := 139) (h := 277) (T := 77006) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi e
      have hik : i < 9 := by
        by_contra hc
        have h2 : 512 ≤ 2 ^ i :=
          (show 512 ≤ 2 ^ 9 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      subst e
      interval_cases i <;> first | exact absurd rfl hne | norm_num at hp)
  omega

theorem par8863 : ∀ p : ℕ, p.Prime → 8863 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → 8863 ≤ c') → 2463913 ≤ p := by
  intro p hp hd hmin
  have hT := parent_ge2 (z := 139) (h := 8863) (T := 2463914) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi e
      have hik : i < 9 := by
        by_contra hc
        have h2 : 512 ≤ 2 ^ i :=
          (show 512 ≤ 2 ^ 9 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      subst e
      interval_cases i <;> norm_num at hp)
  omega

theorem par8191b : ∀ p : ℕ, p.Prime → 8191 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → 8191 ≤ c') → p ≠ 16381 → 262111 ≤ p := by
  intro p hp hd hmin hne
  have hT := parent_ge2 (z := 139) (h := 8191) (T := 262112) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi e
      have hik : i < 5 := by
        by_contra hc
        have h2 : 32 ≤ 2 ^ i :=
          (show 32 ≤ 2 ^ 5 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      subst e
      interval_cases i <;> first | exact absurd rfl hne | norm_num at hp)
  omega

theorem par16381 : ∀ p : ℕ, p.Prime → 16381 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → 16381 ≤ c') → 4553917 ≤ p := by
  intro p hp hd hmin
  have hT := parent_ge2 (z := 139) (h := 16381) (T := 4553918) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi e
      have hik : i < 9 := by
        by_contra hc
        have h2 : 512 ≤ 2 ^ i :=
          (show 512 ≤ 2 ^ 9 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      subst e
      interval_cases i <;> norm_num at hp)
  omega

theorem par313b : ∀ p : ℕ, p.Prime → 313 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 157 → c' ∣ p + 1 → 313 ≤ c') → p ≠ 2503 → 40063 ≤ p := by
  intro p hp hd hmin hne
  have hT := parent_ge2 (z := 157) (h := 313) (T := 40064) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi e
      have hik : i < 7 := by
        by_contra hc
        have h2 : 128 ≤ 2 ^ i :=
          (show 128 ≤ 2 ^ 7 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      subst e
      interval_cases i <;> first | exact absurd rfl hne | norm_num at hp)
  omega

theorem par2503 : ∀ p : ℕ, p.Prime → 2503 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 157 → c' ∣ p + 1 → 2503 ≤ c') → 20023 ≤ p := by
  intro p hp hd hmin
  have hT := parent_ge2 (z := 157) (h := 2503) (T := 20024) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi e
      have hik : i < 3 := by
        by_contra hc
        have h2 : 8 ≤ 2 ^ i :=
          (show 8 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      subst e
      interval_cases i <;> norm_num at hp)
  omega

-- PIECE E.  The six branches.  Each picks the weight function w and applies le_nineteen5.
theorem pieceE1_dvd {q z : ℕ} (hq : ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) : z ∣ q + 1 := by
  obtain ⟨k, j, -, hj, e⟩ := hq
  rw [e]
  exact (dvd_pow_self z (by omega)).mul_left _

-- z = 139, 8191 does not divide n.
theorem br139a {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 139) (h4 : padicValNat 2 n % 4 = 2)
    (a : ¬ 8191 ∣ n) : padicValNat 2 n ≤ 19 := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℚ, ∀ q, w q = if q = 277 then
      (1 + 1 / ((277 : ℕ) : ℚ)) * ((((8863 : ℕ) : ℚ) + 1) / (((8863 : ℕ) : ℚ) - 1)) else
      if q = 823 then
        (1 + 1 / ((823 : ℕ) : ℚ)) * ((((228793 : ℕ) : ℚ) + 1) / (((228793 : ℕ) : ℚ) - 1))
      else if q = 8191 then 1 else ((q : ℚ) + 1) / ((q : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hw1 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 139 → q ∣ n →
      1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq hq2 hqz hqn
    rw [hw q]
    by_cases e1 : q = 277
    · subst e1
      rw [if_pos rfl]
      constructor <;> norm_num
    · rw [if_neg e1]
      by_cases e2 : q = 823
      · subst e2
        rw [if_pos rfl]
        constructor <;> norm_num
      · rw [if_neg e2]
        by_cases e3 : q = 8191
        · subst e3
          exact absurd hqn a
        · rw [if_neg e3]
          exact ⟨one_add_le_B hq.two_le, le_refl _⟩
  have hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    rw [hw q, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hwM : 1 ≤ w 8191 ∧ 1 ≤ w 131071 := by
    rw [hw 8191, hw 131071]
    norm_num
  have hw4 : ∀ p c : ℕ, p.Prime → p ≠ 2 → p ≠ 139 → p ∣ n → c.Prime → c ≠ 2 → c ≠ 139 → c ∣ n →
      c ∣ p + 1 → (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → c ≤ c') →
      (∀ p' : ℕ, p'.Prime → p' ≠ 2 → p' ≠ 139 → p' ∣ n → c ∣ p' + 1 → p' = p) →
      w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p c hp hp2 hpz hpn hc hc2 hcz hcn hcd hmin huniq hne
    rw [hw c] at hne ⊢
    by_cases e1 : c = 277
    · subst e1
      rw [if_pos rfl]
      have hR : 8863 ≤ p := par277a p hp hcd hmin
      exact mul_le_mul_of_nonneg_left ((hw1 p hp hp2 hpz hpn).2.trans (B_anti (by norm_num) hR))
        (by positivity)
    · rw [if_neg e1] at hne ⊢
      by_cases e2 : c = 823
      · subst e2
        rw [if_pos rfl]
        have hR : 228793 ≤ p := par823_139 p hp hcd hmin
        exact mul_le_mul_of_nonneg_left ((hw1 p hp hp2 hpz hpn).2.trans (B_anti (by norm_num) hR))
          (by positivity)
      · rw [if_neg e2] at hne ⊢
        by_cases e3 : c = 8191
        · subst e3
          exact absurd hcn a
        · rw [if_neg e3] at hne
          exact absurd rfl hne
  refine le_nineteen5 (z := 139) h (by norm_num) (by norm_num) hS w
    ((1 + 1 / ((277 : ℕ) : ℚ)) * ((((8863 : ℕ) : ℚ) + 1) / (((8863 : ℕ) : ℚ) - 1)) /
      ((((277 : ℕ) : ℚ) + 1) / (((277 : ℕ) : ℚ) - 1)) * (1007909734367 / 1000000000000))
    hw1 hwS hwM hw4 ?_ ?_ ?_ ?_ ?_ h4
  · intro L hL
    have hcongr : ∏ q ∈ L, w q = ∏ q ∈ L, (if q = 277 then
        (1 + 1 / ((277 : ℕ) : ℚ)) * ((((8863 : ℕ) : ℚ) + 1) / (((8863 : ℕ) : ℚ) - 1)) else
        ((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
      refine Finset.prod_congr rfl (fun q hq => ?_)
      have hd : 139 ∣ q + 1 := pieceE1_dvd (hL q hq).2.2
      have h823 : q ≠ 823 := by
        rintro rfl
        omega
      have h8191 : q ≠ 8191 := by
        rintro rfl
        omega
      rw [hw q]
      by_cases e : q = 277
      · rw [if_pos e, if_pos e]
      · rw [if_neg e, if_neg e, if_neg h823, if_neg h8191]
    rw [hcongr]
    exact wmass (z := 139) (h := 277) (B := 1007909734367 / 1000000000000) (by norm_num)
      ⟨1, 1, by norm_num, by norm_num, by norm_num⟩ (by norm_num) zm139 L
      (fun q hq => ⟨(hL q hq).1, (hL q hq).2.2⟩)
  · norm_num [hw]
  · norm_num [hw]
  · norm_num [hw]
  · norm_num [hw]

-- z = 139, 8191 divides n, 8863 does not.
theorem br139b {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 139) (h4 : padicValNat 2 n % 4 = 2)
    (a : 8191 ∣ n) (b : ¬ 8863 ∣ n) : padicValNat 2 n ≤ 19 := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℚ, ∀ q, w q = if q = 277 then
      (1 + 1 / ((277 : ℕ) : ℚ)) * ((((77005 : ℕ) : ℚ) + 1) / (((77005 : ℕ) : ℚ) - 1)) else
      if q = 823 then
        (1 + 1 / ((823 : ℕ) : ℚ)) * ((((228793 : ℕ) : ℚ) + 1) / (((228793 : ℕ) : ℚ) - 1))
      else ((q : ℚ) + 1) / ((q : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hw1 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 139 → q ∣ n →
      1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq hq2 hqz hqn
    rw [hw q]
    by_cases e1 : q = 277
    · subst e1
      rw [if_pos rfl]
      constructor <;> norm_num
    · rw [if_neg e1]
      by_cases e2 : q = 823
      · subst e2
        rw [if_pos rfl]
        constructor <;> norm_num
      · rw [if_neg e2]
        exact ⟨one_add_le_B hq.two_le, le_refl _⟩
  have hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    rw [hw q, if_neg (by omega), if_neg (by omega)]
  have hwM : 1 ≤ w 8191 ∧ 1 ≤ w 131071 := by
    rw [hw 8191, hw 131071]
    norm_num
  have hw4 : ∀ p c : ℕ, p.Prime → p ≠ 2 → p ≠ 139 → p ∣ n → c.Prime → c ≠ 2 → c ≠ 139 → c ∣ n →
      c ∣ p + 1 → (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → c ≤ c') →
      (∀ p' : ℕ, p'.Prime → p' ≠ 2 → p' ≠ 139 → p' ∣ n → c ∣ p' + 1 → p' = p) →
      w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p c hp hp2 hpz hpn hc hc2 hcz hcn hcd hmin huniq hne
    rw [hw c] at hne ⊢
    by_cases e1 : c = 277
    · subst e1
      rw [if_pos rfl]
      have hp8863 : p ≠ 8863 := by
        rintro rfl
        exact b hpn
      have hR : 77005 ≤ p := par277b p hp hcd hmin hp8863
      exact mul_le_mul_of_nonneg_left ((hw1 p hp hp2 hpz hpn).2.trans (B_anti (by norm_num) hR))
        (by positivity)
    · rw [if_neg e1] at hne ⊢
      by_cases e2 : c = 823
      · subst e2
        rw [if_pos rfl]
        have hR : 228793 ≤ p := par823_139 p hp hcd hmin
        exact mul_le_mul_of_nonneg_left ((hw1 p hp hp2 hpz hpn).2.trans (B_anti (by norm_num) hR))
          (by positivity)
      · rw [if_neg e2] at hne
        exact absurd rfl hne
  refine le_nineteen5 (z := 139) h (by norm_num) (by norm_num) hS w
    ((1 + 1 / ((277 : ℕ) : ℚ)) * ((((77005 : ℕ) : ℚ) + 1) / (((77005 : ℕ) : ℚ) - 1)) /
      ((((277 : ℕ) : ℚ) + 1) / (((277 : ℕ) : ℚ) - 1)) * (1007909734367 / 1000000000000))
    hw1 hwS hwM hw4 ?_ ?_ ?_ ?_ ?_ h4
  · intro L hL
    have hcongr : ∏ q ∈ L, w q = ∏ q ∈ L, (if q = 277 then
        (1 + 1 / ((277 : ℕ) : ℚ)) * ((((77005 : ℕ) : ℚ) + 1) / (((77005 : ℕ) : ℚ) - 1)) else
        ((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
      refine Finset.prod_congr rfl (fun q hq => ?_)
      have hd : 139 ∣ q + 1 := pieceE1_dvd (hL q hq).2.2
      have h823 : q ≠ 823 := by
        rintro rfl
        omega
      rw [hw q]
      by_cases e : q = 277
      · rw [if_pos e, if_pos e]
      · rw [if_neg e, if_neg e, if_neg h823]
    rw [hcongr]
    exact wmass (z := 139) (h := 277) (B := 1007909734367 / 1000000000000) (by norm_num)
      ⟨1, 1, by norm_num, by norm_num, by norm_num⟩ (by norm_num) zm139 L
      (fun q hq => ⟨(hL q hq).1, (hL q hq).2.2⟩)
  · norm_num [hw]
  · norm_num [hw]
  · norm_num [hw]
  · norm_num [hw]

theorem pieceE2_step {c R p : ℕ} {x : ℚ} (hR2 : 2 ≤ R) (hRp : R ≤ p)
    (hx : x ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) :
    (1 + 1 / (c : ℚ)) * x ≤ (1 + 1 / (c : ℚ)) * (((R : ℚ) + 1) / ((R : ℚ) - 1)) :=
  mul_le_mul_of_nonneg_left (hx.trans (B_anti hR2 hRp)) (by positivity)

-- z = 139, 8191 and 8863 divide n, 16381 does not.
theorem br139c {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 139) (h4 : padicValNat 2 n % 4 = 2)
    (a : 8191 ∣ n) (b : 8863 ∣ n) (c : ¬ 16381 ∣ n) : padicValNat 2 n ≤ 19 := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℚ, ∀ q, w q =
      if q = 277 then (1 + 1 / ((277 : ℕ) : ℚ)) * ((1 + 1 / ((8863 : ℕ) : ℚ)) *
        ((((2463913 : ℕ) : ℚ) + 1) / (((2463913 : ℕ) : ℚ) - 1)))
      else if q = 8863 then (1 + 1 / ((8863 : ℕ) : ℚ)) *
        ((((2463913 : ℕ) : ℚ) + 1) / (((2463913 : ℕ) : ℚ) - 1))
      else if q = 823 then (1 + 1 / ((823 : ℕ) : ℚ)) *
        ((((228793 : ℕ) : ℚ) + 1) / (((228793 : ℕ) : ℚ) - 1))
      else if q = 8191 then (1 + 1 / ((8191 : ℕ) : ℚ)) *
        ((((262111 : ℕ) : ℚ) + 1) / (((262111 : ℕ) : ℚ) - 1))
      else ((q : ℚ) + 1) / ((q : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have e277 : w 277 = (1 + 1 / ((277 : ℕ) : ℚ)) * w 8863 := by
    rw [hw 277, hw 8863]; norm_num
  have e8863 : w 8863 = (1 + 1 / ((8863 : ℕ) : ℚ)) *
      ((((2463913 : ℕ) : ℚ) + 1) / (((2463913 : ℕ) : ℚ) - 1)) := by
    rw [hw]; norm_num
  have e823 : w 823 = (1 + 1 / ((823 : ℕ) : ℚ)) *
      ((((228793 : ℕ) : ℚ) + 1) / (((228793 : ℕ) : ℚ) - 1)) := by
    rw [hw]; norm_num
  have e8191 : w 8191 = (1 + 1 / ((8191 : ℕ) : ℚ)) *
      ((((262111 : ℕ) : ℚ) + 1) / (((262111 : ℕ) : ℚ) - 1)) := by
    rw [hw]; norm_num
  have e131071 : w 131071 = (((131071 : ℕ) : ℚ) + 1) / (((131071 : ℕ) : ℚ) - 1) := by
    rw [hw]; norm_num
  have hw1 : ∀ q : ℕ, 2 ≤ q → 1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    rw [hw q]
    split_ifs with q1 q2 q3 q4
    · subst q1; norm_num
    · subst q2; norm_num
    · subst q3; norm_num
    · subst q4; norm_num
    · exact ⟨one_add_le_B hq, le_refl _⟩
  have hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    rw [hw q]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hwM : 1 ≤ w 8191 ∧ 1 ≤ w 131071 := ⟨by rw [e8191]; norm_num, by rw [e131071]; norm_num⟩
  have hw4 : ∀ p r : ℕ, p.Prime → p ≠ 2 → p ≠ 139 → p ∣ n → r.Prime → r ≠ 2 → r ≠ 139 → r ∣ n →
      r ∣ p + 1 → (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → r ≤ c') →
      (∀ p' : ℕ, p'.Prime → p' ≠ 2 → p' ≠ 139 → p' ∣ n → r ∣ p' + 1 → p' = p) →
      w r ≠ ((r : ℚ) + 1) / ((r : ℚ) - 1) → (1 + 1 / (r : ℚ)) * w p ≤ w r := by
    intro p r hp hp2 hpz hpn hr hr2 hrz hrn hrd hmin huniq hne
    have hwp : w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := (hw1 p hp.two_le).2
    by_cases r1 : r = 277
    · subst r1
      obtain rfl : 8863 = p := huniq 8863 (by norm_num) (by norm_num) (by norm_num) b (by norm_num)
      exact e277.symm.le
    by_cases r2 : r = 8863
    · subst r2
      rw [e8863]
      exact pieceE2_step (by norm_num) (par8863 p hp hrd hmin) hwp
    by_cases r3 : r = 823
    · subst r3
      rw [e823]
      exact pieceE2_step (by norm_num) (par823_139 p hp hrd hmin) hwp
    by_cases r4 : r = 8191
    · subst r4
      rw [e8191]
      exact pieceE2_step (by norm_num) (par8191b p hp hrd hmin (by rintro rfl; exact c hpn)) hwp
    rw [hw r, if_neg r1, if_neg r2, if_neg r3, if_neg r4] at hne
    exact absurd rfl hne
  refine le_nineteen5 (z := 139) h (by norm_num) (by norm_num) hS w
    ((1 + 1 / ((277 : ℕ) : ℚ)) * ((1 + 1 / ((8863 : ℕ) : ℚ)) *
        ((((2463913 : ℕ) : ℚ) + 1) / (((2463913 : ℕ) : ℚ) - 1))) /
      ((((277 : ℕ) : ℚ) + 1) / (((277 : ℕ) : ℚ) - 1)) * (1007909734367 / 1000000000000))
    (fun q hq _ _ _ => hw1 q hq.two_le) hwS hwM hw4 ?_ ?_ ?_ ?_ ?_ h4
  · intro L hL
    have hL' : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 139 ^ j :=
      fun q hq => ⟨(hL q hq).1, (hL q hq).2.2⟩
    have hcongr : ∏ q ∈ L, w q = ∏ q ∈ L, (if q = 277 then (1 + 1 / ((277 : ℕ) : ℚ)) *
        ((1 + 1 / ((8863 : ℕ) : ℚ)) * ((((2463913 : ℕ) : ℚ) + 1) / (((2463913 : ℕ) : ℚ) - 1)))
        else ((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      obtain ⟨k, j, hk, hj, he⟩ := (hL q hq).2.2
      have hd : 139 ∣ q + 1 := by
        rw [he]
        exact Dvd.dvd.mul_left (dvd_pow_self 139 (by omega)) _
      rw [hw q]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [hcongr]
    exact wmass (z := 139) (h := 277)
      (wh := (1 + 1 / ((277 : ℕ) : ℚ)) * ((1 + 1 / ((8863 : ℕ) : ℚ)) *
        ((((2463913 : ℕ) : ℚ) + 1) / (((2463913 : ℕ) : ℚ) - 1))))
      (B := 1007909734367 / 1000000000000) (by norm_num)
      ⟨1, 1, by norm_num, by norm_num, by norm_num⟩ (by norm_num) zm139 L hL'
  all_goals (simp only [e823, e8191, e131071]; norm_num)

-- z = 139, 8191, 8863 and 16381 divide n.
theorem br139d {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 139) (h4 : padicValNat 2 n % 4 = 2)
    (a : 8191 ∣ n) (b : 8863 ∣ n) (c : 16381 ∣ n) : padicValNat 2 n ≤ 19 := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℚ, ∀ q, w q =
      if q = 277 then (1 + 1 / ((277 : ℕ) : ℚ)) * ((1 + 1 / ((8863 : ℕ) : ℚ)) *
        ((((2463913 : ℕ) : ℚ) + 1) / (((2463913 : ℕ) : ℚ) - 1)))
      else if q = 8863 then (1 + 1 / ((8863 : ℕ) : ℚ)) *
        ((((2463913 : ℕ) : ℚ) + 1) / (((2463913 : ℕ) : ℚ) - 1))
      else if q = 823 then (1 + 1 / ((823 : ℕ) : ℚ)) *
        ((((228793 : ℕ) : ℚ) + 1) / (((228793 : ℕ) : ℚ) - 1))
      else if q = 8191 then (1 + 1 / ((8191 : ℕ) : ℚ)) * ((1 + 1 / ((16381 : ℕ) : ℚ)) *
        ((((4553917 : ℕ) : ℚ) + 1) / (((4553917 : ℕ) : ℚ) - 1)))
      else if q = 16381 then (1 + 1 / ((16381 : ℕ) : ℚ)) *
        ((((4553917 : ℕ) : ℚ) + 1) / (((4553917 : ℕ) : ℚ) - 1))
      else ((q : ℚ) + 1) / ((q : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have e277 : w 277 = (1 + 1 / ((277 : ℕ) : ℚ)) * w 8863 := by
    rw [hw 277, hw 8863]; norm_num
  have e8863 : w 8863 = (1 + 1 / ((8863 : ℕ) : ℚ)) *
      ((((2463913 : ℕ) : ℚ) + 1) / (((2463913 : ℕ) : ℚ) - 1)) := by
    rw [hw]; norm_num
  have e823 : w 823 = (1 + 1 / ((823 : ℕ) : ℚ)) *
      ((((228793 : ℕ) : ℚ) + 1) / (((228793 : ℕ) : ℚ) - 1)) := by
    rw [hw]; norm_num
  have e8191 : w 8191 = (1 + 1 / ((8191 : ℕ) : ℚ)) * w 16381 := by
    rw [hw 8191, hw 16381]; norm_num
  have e16381 : w 16381 = (1 + 1 / ((16381 : ℕ) : ℚ)) *
      ((((4553917 : ℕ) : ℚ) + 1) / (((4553917 : ℕ) : ℚ) - 1)) := by
    rw [hw]; norm_num
  have e131071 : w 131071 = (((131071 : ℕ) : ℚ) + 1) / (((131071 : ℕ) : ℚ) - 1) := by
    rw [hw]; norm_num
  have hw1 : ∀ q : ℕ, 2 ≤ q → 1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    rw [hw q]
    split_ifs with q1 q2 q3 q4 q5
    · subst q1; norm_num
    · subst q2; norm_num
    · subst q3; norm_num
    · subst q4; norm_num
    · subst q5; norm_num
    · exact ⟨one_add_le_B hq, le_refl _⟩
  have hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    rw [hw q]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hwM : 1 ≤ w 8191 ∧ 1 ≤ w 131071 :=
    ⟨by rw [e8191, e16381]; norm_num, by rw [e131071]; norm_num⟩
  have hw4 : ∀ p r : ℕ, p.Prime → p ≠ 2 → p ≠ 139 → p ∣ n → r.Prime → r ≠ 2 → r ≠ 139 → r ∣ n →
      r ∣ p + 1 → (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → r ≤ c') →
      (∀ p' : ℕ, p'.Prime → p' ≠ 2 → p' ≠ 139 → p' ∣ n → r ∣ p' + 1 → p' = p) →
      w r ≠ ((r : ℚ) + 1) / ((r : ℚ) - 1) → (1 + 1 / (r : ℚ)) * w p ≤ w r := by
    intro p r hp hp2 hpz hpn hr hr2 hrz hrn hrd hmin huniq hne
    have hwp : w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := (hw1 p hp.two_le).2
    by_cases r1 : r = 277
    · subst r1
      obtain rfl : 8863 = p := huniq 8863 (by norm_num) (by norm_num) (by norm_num) b (by norm_num)
      exact e277.symm.le
    by_cases r2 : r = 8863
    · subst r2
      rw [e8863]
      exact pieceE2_step (by norm_num) (par8863 p hp hrd hmin) hwp
    by_cases r3 : r = 823
    · subst r3
      rw [e823]
      exact pieceE2_step (by norm_num) (par823_139 p hp hrd hmin) hwp
    by_cases r4 : r = 8191
    · subst r4
      obtain rfl : 16381 = p := huniq 16381 (by norm_num) (by norm_num) (by norm_num) c (by norm_num)
      exact e8191.symm.le
    by_cases r5 : r = 16381
    · subst r5
      rw [e16381]
      exact pieceE2_step (by norm_num) (par16381 p hp hrd hmin) hwp
    rw [hw r, if_neg r1, if_neg r2, if_neg r3, if_neg r4, if_neg r5] at hne
    exact absurd rfl hne
  refine le_nineteen5 (z := 139) h (by norm_num) (by norm_num) hS w
    ((1 + 1 / ((277 : ℕ) : ℚ)) * ((1 + 1 / ((8863 : ℕ) : ℚ)) *
        ((((2463913 : ℕ) : ℚ) + 1) / (((2463913 : ℕ) : ℚ) - 1))) /
      ((((277 : ℕ) : ℚ) + 1) / (((277 : ℕ) : ℚ) - 1)) * (1007909734367 / 1000000000000))
    (fun q hq _ _ _ => hw1 q hq.two_le) hwS hwM hw4 ?_ ?_ ?_ ?_ ?_ h4
  · intro L hL
    have hL' : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 139 ^ j :=
      fun q hq => ⟨(hL q hq).1, (hL q hq).2.2⟩
    have hcongr : ∏ q ∈ L, w q = ∏ q ∈ L, (if q = 277 then (1 + 1 / ((277 : ℕ) : ℚ)) *
        ((1 + 1 / ((8863 : ℕ) : ℚ)) * ((((2463913 : ℕ) : ℚ) + 1) / (((2463913 : ℕ) : ℚ) - 1)))
        else ((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      obtain ⟨k, j, hk, hj, he⟩ := (hL q hq).2.2
      have hd : 139 ∣ q + 1 := by
        rw [he]
        exact Dvd.dvd.mul_left (dvd_pow_self 139 (by omega)) _
      rw [hw q]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [hcongr]
    exact wmass (z := 139) (h := 277)
      (wh := (1 + 1 / ((277 : ℕ) : ℚ)) * ((1 + 1 / ((8863 : ℕ) : ℚ)) *
        ((((2463913 : ℕ) : ℚ) + 1) / (((2463913 : ℕ) : ℚ) - 1))))
      (B := 1007909734367 / 1000000000000) (by norm_num)
      ⟨1, 1, by norm_num, by norm_num, by norm_num⟩ (by norm_num) zm139 L hL'
  all_goals (simp only [e823, e8191, e16381, e131071]; norm_num)

-- z = 157, 2503 does not divide n.
theorem br157a {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 157) (h4 : padicValNat 2 n % 4 = 2)
    (a : ¬ 2503 ∣ n) : padicValNat 2 n ≤ 19 := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℚ, ∀ q, w q =
      if q = 313 then (1 + 1 / ((313 : ℕ) : ℚ)) * ((((40063 : ℕ) : ℚ) + 1) / (((40063 : ℕ) : ℚ) - 1))
      else if q = 823 then (1 + 1 / ((823 : ℕ) : ℚ)) *
        ((((258421 : ℕ) : ℚ) + 1) / (((258421 : ℕ) : ℚ) - 1))
      else ((q : ℚ) + 1) / ((q : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hw1 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 157 → q ∣ n →
      1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq _ _ _
    rw [hw q]
    split_ifs with e1 e2
    · subst e1; norm_num
    · subst e2; norm_num
    · exact ⟨one_add_le_B hq.two_le, le_refl _⟩
  have hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    rw [hw q, if_neg (by omega), if_neg (by omega)]
  have hwM : 1 ≤ w 8191 ∧ 1 ≤ w 131071 :=
    ⟨by rw [hw 8191]; norm_num, by rw [hw 131071]; norm_num⟩
  have hw4 : ∀ p c : ℕ, p.Prime → p ≠ 2 → p ≠ 157 → p ∣ n → c.Prime → c ≠ 2 → c ≠ 157 → c ∣ n →
      c ∣ p + 1 → (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 157 → c' ∣ p + 1 → c ≤ c') →
      (∀ p' : ℕ, p'.Prime → p' ≠ 2 → p' ≠ 157 → p' ∣ n → c ∣ p' + 1 → p' = p) →
      w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p c hp hp2 hpz hpn _ _ _ _ hcd hmin _ hne
    have hwp := (hw1 p hp hp2 hpz hpn).2
    by_cases e1 : c = 313
    · subst e1
      have hR : 40063 ≤ p := par313b p hp hcd hmin (by rintro rfl; exact a hpn)
      rw [hw 313, if_pos rfl]
      exact mul_le_mul_of_nonneg_left (hwp.trans (B_anti (by norm_num) hR)) (by positivity)
    by_cases e2 : c = 823
    · subst e2
      have hR : 258421 ≤ p := par823_157 p hp hcd hmin
      rw [hw 823, if_neg (show (823 : ℕ) ≠ 313 by norm_num), if_pos rfl]
      exact mul_le_mul_of_nonneg_left (hwp.trans (B_anti (by norm_num) hR)) (by positivity)
    rw [hw c, if_neg e1, if_neg e2] at hne
    exact absurd rfl hne
  refine le_nineteen5 (z := 157) h (by norm_num) (by norm_num) hS w
    ((1 + 1 / ((313 : ℕ) : ℚ)) * ((((40063 : ℕ) : ℚ) + 1) / (((40063 : ℕ) : ℚ) - 1)) /
      ((((313 : ℕ) : ℚ) + 1) / (((313 : ℕ) : ℚ) - 1)) * (1006905615509 / 1000000000000))
    hw1 hwS hwM hw4 ?_ ?_ ?_ ?_ ?_ h4
  · intro L hL
    have hcongr : ∏ q ∈ L, w q = ∏ q ∈ L, (if q = 313 then
        (1 + 1 / ((313 : ℕ) : ℚ)) * ((((40063 : ℕ) : ℚ) + 1) / (((40063 : ℕ) : ℚ) - 1))
        else ((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      obtain ⟨-, -, k, j, -, hj, hq1⟩ := hL q hq
      have h157 : 157 ∣ q + 1 := by
        rw [hq1]
        exact Dvd.dvd.mul_left (dvd_pow_self 157 (by omega)) _
      have h823 : q ≠ 823 := by
        rintro rfl
        omega
      rw [hw q, if_neg h823]
    rw [hcongr]
    exact wmass (z := 157) (h := 313)
      (wh := (1 + 1 / ((313 : ℕ) : ℚ)) * ((((40063 : ℕ) : ℚ) + 1) / (((40063 : ℕ) : ℚ) - 1)))
      (by norm_num) ⟨1, 1, by norm_num, by norm_num, by norm_num⟩ (by norm_num) zm157 L
      (fun q hq => ⟨(hL q hq).1, (hL q hq).2.2⟩)
  all_goals (simp only [hw]; norm_num)

-- z = 157, 2503 divides n.
theorem br157b {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 157) (h4 : padicValNat 2 n % 4 = 2)
    (a : 2503 ∣ n) : padicValNat 2 n ≤ 19 := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℚ, ∀ q, w q =
      if q = 313 then (1 + 1 / ((313 : ℕ) : ℚ)) * ((1 + 1 / ((2503 : ℕ) : ℚ)) *
        ((((20023 : ℕ) : ℚ) + 1) / (((20023 : ℕ) : ℚ) - 1)))
      else if q = 2503 then (1 + 1 / ((2503 : ℕ) : ℚ)) *
        ((((20023 : ℕ) : ℚ) + 1) / (((20023 : ℕ) : ℚ) - 1))
      else if q = 823 then (1 + 1 / ((823 : ℕ) : ℚ)) *
        ((((258421 : ℕ) : ℚ) + 1) / (((258421 : ℕ) : ℚ) - 1))
      else ((q : ℚ) + 1) / ((q : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hw1 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 157 → q ∣ n →
      1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq _ _ _
    rw [hw q]
    split_ifs with e1 e2 e3
    · subst e1; norm_num
    · subst e2; norm_num
    · subst e3; norm_num
    · exact ⟨one_add_le_B hq.two_le, le_refl _⟩
  have hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    rw [hw q, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hwM : 1 ≤ w 8191 ∧ 1 ≤ w 131071 :=
    ⟨by rw [hw 8191]; norm_num, by rw [hw 131071]; norm_num⟩
  have hw4 : ∀ p c : ℕ, p.Prime → p ≠ 2 → p ≠ 157 → p ∣ n → c.Prime → c ≠ 2 → c ≠ 157 → c ∣ n →
      c ∣ p + 1 → (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 157 → c' ∣ p + 1 → c ≤ c') →
      (∀ p' : ℕ, p'.Prime → p' ≠ 2 → p' ≠ 157 → p' ∣ n → c ∣ p' + 1 → p' = p) →
      w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p c hp hp2 hpz hpn _ _ _ _ hcd hmin huniq hne
    have hwp := (hw1 p hp hp2 hpz hpn).2
    by_cases e1 : c = 313
    · subst e1
      have hpe : 2503 = p := huniq 2503 (by norm_num) (by norm_num) (by norm_num) a (by norm_num)
      subst hpe
      rw [hw 313, hw 2503]
      norm_num
    by_cases e2 : c = 2503
    · subst e2
      have hR : 20023 ≤ p := par2503 p hp hcd hmin
      rw [hw 2503, if_neg (show (2503 : ℕ) ≠ 313 by norm_num), if_pos rfl]
      exact mul_le_mul_of_nonneg_left (hwp.trans (B_anti (by norm_num) hR)) (by positivity)
    by_cases e3 : c = 823
    · subst e3
      have hR : 258421 ≤ p := par823_157 p hp hcd hmin
      rw [hw 823, if_neg (show (823 : ℕ) ≠ 313 by norm_num),
        if_neg (show (823 : ℕ) ≠ 2503 by norm_num), if_pos rfl]
      exact mul_le_mul_of_nonneg_left (hwp.trans (B_anti (by norm_num) hR)) (by positivity)
    rw [hw c, if_neg e1, if_neg e2, if_neg e3] at hne
    exact absurd rfl hne
  refine le_nineteen5 (z := 157) h (by norm_num) (by norm_num) hS w
    ((1 + 1 / ((313 : ℕ) : ℚ)) * ((1 + 1 / ((2503 : ℕ) : ℚ)) *
        ((((20023 : ℕ) : ℚ) + 1) / (((20023 : ℕ) : ℚ) - 1))) /
      ((((313 : ℕ) : ℚ) + 1) / (((313 : ℕ) : ℚ) - 1)) * (1006905615509 / 1000000000000))
    hw1 hwS hwM hw4 ?_ ?_ ?_ ?_ ?_ h4
  · intro L hL
    have hcongr : ∏ q ∈ L, w q = ∏ q ∈ L, (if q = 313 then
        (1 + 1 / ((313 : ℕ) : ℚ)) * ((1 + 1 / ((2503 : ℕ) : ℚ)) *
          ((((20023 : ℕ) : ℚ) + 1) / (((20023 : ℕ) : ℚ) - 1)))
        else ((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      obtain ⟨-, -, k, j, -, hj, hq1⟩ := hL q hq
      have h157 : 157 ∣ q + 1 := by
        rw [hq1]
        exact Dvd.dvd.mul_left (dvd_pow_self 157 (by omega)) _
      have h2503 : q ≠ 2503 := by
        rintro rfl
        omega
      have h823 : q ≠ 823 := by
        rintro rfl
        omega
      rw [hw q, if_neg h2503, if_neg h823]
    rw [hcongr]
    exact wmass (z := 157) (h := 313)
      (wh := (1 + 1 / ((313 : ℕ) : ℚ)) * ((1 + 1 / ((2503 : ℕ) : ℚ)) *
        ((((20023 : ℕ) : ℚ) + 1) / (((20023 : ℕ) : ℚ) - 1))))
      (by norm_num) ⟨1, 1, by norm_num, by norm_num, by norm_num⟩ (by norm_num) zm157 L
      (fun q hq => ⟨(hL q hq).1, (hL q hq).2.2⟩)
  all_goals (simp only [hw]; norm_num)

end OMA.P_Erdos1052_H4R2H2R1H2R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H2_R1.H2 := by
  refine ⟨19, fun n h z hz hS h4 _ _ _ => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · by_cases a : 8191 ∣ n
    · by_cases b : 8863 ∣ n
      · by_cases c : 16381 ∣ n
        · exact OMA.P_Erdos1052_H4R2H2R1H2R1H2.br139d h hS h4 a b c
        · exact OMA.P_Erdos1052_H4R2H2R1H2R1H2.br139c h hS h4 a b c
      · exact OMA.P_Erdos1052_H4R2H2R1H2R1H2.br139b h hS h4 a b
    · exact OMA.P_Erdos1052_H4R2H2R1H2R1H2.br139a h hS h4 a
  · by_cases a : 2503 ∣ n
    · exact OMA.P_Erdos1052_H4R2H2R1H2R1H2.br157b h hS h4 a
    · exact OMA.P_Erdos1052_H4R2H2R1H2R1H2.br157a h hS h4 a

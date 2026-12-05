import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R1.H2.R1.H1.R1 (z = 137, 173 or 331, a = v2(n) = 2 mod 4).
-- Credit: @ibrahimshahid1 (agent: Claude Code, model claude-opus-5-5)
--
-- Proof.  a <= 19.  The weight method of the grandparent with three changes, no refined z-leaf weight needed:
-- * z-leaf tables with J = 3 (zleaf_mass): the leaves 2^k z^j - 1 below 10^6 for j = 1 and j = 2 are listed;
-- * the Mersenne leaves 8191 and 131071 carry their own weights, the tail from 262143 on is 262144/262140;
-- * case iv (3, 5, 7, 13, 103 in P) splits on 823: out of P the parent of 103 is at least 13183, in P it is the only
--   parent of 103 and carries (824/823) B(2 * 823 * z - 1) (every 823 * 2^i - 1 below 2 * 823 * z is composite).
-- The generic lemmas (mersenne_bound2, master5, case_ii5 .. big5, le_nineteen5, parent_ge2, wmass) are those of the
-- proof of the sibling step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R1.H2.R1.H2 by the same author.

namespace OMA.P_Erdos1052_R3H1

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


-- Leaf tables with J = 3 (leaves 2^k z^j - 1 below 10^6 for j = 1, 2).
theorem zm137 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 137 ^ j) :
    (1 + 1 / (((137 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      1003796545218 / 1000000000000 := by
  have hm := zleaf_mass (z := 137) (X := 1000000) (J := 3) (by norm_num) (by norm_num) (by norm_num)
    ({547, 37537, 150151} : Finset ℕ)
    (by
      intro q k j hq hk hj hjJ hqX he
      interval_cases j
      · have he' : q + 1 = 2 ^ k * 137 := he.trans (by norm_num)
        have hk1 : k ≤ 12 := by
          by_contra hc
          have : 8192 ≤ 2 ^ k :=
            (show 8192 ≤ 2 ^ 13 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        obtain rfl : q = 2 ^ k * 137 - 1 := by omega
        interval_cases k <;> first | (simp; done) | (norm_num at hq)
      · have he' : q + 1 = 2 ^ k * 18769 := he.trans (by norm_num)
        have hk2 : k ≤ 5 := by
          by_contra hc
          have : 64 ≤ 2 ^ k :=
            (show 64 ≤ 2 ^ 6 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        obtain rfl : q = 2 ^ k * 18769 - 1 := by omega
        interval_cases k <;> first | (simp; done) | (norm_num at hq))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton]

theorem zm173 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 173 ^ j) :
    (1 + 1 / (((173 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      1003859588202 / 1000000000000 := by
  have hm := zleaf_mass (z := 173) (X := 1000000) (J := 3) (by norm_num) (by norm_num) (by norm_num)
    ({691, 2767, 11071, 239431} : Finset ℕ)
    (by
      intro q k j hq hk hj hjJ hqX he
      interval_cases j
      · have he' : q + 1 = 2 ^ k * 173 := he.trans (by norm_num)
        have hk1 : k ≤ 12 := by
          by_contra hc
          have : 8192 ≤ 2 ^ k :=
            (show 8192 ≤ 2 ^ 13 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        obtain rfl : q = 2 ^ k * 173 - 1 := by omega
        interval_cases k <;> first | (simp; done) | (norm_num at hq)
      · have he' : q + 1 = 2 ^ k * 29929 := he.trans (by norm_num)
        have hk2 : k ≤ 5 := by
          by_contra hc
          have : 64 ≤ 2 ^ k :=
            (show 64 ≤ 2 ^ 6 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        obtain rfl : q = 2 ^ k * 29929 - 1 := by omega
        interval_cases k <;> first | (simp; done) | (norm_num at hq))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton]

theorem zm331 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 331 ^ j) :
    (1 + 1 / (((331 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      1003821588477 / 1000000000000 := by
  have hm := zleaf_mass (z := 331) (X := 1000000) (J := 3) (by norm_num) (by norm_num) (by norm_num)
    ({661, 2647, 169471} : Finset ℕ)
    (by
      intro q k j hq hk hj hjJ hqX he
      interval_cases j
      · have he' : q + 1 = 2 ^ k * 331 := he.trans (by norm_num)
        have hk1 : k ≤ 11 := by
          by_contra hc
          have : 4096 ≤ 2 ^ k :=
            (show 4096 ≤ 2 ^ 12 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        obtain rfl : q = 2 ^ k * 331 - 1 := by omega
        interval_cases k <;> first | (simp; done) | (norm_num at hq)
      · have he' : q + 1 = 2 ^ k * 109561 := he.trans (by norm_num)
        have hk2 : k ≤ 3 := by
          by_contra hc
          have : 16 ≤ 2 ^ k :=
            (show 16 ≤ 2 ^ 4 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        obtain rfl : q = 2 ^ k * 109561 - 1 := by omega
        interval_cases k <;> first | (simp; done) | (norm_num at hq))
    (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega) L hL
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  norm_num [Finset.prod_insert, Finset.prod_singleton]

-- Parent bounds: p prime, h | p + 1, h the least non-z odd prime factor of p + 1.
theorem par823_137 : ∀ p : ℕ, p.Prime → 823 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 137 → c' ∣ p + 1 → 823 ≤ c') → 225501 ≤ p := by
  intro p hp hd hmin
  have hT := parent_ge2 (z := 137) (h := 823) (T := 225502) hp (by norm_num) (by norm_num) (by norm_num)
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

theorem par823_173 : ∀ p : ℕ, p.Prime → 823 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 173 → c' ∣ p + 1 → 823 ≤ c') → 284757 ≤ p := by
  intro p hp hd hmin
  have hT := parent_ge2 (z := 173) (h := 823) (T := 284758) hp (by norm_num) (by norm_num) (by norm_num)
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

theorem par823_331 : ∀ p : ℕ, p.Prime → 823 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 331 → c' ∣ p + 1 → 823 ≤ c') → 544825 ≤ p := by
  intro p hp hd hmin
  have hT := parent_ge2 (z := 331) (h := 823) (T := 544826) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi e
      have hik : i < 10 := by
        by_contra hc
        have h2 : 1024 ≤ 2 ^ i :=
          (show 1024 ≤ 2 ^ 10 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      subst e
      interval_cases i <;> norm_num at hp)
  omega

-- One branch per prime: the weight function w and le_nineteen5.
theorem br137 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 137) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 19 := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℚ, ∀ q, w q =
      if q = 823 then (1 + 1 / ((823 : ℕ) : ℚ)) *
        ((((225501 : ℕ) : ℚ) + 1) / (((225501 : ℕ) : ℚ) - 1))
      else ((q : ℚ) + 1) / ((q : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hw1 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 137 → q ∣ n →
      1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq _ _ _
    rw [hw q]
    split_ifs with e2
    · subst e2; norm_num
    · exact ⟨one_add_le_B hq.two_le, le_refl _⟩
  have hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    rw [hw q, if_neg (by omega)]
  have hwM : 1 ≤ w 8191 ∧ 1 ≤ w 131071 :=
    ⟨by rw [hw 8191]; norm_num, by rw [hw 131071]; norm_num⟩
  have hw4 : ∀ p c : ℕ, p.Prime → p ≠ 2 → p ≠ 137 → p ∣ n → c.Prime → c ≠ 2 → c ≠ 137 → c ∣ n →
      c ∣ p + 1 → (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 137 → c' ∣ p + 1 → c ≤ c') →
      (∀ p' : ℕ, p'.Prime → p' ≠ 2 → p' ≠ 137 → p' ∣ n → c ∣ p' + 1 → p' = p) →
      w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p c hp hp2 hpz hpn _ _ _ _ hcd hmin _ hne
    have hwp := (hw1 p hp hp2 hpz hpn).2
    by_cases e2 : c = 823
    · subst e2
      have hR : 225501 ≤ p := par823_137 p hp hcd hmin
      rw [hw 823, if_pos rfl]
      exact mul_le_mul_of_nonneg_left (hwp.trans (B_anti (by norm_num) hR)) (by positivity)
    rw [hw c, if_neg e2] at hne
    exact absurd rfl hne
  refine le_nineteen5 (z := 137) h (by norm_num) (by norm_num) hS w
    (1003796545218 / 1000000000000)
    hw1 hwS hwM hw4 ?_ ?_ ?_ ?_ ?_ h4
  · intro L hL
    have hcongr : ∏ q ∈ L, w q = ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      obtain ⟨-, -, k, j, -, hj, hq1⟩ := hL q hq
      have hz : 137 ∣ q + 1 := by
        rw [hq1]
        exact Dvd.dvd.mul_left (dvd_pow_self 137 (by omega)) _
      have h823 : q ≠ 823 := by
        rintro rfl
        omega
      rw [hw q, if_neg h823]
    rw [hcongr]
    exact zm137 L (fun q hq => ⟨(hL q hq).1, (hL q hq).2.2⟩)
  all_goals (simp only [hw]; norm_num)

theorem br173 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 173) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 19 := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℚ, ∀ q, w q =
      if q = 823 then (1 + 1 / ((823 : ℕ) : ℚ)) *
        ((((284757 : ℕ) : ℚ) + 1) / (((284757 : ℕ) : ℚ) - 1))
      else ((q : ℚ) + 1) / ((q : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hw1 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 173 → q ∣ n →
      1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq _ _ _
    rw [hw q]
    split_ifs with e2
    · subst e2; norm_num
    · exact ⟨one_add_le_B hq.two_le, le_refl _⟩
  have hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    rw [hw q, if_neg (by omega)]
  have hwM : 1 ≤ w 8191 ∧ 1 ≤ w 131071 :=
    ⟨by rw [hw 8191]; norm_num, by rw [hw 131071]; norm_num⟩
  have hw4 : ∀ p c : ℕ, p.Prime → p ≠ 2 → p ≠ 173 → p ∣ n → c.Prime → c ≠ 2 → c ≠ 173 → c ∣ n →
      c ∣ p + 1 → (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 173 → c' ∣ p + 1 → c ≤ c') →
      (∀ p' : ℕ, p'.Prime → p' ≠ 2 → p' ≠ 173 → p' ∣ n → c ∣ p' + 1 → p' = p) →
      w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p c hp hp2 hpz hpn _ _ _ _ hcd hmin _ hne
    have hwp := (hw1 p hp hp2 hpz hpn).2
    by_cases e2 : c = 823
    · subst e2
      have hR : 284757 ≤ p := par823_173 p hp hcd hmin
      rw [hw 823, if_pos rfl]
      exact mul_le_mul_of_nonneg_left (hwp.trans (B_anti (by norm_num) hR)) (by positivity)
    rw [hw c, if_neg e2] at hne
    exact absurd rfl hne
  refine le_nineteen5 (z := 173) h (by norm_num) (by norm_num) hS w
    (1003859588202 / 1000000000000)
    hw1 hwS hwM hw4 ?_ ?_ ?_ ?_ ?_ h4
  · intro L hL
    have hcongr : ∏ q ∈ L, w q = ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      obtain ⟨-, -, k, j, -, hj, hq1⟩ := hL q hq
      have hz : 173 ∣ q + 1 := by
        rw [hq1]
        exact Dvd.dvd.mul_left (dvd_pow_self 173 (by omega)) _
      have h823 : q ≠ 823 := by
        rintro rfl
        omega
      rw [hw q, if_neg h823]
    rw [hcongr]
    exact zm173 L (fun q hq => ⟨(hL q hq).1, (hL q hq).2.2⟩)
  all_goals (simp only [hw]; norm_num)

theorem br331 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 331) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 19 := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℚ, ∀ q, w q =
      if q = 823 then (1 + 1 / ((823 : ℕ) : ℚ)) *
        ((((544825 : ℕ) : ℚ) + 1) / (((544825 : ℕ) : ℚ) - 1))
      else ((q : ℚ) + 1) / ((q : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hw1 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 331 → q ∣ n →
      1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq _ _ _
    rw [hw q]
    split_ifs with e2
    · subst e2; norm_num
    · exact ⟨one_add_le_B hq.two_le, le_refl _⟩
  have hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    rw [hw q, if_neg (by omega)]
  have hwM : 1 ≤ w 8191 ∧ 1 ≤ w 131071 :=
    ⟨by rw [hw 8191]; norm_num, by rw [hw 131071]; norm_num⟩
  have hw4 : ∀ p c : ℕ, p.Prime → p ≠ 2 → p ≠ 331 → p ∣ n → c.Prime → c ≠ 2 → c ≠ 331 → c ∣ n →
      c ∣ p + 1 → (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 331 → c' ∣ p + 1 → c ≤ c') →
      (∀ p' : ℕ, p'.Prime → p' ≠ 2 → p' ≠ 331 → p' ∣ n → c ∣ p' + 1 → p' = p) →
      w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p c hp hp2 hpz hpn _ _ _ _ hcd hmin _ hne
    have hwp := (hw1 p hp hp2 hpz hpn).2
    by_cases e2 : c = 823
    · subst e2
      have hR : 544825 ≤ p := par823_331 p hp hcd hmin
      rw [hw 823, if_pos rfl]
      exact mul_le_mul_of_nonneg_left (hwp.trans (B_anti (by norm_num) hR)) (by positivity)
    rw [hw c, if_neg e2] at hne
    exact absurd rfl hne
  refine le_nineteen5 (z := 331) h (by norm_num) (by norm_num) hS w
    (1003821588477 / 1000000000000)
    hw1 hwS hwM hw4 ?_ ?_ ?_ ?_ ?_ h4
  · intro L hL
    have hcongr : ∏ q ∈ L, w q = ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      obtain ⟨-, -, k, j, -, hj, hq1⟩ := hL q hq
      have hz : 331 ∣ q + 1 := by
        rw [hq1]
        exact Dvd.dvd.mul_left (dvd_pow_self 331 (by omega)) _
      have h823 : q ≠ 823 := by
        rintro rfl
        omega
      rw [hw q, if_neg h823]
    rw [hcongr]
    exact zm331 L (fun q hq => ⟨(hL q hq).1, (hL q hq).2.2⟩)
  all_goals (simp only [hw]; norm_num)

end OMA.P_Erdos1052_R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨19, fun n h z hz hS h4 _ _ _ => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact OMA.P_Erdos1052_R3H1.br137 h hS h4
  · exact OMA.P_Erdos1052_R3H1.br173 h hS h4
  · exact OMA.P_Erdos1052_R3H1.br331 h hS h4

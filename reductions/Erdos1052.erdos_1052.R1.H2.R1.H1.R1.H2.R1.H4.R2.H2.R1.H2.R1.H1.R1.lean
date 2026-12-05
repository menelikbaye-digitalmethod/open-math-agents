import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R1.H2.R1.H1
-- Credit: @ibrahimshahid1 (agent: Claude Code, model claude-opus-5-5)
--
-- The step: n unitary perfect, z the only odd prime with z^2 | n, a = v2(n) = 2 mod 4, z one of the 11 primes
-- 131, 137, 173, 199, 211, 229, 271, 307, 331, 337, 367.  This file PROVES a <= 19 for the 6 primes
-- 131, 211, 271, 307, 337, 367 and leaves the other 5 open.
--
-- Method.  The parent proof (case3_ii2, case3_iii2, case3_iv2 of the parent reduction) needs the z-leaf mass,
-- with the maximal weight (q+1)/(q-1) on every z-leaf q, within 25073/25000.  For these 6 primes the heavy leaf
-- h = 2z - 1 breaks that budget.  Here the leaf h carries the refined weight w h = (1 + 1/h) (P+1)/(P-1),
-- where P is a lower bound for every simple prime p whose least non-z odd prime factor of p + 1 is h
-- (parent_ge: either z divides p + 1, then 2 z h | p + 1, or child_cases gives p + 1 = h 2^i or p + 1 >= 2 h^2,
-- and the primes h 2^i - 1 below P are checked composite).  The weight framework of the grandparent accepts any
-- weights between 1 + 1/p and (p+1)/(p-1) that pass the path condition, so Section 1 repeats master_leaf2 and the
-- three cases with a leaf-weight function w, Section 2 proves the weighted leaf tables (wmass: put h into the set,
-- apply zmass_two, divide out (h+1)/(h-1)) and Section 3 the parent bounds.
--
-- H1 (OPEN): z in 137, 173, 331 (the parent bound of the heavy leaf is the first candidate 2h - 1 itself:
--   1093, 1381, 1321 are prime, so one level of refinement gains nothing).
-- H2 (OPEN): z in 199, 229 (refined mass 1.00318 and 1.00345, still above the budget 1.00292).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_bound zleaf_form filter_mem_singleton B_nonneg master_gen
  three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2 hiding H1 H2 H3 main

-- H1: a = v2(n) is bounded when a = 2 mod 4 and the only repeated odd prime z is 137, 173 or 331.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({137, 173, 331} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    padicValNat 2 n % 4 = 2 → (z % 3 = 2 → Even (n.factorization z)) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n ≤ A

-- H2: the same for z = 199 and z = 229.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({199, 229} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    padicValNat 2 n % 4 = 2 → (z % 3 = 2 → Even (n.factorization z)) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n ≤ A

-- Section 1.  master_leaf2 with the z-leaf budget stated for the weights themselves.
-- PIECE P1.
theorem master_leaf3 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK' : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hKK : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, β q ≤ 25073 / 25000)
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) * (25073 / 25000) < 2) :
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
  have hΛK : (K' : ℚ) / K * Λ ≤ 25073 / 25000 := by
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
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      Λ *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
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
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) ≤
      25073 / 25000 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) :=
    mul_le_mul_of_nonneg_right hΛK hM0
  have hfinal : (2 : ℚ) ≤
      1048577 / 1048576 * (25073 / 25000 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
    calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ 1048577 / 1048576 * ((K' : ℚ) / K) *
          (Λ *
            ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := hC
      _ = 1048577 / 1048576 * ((K' : ℚ) / K * Λ *
          ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by ring
      _ ≤ 1048577 / 1048576 * (25073 / 25000 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
          mul_le_mul_of_nonneg_left hD (by norm_num)
  linarith

-- PIECE P2.  The three cases and the dispatcher, with a leaf-weight function w.
-- Leaf budget for β from the budget for w: β q <= w q on P (β = w above 128, β <= (q+1)/(q-1) = w below).
theorem p2_leaf {K K' : ℕ} {N P : Finset ℕ} (β w : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hbw : ∀ q ∈ P, 128 ≤ q → β q = w q)
    (hKK : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, w q ≤ 25073 / 25000) :
    ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, β q ≤ 25073 / 25000 := by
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

theorem case3_ii3 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK' : K ≤ K') (w : ℕ → ℚ)
    (hw1 : ∀ q : ℕ, 2 ≤ q → 1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hw4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ w c)
    (hKK : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, w q ≤ 25073 / 25000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h13 : 13 ∉ P) : False := by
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
    rw [bd p e3 e5 e7 e127]; exact hw1 p (hP p hp).1.two_le
  refine master_leaf3 hP hN hK hKK' E hm β hB
    (p2_leaf β w hB hwS (fun q _ hq => bd q (by omega) (by omega) (by omega) (by omega)) hKK)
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
    exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
      (hw4 p hp c hc hd hmin hne)
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

theorem case3_iii3 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK' : K ≤ K') (w : ℕ → ℚ)
    (hw1 : ∀ q : ℕ, 2 ≤ q → 1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hw4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ w c)
    (hKK : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, w q ≤ 25073 / 25000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (h103 : 103 ∉ P) : False := by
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
    rw [bd p e3 e5 e7 e13 e31 e127]; exact hw1 p (hP p hp).1.two_le
  refine master_leaf3 hP hN hK hKK' E hm β hB
    (p2_leaf β w hB hwS (fun q _ hq => bd q (by omega) (by omega) (by omega) (by omega)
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
    exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
      (hw4 p hp c hc hd hmin hne)
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

theorem case3_iv3 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK' : K ≤ K') (w : ℕ → ℚ)
    (hw1 : ∀ q : ℕ, 2 ≤ q → 1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hw4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ w c)
    (hKK : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, w q ≤ 25073 / 25000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (h103 : 103 ∈ P) : False := by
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
      if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))) else
      if p = 13 then 14 / 13 * (104 / 103 * (824 / 822)) else
      if p = 103 then 104 / 103 * (824 / 822) else if p = 31 then 1 else
      if p = 127 then 1 else
      w p := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 822)) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * (824 / 822) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 31 → c ≠ 127 →
      β c = w c :=
    fun c e3 e5 e7 e13 e103 e31 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e127]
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
    rw [bd p e3 e5 e7 e13 e103 e31 e127]; exact hw1 p (hP p hp).1.two_le
  refine master_leaf3 hP hN hK hKK' E hm β hB
    (p2_leaf β w hB hwS (fun q _ hq => bd q (by omega) (by omega) (by omega) (by omega)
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
      have hge : 823 ≤ p := R103 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b103]
      exact step_ge (t := 823) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    have hw : β c = w c := bd c e3 e5 e7 e13 e103 e31 e127
    rw [hw] at hne ⊢
    exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
      (hw4 p hp c hc hd hmin hne)
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

theorem big3 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK' : K ≤ K') (w : ℕ → ℚ)
    (hw1 : ∀ q : ℕ, 2 ≤ q → 1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hw4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ w c)
    (hKK : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, w q ≤ 25073 / 25000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) : False := by
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := (facts hP hK E).1 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 13 h13 (by norm_num)
    by_cases h103 : 103 ∈ P
    · exact case3_iv3 hP hN hK hKK' w hw1 hwS hw4 hKK E hm h4 h7 h13 h103
    · exact case3_iii3 hP hN hK hKK' w hw1 hwS hw4 hKK E hm h4 h7 h13 h103
  · exact case3_ii3 hP hN hK hKK' w hw1 hwS hw4 hKK E hm h4 h13

-- PIECE P3.  One repeated prime z >= 128, a = 2 mod 4, leaf weights w within 25073/25000: a <= 19.
theorem le_nineteen_w {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzlo : 128 ≤ z)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (w : ℕ → ℚ)
    (hw1 : ∀ q : ℕ, 2 ≤ q → 1 + 1 / (q : ℚ) ≤ w q ∧ w q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hwS : ∀ q : ℕ, q < 128 → w q = ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hw4 : ∀ p c : ℕ, p.Prime → p ≠ 2 → c.Prime → c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → c ≤ c') →
        w c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ w c)
    (hmass : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, w q ≤ 25073 / 25000)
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
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p.Prime ∧ p ≠ 2 := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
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
  refine big3 (N := {z}) hP hN hK (Nat.le_add_left _ _) w hw1 hwS
    (fun p hp c hc hcd hmin hne => hw4 p c (hP p hp).1 (hP p hp).2 (hP c hc).1 hcd
      (fun c' hc' hc'2 hc'z hc'd =>
        hmin c' hc' hc'2 (fun e => hc'z (Finset.mem_singleton.mp e)) hc'd) hne)
    (fun L hLP hL => ?_) E hm h4
  have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
  have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq =>
    zleaf_form hz hz2 (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
  have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, w q := by
    refine Finset.prod_nonneg fun q hq => ?_
    have hq2 : 2 ≤ q := (hLp q hq).two_le
    have hpos : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    exact hpos.trans (hw1 q hq2).1
  exact (mul_le_mul_of_nonneg_right hratio hprod0).trans
    (hmass L (fun q hq => ⟨hLp q hq, hform q hq⟩))

-- The refined weight of one heavy leaf h with parent bound R: its three properties.
theorem hw1_one {h R : ℕ} (hh : 2 ≤ h) (hR : 2 * h ≤ R + 1) : ∀ q : ℕ, 2 ≤ q →
    1 + 1 / (q : ℚ) ≤ (if q = h then (1 + 1 / (h : ℚ)) * (((R : ℚ) + 1) / ((R : ℚ) - 1)) else
      ((q : ℚ) + 1) / ((q : ℚ) - 1)) ∧
    (if q = h then (1 + 1 / (h : ℚ)) * (((R : ℚ) + 1) / ((R : ℚ) - 1)) else
      ((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  intro q hq
  by_cases e : q = h
  · rw [if_pos e, e]
    have hR' : (2 : ℚ) * h ≤ R + 1 := by exact_mod_cast hR
    have hh' : (2 : ℚ) ≤ h := by exact_mod_cast hh
    have hRpos : (0 : ℚ) < (R : ℚ) - 1 := by linarith
    have hge : (1 : ℚ) ≤ ((R : ℚ) + 1) / ((R : ℚ) - 1) := by
      rw [le_div_iff₀ hRpos]
      linarith
    have hpos : (0 : ℚ) ≤ 1 + 1 / (h : ℚ) := by positivity
    refine ⟨?_, B_step hh hR⟩
    calc 1 + 1 / (h : ℚ) = (1 + 1 / (h : ℚ)) * 1 := (mul_one _).symm
      _ ≤ (1 + 1 / (h : ℚ)) * (((R : ℚ) + 1) / ((R : ℚ) - 1)) :=
        mul_le_mul_of_nonneg_left hge hpos
  · rw [if_neg e]
    exact ⟨one_add_le_B hq, le_refl _⟩

theorem hwS_one {h R : ℕ} (hh : 128 ≤ h) : ∀ q : ℕ, q < 128 →
    (if q = h then (1 + 1 / (h : ℚ)) * (((R : ℚ) + 1) / ((R : ℚ) - 1)) else
      ((q : ℚ) + 1) / ((q : ℚ) - 1)) = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  intro q hq
  rw [if_neg (by omega)]

theorem hw4_one {z h R : ℕ} (hR2 : 2 ≤ R)
    (hpar : ∀ p : ℕ, p.Prime → h ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → h ≤ c') → R ≤ p) :
    ∀ p c : ℕ, p.Prime → p ≠ 2 → c.Prime → c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → c ≤ c') →
      (if c = h then (1 + 1 / (h : ℚ)) * (((R : ℚ) + 1) / ((R : ℚ) - 1)) else
        ((c : ℚ) + 1) / ((c : ℚ) - 1)) ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
        (if c = h then (1 + 1 / (h : ℚ)) * (((R : ℚ) + 1) / ((R : ℚ) - 1)) else
          ((c : ℚ) + 1) / ((c : ℚ) - 1)) := by
  intro p c hp hp2 hc hcd hmin hne
  by_cases e : c = h
  · rw [if_pos e]
    rw [e] at hcd hmin
    rw [e]
    have hRp : R ≤ p := hpar p hp hcd hmin
    have hpos : (0 : ℚ) ≤ 1 + 1 / (h : ℚ) := by positivity
    exact mul_le_mul_of_nonneg_left (B_anti hR2 hRp) hpos
  · rw [if_neg e] at hne
    exact absurd rfl hne

-- Section 3.  The parent bound: a simple prime p whose least non-z odd prime factor of p + 1 is h.
theorem parent_ge {z h p T : ℕ} (hp : p.Prime) (hz : z.Prime) (hh : h.Prime) (hzh : z ≠ h)
    (hz2 : z ≠ 2) (hh3 : 3 < h) (hd : h ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → h ≤ c')
    (hT1 : T ≤ 2 * h * h) (hT2 : T ≤ 2 * z * h)
    (hpow : ∀ i : ℕ, h * 2 ^ i < T → ¬ (h * 2 ^ i - 1).Prime) : T ≤ p + 1 := by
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
      exact hpow i hlt' (hpe ▸ hp)
    · exact hT1.trans hge

-- Section 2.  Weighted leaf tables: the heavy leaf h with weight wh, every other leaf with (q+1)/(q-1).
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

-- PIECE P4.  The six primes: parent bounds and weighted tables, then the reduction.
theorem R523 : ∀ p : ℕ, p.Prime → 523 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 131 → c' ∣ p + 1 → 523 ≤ c') → 66943 ≤ p := by
  intro p hp hd hmin
  have hT := parent_ge (z := 131) (h := 523) (T := 66944) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi
      have hik : i < 7 := by
        by_contra hc
        have h2 : 128 ≤ 2 ^ i :=
          (show 128 ≤ 2 ^ 7 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      interval_cases i <;> norm_num)
  omega

theorem R421 : ∀ p : ℕ, p.Prime → 421 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 211 → c' ∣ p + 1 → 421 ≤ c') → 53887 ≤ p := by
  intro p hp hd hmin
  have hT := parent_ge (z := 211) (h := 421) (T := 53888) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi
      have hik : i < 7 := by
        by_contra hc
        have h2 : 128 ≤ 2 ^ i :=
          (show 128 ≤ 2 ^ 7 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      interval_cases i <;> norm_num)
  omega

theorem R541 : ∀ p : ℕ, p.Prime → 541 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 271 → c' ∣ p + 1 → 541 ≤ c') → 4327 ≤ p := by
  intro p hp hd hmin
  have hT := parent_ge (z := 271) (h := 541) (T := 4328) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi
      have hik : i < 3 := by
        by_contra hc
        have h2 : 8 ≤ 2 ^ i :=
          (show 8 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      interval_cases i <;> norm_num)
  omega

theorem R613 : ∀ p : ℕ, p.Prime → 613 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 307 → c' ∣ p + 1 → 613 ≤ c') → 4903 ≤ p := by
  intro p hp hd hmin
  have hT := parent_ge (z := 307) (h := 613) (T := 4904) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi
      have hik : i < 3 := by
        by_contra hc
        have h2 : 8 ≤ 2 ^ i :=
          (show 8 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      interval_cases i <;> norm_num)
  omega

theorem R673 : ∀ p : ℕ, p.Prime → 673 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 337 → c' ∣ p + 1 → 673 ≤ c') → 86143 ≤ p := by
  intro p hp hd hmin
  have hT := parent_ge (z := 337) (h := 673) (T := 86144) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi
      have hik : i < 7 := by
        by_contra hc
        have h2 : 128 ≤ 2 ^ i :=
          (show 128 ≤ 2 ^ 7 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      interval_cases i <;> norm_num)
  omega

theorem R733 : ∀ p : ℕ, p.Prime → 733 ∣ p + 1 →
    (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 367 → c' ∣ p + 1 → 733 ≤ c') → 538021 ≤ p := by
  intro p hp hd hmin
  have hT := parent_ge (z := 367) (h := 733) (T := 538022) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd hmin (by norm_num) (by norm_num)
    (by
      intro i hi
      have hik : i < 10 := by
        by_contra hc
        have h2 : 1024 ≤ 2 ^ i :=
          (show 1024 ≤ 2 ^ 10 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      interval_cases i <;> norm_num)
  omega

theorem wmass_131 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 131 ^ j) :
    (1 + 1 / (((131 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (if q = 523 then (1 + 1 / ((523 : ℕ) : ℚ)) *
      ((((66943 : ℕ) : ℚ) + 1) / (((66943 : ℕ) : ℚ) - 1)) else ((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      25073 / 25000 := by
  refine (wmass (z := 131) (h := 523)
    (wh := (1 + 1 / ((523 : ℕ) : ℚ)) * ((((66943 : ℕ) : ℚ) + 1) / (((66943 : ℕ) : ℚ) - 1)))
    (B := 2008147 / 2000000) (by norm_num) ⟨2, 1, by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (fun L hL => zmass_two (X := 1000000) (K := 13) (by norm_num) (by norm_num) (by norm_num)
      ({523} : Finset ℕ)
      (by
        intro k hk hk' hq hqX
        interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
      (by intro q hq; simp only [Finset.mem_singleton] at hq; omega)
      (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L hL) L hL).trans ?_
  norm_num

theorem wmass_211 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 211 ^ j) :
    (1 + 1 / (((211 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (if q = 421 then (1 + 1 / ((421 : ℕ) : ℚ)) *
      ((((53887 : ℕ) : ℚ) + 1) / (((53887 : ℕ) : ℚ) - 1)) else ((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      25073 / 25000 := by
  refine (wmass (z := 211) (h := 421)
    (wh := (1 + 1 / ((421 : ℕ) : ℚ)) * ((((53887 : ℕ) : ℚ) + 1) / (((53887 : ℕ) : ℚ) - 1)))
    (B := 10048603 / 10000000) (by norm_num) ⟨1, 1, by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (fun L hL => zmass_two (X := 1000000) (K := 13) (by norm_num) (by norm_num) (by norm_num)
      ({421} : Finset ℕ)
      (by
        intro k hk hk' hq hqX
        interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
      (by intro q hq; simp only [Finset.mem_singleton] at hq; omega)
      (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L hL) L hL).trans ?_
  norm_num

theorem wmass_271 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 271 ^ j) :
    (1 + 1 / (((271 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (if q = 541 then (1 + 1 / ((541 : ℕ) : ℚ)) *
      ((((4327 : ℕ) : ℚ) + 1) / (((4327 : ℕ) : ℚ) - 1)) else ((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      25073 / 25000 := by
  refine (wmass (z := 271) (h := 541)
    (wh := (1 + 1 / ((541 : ℕ) : ℚ)) * ((((4327 : ℕ) : ℚ) + 1) / (((4327 : ℕ) : ℚ) - 1)))
    (B := 10038243 / 10000000) (by norm_num) ⟨1, 1, by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (fun L hL => zmass_two (X := 1000000) (K := 12) (by norm_num) (by norm_num) (by norm_num)
      ({541, 34687} : Finset ℕ)
      (by
        intro k hk hk' hq hqX
        interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
      (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega)
      (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L hL) L hL).trans ?_
  norm_num

theorem wmass_307 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 307 ^ j) :
    (1 + 1 / (((307 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (if q = 613 then (1 + 1 / ((613 : ℕ) : ℚ)) *
      ((((4903 : ℕ) : ℚ) + 1) / (((4903 : ℕ) : ℚ) - 1)) else ((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      25073 / 25000 := by
  refine (wmass (z := 307) (h := 613)
    (wh := (1 + 1 / ((613 : ℕ) : ℚ)) * ((((4903 : ℕ) : ℚ) + 1) / (((4903 : ℕ) : ℚ) - 1)))
    (B := 5016593 / 5000000) (by norm_num) ⟨1, 1, by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (fun L hL => zmass_two (X := 1000000) (K := 12) (by norm_num) (by norm_num) (by norm_num)
      ({613} : Finset ℕ)
      (by
        intro k hk hk' hq hqX
        interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
      (by intro q hq; simp only [Finset.mem_singleton] at hq; omega)
      (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L hL) L hL).trans ?_
  norm_num

theorem wmass_337 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 337 ^ j) :
    (1 + 1 / (((337 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (if q = 673 then (1 + 1 / ((673 : ℕ) : ℚ)) *
      ((((86143 : ℕ) : ℚ) + 1) / (((86143 : ℕ) : ℚ) - 1)) else ((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      25073 / 25000 := by
  refine (wmass (z := 337) (h := 673)
    (wh := (1 + 1 / ((673 : ℕ) : ℚ)) * ((((86143 : ℕ) : ℚ) + 1) / (((86143 : ℕ) : ℚ) - 1)))
    (B := 2507549 / 2500000) (by norm_num) ⟨1, 1, by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (fun L hL => zmass_two (X := 1000000) (K := 12) (by norm_num) (by norm_num) (by norm_num)
      ({673} : Finset ℕ)
      (by
        intro k hk hk' hq hqX
        interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
      (by intro q hq; simp only [Finset.mem_singleton] at hq; omega)
      (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L hL) L hL).trans ?_
  norm_num

theorem wmass_367 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 367 ^ j) :
    (1 + 1 / (((367 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (if q = 733 then (1 + 1 / ((733 : ℕ) : ℚ)) *
      ((((538021 : ℕ) : ℚ) + 1) / (((538021 : ℕ) : ℚ) - 1)) else ((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      25073 / 25000 := by
  refine (wmass (z := 367) (h := 733)
    (wh := (1 + 1 / ((733 : ℕ) : ℚ)) * ((((538021 : ℕ) : ℚ) + 1) / (((538021 : ℕ) : ℚ) - 1)))
    (B := 10029409 / 10000000) (by norm_num) ⟨1, 1, by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (fun L hL => zmass_two (X := 1000000) (K := 12) (by norm_num) (by norm_num) (by norm_num)
      ({733, 11743} : Finset ℕ)
      (by
        intro k hk hk' hq hqX
        interval_cases k <;> first | (norm_num at hqX; done) | (simp; done) | (norm_num at hq))
      (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega)
      (by norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]) L hL) L hL).trans ?_
  norm_num

-- The reduction: the 6 closed primes by le_nineteen_w, the others by H1 and H2.
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max 19 (max A1 A2), fun n h z hz hS h4 d2 d3 d4 => ?_⟩
  have hA0 : 19 ≤ max 19 (max A1 A2) := le_max_left _ _
  have hA1 : A1 ≤ max 19 (max A1 A2) := (le_max_left _ _).trans (le_max_right _ _)
  have hA2 : A2 ≤ max 19 (max A1 A2) := (le_max_right _ _).trans (le_max_right _ _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (le_nineteen_w h (by norm_num) (by norm_num) hS _
      (hw1_one (h := 523) (R := 66943) (by norm_num) (by norm_num))
      (hwS_one (h := 523) (R := 66943) (by norm_num))
      (hw4_one (h := 523) (R := 66943) (by norm_num) R523) wmass_131 h4).trans hA0
  · exact (h1 n h _ (by simp) hS h4 d2 d3 d4).trans hA1
  · exact (h1 n h _ (by simp) hS h4 d2 d3 d4).trans hA1
  · exact (h2 n h _ (by simp) hS h4 d2 d3 d4).trans hA2
  · exact (le_nineteen_w h (by norm_num) (by norm_num) hS _
      (hw1_one (h := 421) (R := 53887) (by norm_num) (by norm_num))
      (hwS_one (h := 421) (R := 53887) (by norm_num))
      (hw4_one (h := 421) (R := 53887) (by norm_num) R421) wmass_211 h4).trans hA0
  · exact (h2 n h _ (by simp) hS h4 d2 d3 d4).trans hA2
  · exact (le_nineteen_w h (by norm_num) (by norm_num) hS _
      (hw1_one (h := 541) (R := 4327) (by norm_num) (by norm_num))
      (hwS_one (h := 541) (R := 4327) (by norm_num))
      (hw4_one (h := 541) (R := 4327) (by norm_num) R541) wmass_271 h4).trans hA0
  · exact (le_nineteen_w h (by norm_num) (by norm_num) hS _
      (hw1_one (h := 613) (R := 4903) (by norm_num) (by norm_num))
      (hwS_one (h := 613) (R := 4903) (by norm_num))
      (hw4_one (h := 613) (R := 4903) (by norm_num) R613) wmass_307 h4).trans hA0
  · exact (h1 n h _ (by simp) hS h4 d2 d3 d4).trans hA1
  · exact (le_nineteen_w h (by norm_num) (by norm_num) hS _
      (hw1_one (h := 673) (R := 86143) (by norm_num) (by norm_num))
      (hwS_one (h := 673) (R := 86143) (by norm_num))
      (hw4_one (h := 673) (R := 86143) (by norm_num) R673) wmass_337 h4).trans hA0
  · exact (le_nineteen_w h (by norm_num) (by norm_num) hS _
      (hw1_one (h := 733) (R := 538021) (by norm_num) (by norm_num))
      (hwS_one (h := 733) (R := 538021) (by norm_num))
      (hw4_one (h := 733) (R := 538021) (by norm_num) R733) wmass_367 h4).trans hA0

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1

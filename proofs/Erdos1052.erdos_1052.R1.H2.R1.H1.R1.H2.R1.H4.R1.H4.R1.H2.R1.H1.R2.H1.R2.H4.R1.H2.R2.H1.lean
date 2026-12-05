import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R2_H4_R1_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H1.R2.H4.R1.H2.R2.H1:
-- hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H1.R2.H4.R1.H2.R2
-- Credit: @benjorgensen02-glitch
-- Reused from merged work: kernel_balance, facts, exists_child, path_bound, tail_bound, B_step,
-- one_add_le_B and two_mul_le (Erdos1052.erdos_1052.R1.H2.R1, @adammcarter);
-- two_pow_mul_pow_of_odd_primes_eq and zleaf_bound (Erdos1052.erdos_1052.R1.H2.R1.H1.R1, @adammcarter);
-- setup5, balance_q and lower_kill
-- (Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1, @aroth01).
-- The argument was first proposed by Gemini and checked in Lean here.

namespace OMA.Gem1052J19

-- All products of powers of the listed numbers that are below B.
def sm (B : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => (sm B ps).flatMap (fun m =>
      ((List.range 20).map (fun e => p ^ e * m)).filter (fun x => x < B))

theorem mem_sm (B : ℕ) (hB : B ≤ 2 ^ 20) : ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime) →
    ∀ N : ℕ, 0 < N → N < B → (∀ c : ℕ, c.Prime → c ∣ N → c ∈ ps) → N ∈ sm B ps := by
  intro ps
  induction ps with
  | nil =>
    intro _ N hN _ h
    have h1 : N = 1 := by
      by_contra hne
      obtain ⟨c, hc, hcd⟩ := Nat.exists_prime_and_dvd hne
      exact List.not_mem_nil (h c hc hcd)
    simp [sm, h1]
  | cons p ps ih =>
    intro hps N hN hNB h
    have hp : p.Prime := hps p List.mem_cons_self
    have hmul := Nat.ordProj_mul_ordCompl_eq_self N p
    have hM0 : 0 < N / p ^ N.factorization p := Nat.ordCompl_pos p hN.ne'
    have hMN : N / p ^ N.factorization p ≤ N := Nat.div_le_self _ _
    have hMmem : N / p ^ N.factorization p ∈ sm B ps := by
      refine ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) _ hM0 (by omega) ?_
      intro c hc hcd
      have hcN : c ∣ N := hcd.trans (Nat.ordCompl_dvd N p)
      rcases List.mem_cons.mp (h c hc hcN) with h1 | h1
      · subst h1
        exact absurd hcd (Nat.not_dvd_ordCompl hp hN.ne')
      · exact h1
    have he : N.factorization p < 20 := by
      have h1 : p ^ N.factorization p ≤ N := Nat.le_of_dvd hN (Nat.ordProj_dvd N p)
      have h2 : 2 ^ N.factorization p ≤ p ^ N.factorization p := Nat.pow_le_pow_left hp.two_le _
      have h3 : 2 ^ N.factorization p < 2 ^ 20 := by omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
    simp only [sm, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq]
    exact ⟨_, hMmem, ⟨_, he, hmul⟩, hNB⟩

-- A number N = q + 1 that cannot come from a terminal q below the threshold.
def bad (r q0 : ℕ) (un X D : List ℕ) (N : ℕ) : Bool :=
  decide (N % r ≠ 0) || un.any (fun x => decide (N % (x * x) = 0)) || decide (N - 1 ≤ q0) ||
    decide ((N - 1) % 3 ≠ 1) || decide ((N - 1) % 5 = 4) || decide (N - 1 ∈ X) ||
    D.any (fun d => decide (1 < d ∧ d < N - 1 ∧ (N - 1) % d = 0))

theorem thr (r Q q0 : ℕ) (ps un X D : List ℕ) (hps : ∀ p ∈ ps, p.Prime) (hQ : Q + 1 ≤ 2 ^ 20)
    (hchk : (sm (Q + 1) ps).all (bad r q0 un X D) = true)
    (q : ℕ) (hq : q.Prime) (hq0 : q0 < q) (h3 : q % 3 = 1) (h5 : q % 5 ≠ 4) (hX : q ∉ X)
    (hr : r ∣ q + 1) (hsq : ∀ x ∈ un, ¬ x * x ∣ q + 1)
    (hc : ∀ c : ℕ, c.Prime → c ∣ q + 1 → c ∈ ps) : Q ≤ q := by
  by_contra hlt
  have hmem : q + 1 ∈ sm (Q + 1) ps :=
    mem_sm (Q + 1) hQ ps hps (q + 1) (by omega) (by omega) hc
  have hb := List.all_eq_true.mp hchk _ hmem
  simp only [bad, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Nat.add_sub_cancel] at hb
  rcases hb with (((((h | h) | h) | h) | h) | h) | h
  · exact h (Nat.mod_eq_zero_of_dvd hr)
  · obtain ⟨x, hx, h0⟩ := h
    exact hsq x hx (Nat.dvd_of_mod_eq_zero h0)
  · omega
  · exact h h3
  · exact h5 h
  · exact hX h
  · obtain ⟨d, -, h1, h2, h0⟩ := h
    rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

theorem B_one_le {q : ℕ} (hq : 2 ≤ q) : (1 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  have h : (2 : ℚ) ≤ q := by exact_mod_cast hq
  rw [le_div_iff₀ (by linarith)]
  linarith

-- If every element of T is divisible-successor to some member of the list, bound the product
-- fibre by fibre.
theorem cover_bound (B : ℕ → ℚ) (U : ℕ × ℕ → ℚ) : ∀ (rs : List (ℕ × ℕ)) (T : Finset ℕ),
    (∀ q ∈ T, 1 ≤ B q) → (∀ q ∈ T, ∃ r ∈ rs, r.1 ∣ q + 1) →
    (∀ r ∈ rs, ∀ F : Finset ℕ, F ⊆ T → (∀ q ∈ F, r.1 ∣ q + 1) → ∏ q ∈ F, B q ≤ U r) →
    ∏ q ∈ T, B q ≤ (rs.map U).prod := by
  intro rs
  induction rs with
  | nil =>
    intro T _ hcov _
    have hT : T = ∅ := Finset.eq_empty_of_forall_notMem (fun q hq => by
      obtain ⟨r, hr, -⟩ := hcov q hq
      exact List.not_mem_nil hr)
    simp [hT]
  | cons r rs ih =>
    intro T h1 hcov hF
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun q => r.1 ∣ q + 1), List.map_cons,
      List.prod_cons]
    have hA : ∏ q ∈ T.filter (fun q => r.1 ∣ q + 1), B q ≤ U r :=
      hF r List.mem_cons_self _ (Finset.filter_subset _ _)
        (fun q hq => (Finset.mem_filter.mp hq).2)
    have hR : ∏ q ∈ T.filter (fun q => ¬ r.1 ∣ q + 1), B q ≤ (rs.map U).prod := by
      refine ih _ (fun q hq => h1 q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
        (fun s hs F hFs hd => hF s (List.mem_cons_of_mem _ hs) F
          (hFs.trans (Finset.filter_subset _ _)) hd)
      obtain ⟨hqT, hn⟩ := Finset.mem_filter.mp hq
      obtain ⟨s, hs, hd⟩ := hcov q hqT
      rcases List.mem_cons.mp hs with h | h
      · exact absurd (h ▸ hd) hn
      · exact ⟨s, h, hd⟩
    have h0 : (0 : ℚ) ≤ ∏ q ∈ T.filter (fun q => ¬ r.1 ∣ q + 1), B q :=
      Finset.prod_nonneg fun q hq => le_trans zero_le_one (h1 q (Finset.mem_filter.mp hq).1)
    have h0' : (0 : ℚ) ≤ ∏ q ∈ T.filter (fun q => r.1 ∣ q + 1), B q :=
      Finset.prod_nonneg fun q hq => le_trans zero_le_one (h1 q (Finset.mem_filter.mp hq).1)
    exact mul_le_mul hA hR h0 (h0'.trans hA)

-- The leaves whose successor is 2 ^ k * 11 ^ i for one fixed i.
theorem fixed_tail (i a : ℕ) (ha : 4 ≤ a) (F : Finset ℕ)
    (hF : ∀ q ∈ F, a ≤ q ∧ ∃ k, q + 1 = 2 ^ k * 11 ^ i) :
    ∏ q ∈ F, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound F.card F a rfl ha
    (fun q hq => (hF q hq).1) (fun q hq q' hq' hlt => ?_)
  obtain ⟨k, hk⟩ := (hF q hq).2
  obtain ⟨k', hk'⟩ := (hF q' hq').2
  have hkk : k < k' := by
    by_contra hcon
    have h1 : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ k' * 11 ^ i ≤ 2 ^ k * 11 ^ i := Nat.mul_le_mul_right _ h1
    omega
  have h1 : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (k + 1) * 11 ^ i ≤ 2 ^ k' * 11 ^ i := Nat.mul_le_mul_right _ h1
  have h3 : 2 ^ (k + 1) * 11 ^ i = 2 * (2 ^ k * 11 ^ i) := by ring
  omega

def tails : ℚ :=
  (131072 / 131068) * (720896 / 720892) * (991232 / 991228) * (1362944 / 1362940) *
    (468512 / 468508) * (161051 / 161048)

theorem smooth11 (q0 : ℕ) (hq0 : 178 ≤ q0) (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ q0 < q ∧ q ≠ 241 ∧ q ≠ 967 ∧ q ≠ 8191 ∧
      ∃ k j, 1 ≤ k ∧ q + 1 = 2 ^ k * 11 ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (if q0 < 5323 then (5324 / 5322 : ℚ) else 1) * (117128 / 117126) * tails := by
  classical
  have hB1 : ∀ q ∈ L, (1 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_one_le (hL q hq).1.two_le
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => q = 5323 ∨ q = 117127)]
  have hE : ∏ q ∈ L.filter (fun q => q = 5323 ∨ q = 117127),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (if q0 < 5323 then (5324 / 5322 : ℚ) else 1) * (117128 / 117126) := by
    by_cases h : q0 < 5323
    · rw [if_pos h]
      have hsub : L.filter (fun q => q = 5323 ∨ q = 117127) ⊆ ({5323, 117127} : Finset ℕ) := by
        intro x hx
        simpa using (Finset.mem_filter.mp hx).2
      refine (Finset.prod_le_prod_of_subset_of_one_le
        (f := fun q : ℕ => ((q : ℚ) + 1) / ((q : ℚ) - 1)) hsub
        (fun x hx => le_trans zero_le_one (hB1 x (Finset.mem_filter.mp hx).1))
        (fun x hx _ => ?_)).trans ?_
      · apply B_one_le
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        omega
      · rw [Finset.prod_pair (by norm_num)]
        norm_num
    · rw [if_neg h, one_mul]
      have hsub : L.filter (fun q => q = 5323 ∨ q = 117127) ⊆ ({117127} : Finset ℕ) := by
        intro x hx
        obtain ⟨hxL, hx2⟩ := Finset.mem_filter.mp hx
        have := (hL x hxL).2.1
        rw [Finset.mem_singleton]
        omega
      refine (Finset.prod_le_prod_of_subset_of_one_le
        (f := fun q : ℕ => ((q : ℚ) + 1) / ((q : ℚ) - 1)) hsub
        (fun x hx => le_trans zero_le_one (hB1 x (Finset.mem_filter.mp hx).1))
        (fun x hx _ => ?_)).trans ?_
      · apply B_one_le
        simp only [Finset.mem_singleton] at hx
        omega
      · rw [Finset.prod_singleton]
        norm_num
  have hR : ∏ q ∈ L.filter (fun q => ¬ (q = 5323 ∨ q = 117127)),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ tails := by
    set R := L.filter (fun q => ¬ (q = 5323 ∨ q = 117127)) with hRdef
    have hform : ∀ q ∈ R, ∃ k, 1 ≤ k ∧
        q + 1 = 2 ^ k * 11 ^ ((q + 1).factorization 11) := by
      intro q hq
      obtain ⟨-, -, -, -, -, k, j, hk, he⟩ := hL q (Finset.mem_filter.mp hq).1
      refine ⟨k, hk, ?_⟩
      have hj : (q + 1).factorization 11 = j := by
        have h11 : Nat.Prime 11 := by norm_num
        rw [he, Nat.factorization_mul (pow_ne_zero _ (by norm_num))
          (pow_ne_zero _ (by norm_num)), Finsupp.add_apply, Nat.factorization_pow,
          Nat.factorization_pow]
        simp [h11.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (show ¬ 11 ∣ 2 by norm_num)]
      rw [hj]
      exact he
    have hmaps : ∀ q ∈ R, min ((q + 1).factorization 11) 5 ∈ Finset.range 6 := fun q _ => by
      rw [Finset.mem_range]
      omega
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    have hfix : ∀ i a : ℕ, i < 5 → 4 ≤ a →
        (∀ q k : ℕ, q.Prime → 178 < q → q ≠ 241 → q ≠ 967 → q ≠ 8191 → q ≠ 5323 →
          q ≠ 117127 → q + 1 = 2 ^ k * 11 ^ i → a ≤ q) →
        ∏ q ∈ R.filter (fun q => min ((q + 1).factorization 11) 5 = i),
          (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
      intro i a hi ha hlow
      refine fixed_tail i a ha _ (fun q hq => ?_)
      obtain ⟨hqR, hmin⟩ := Finset.mem_filter.mp hq
      have hj : (q + 1).factorization 11 = i := by omega
      obtain ⟨k, -, he⟩ := hform q hqR
      rw [hj] at he
      obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hqR
      obtain ⟨hp, hlt, h241, h967, h8191, -⟩ := hL q hqL
      push Not at hne
      exact ⟨hlow q k hp (by omega) h241 h967 h8191 hne.1 hne.2 he, k, he⟩
    have t0 := hfix 0 131071 (by norm_num) (by norm_num) (fun q k hp h1 _ _ h4 _ _ he => by
      by_contra hcon
      have hk : k < 17 := by
        by_contra h
        have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases k <;> norm_num at he <;>
        first
        | omega
        | (have hq : q = 255 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 511 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 1023 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 2047 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 4095 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 16383 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 32767 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 65535 := (by omega); subst hq; norm_num at hp))
    have t1 := hfix 1 720895 (by norm_num) (by norm_num) (fun q k hp h1 _ _ _ _ _ he => by
      by_contra hcon
      have hk : k < 16 := by
        by_contra h
        have : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases k <;> norm_num at he <;>
        first
        | omega
        | (have hq : q = 351 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 703 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 1407 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 2815 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 5631 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 11263 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 22527 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 45055 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 90111 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 180223 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 360447 := (by omega); subst hq; norm_num at hp))
    have t2 := hfix 2 991231 (by norm_num) (by norm_num) (fun q k hp h1 h2 h3 _ _ _ he => by
      by_contra hcon
      have hk : k < 13 := by
        by_contra h
        have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases k <;> norm_num at he <;>
        first
        | omega
        | (have hq : q = 483 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 1935 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 3871 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 7743 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 15487 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 30975 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 61951 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 123903 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 247807 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 495615 := (by omega); subst hq; norm_num at hp))
    have t3 := hfix 3 1362943 (by norm_num) (by norm_num) (fun q k hp h1 _ _ _ h5 _ he => by
      by_contra hcon
      have hk : k < 10 := by
        by_contra h
        have : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases k <;> norm_num at he <;>
        first
        | omega
        | (have hq : q = 1330 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 2661 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 10647 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 21295 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 42591 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 85183 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 170367 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 340735 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 681471 := (by omega); subst hq; norm_num at hp))
    have t4 := hfix 4 468511 (by norm_num) (by norm_num) (fun q k hp h1 _ _ _ _ h6 he => by
      by_contra hcon
      have hk : k < 5 := by
        by_contra h
        have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases k <;> norm_num at he <;>
        first
        | omega
        | (have hq : q = 14640 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 29281 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 58563 := (by omega); subst hq; norm_num at hp)
        | (have hq : q = 234255 := (by omega); subst hq; norm_num at hp))
    have t5 : ∏ q ∈ R.filter (fun q => min ((q + 1).factorization 11) 5 = 5),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((11 : ℕ) : ℚ) ^ 5 / (((11 : ℕ) : ℚ) ^ 5 - 3) := by
      refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zleaf_bound (z := 11) (by norm_num) 5
        (by norm_num) _ (fun q hq => ?_)
      obtain ⟨hqR, hmin⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk, he⟩ := hform q hqR
      exact ⟨k, _, hk, by omega, he⟩
    have h0 : ∀ i : ℕ, (0 : ℚ) ≤ ∏ q ∈ R.filter (fun q => min ((q + 1).factorization 11) 5 = i),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) := fun i =>
      Finset.prod_nonneg fun q hq => le_trans zero_le_one
        (hB1 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    unfold tails
    refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
      (t0.trans (by norm_num)) (t1.trans (by norm_num)) (h0 1) (by norm_num))
      (t2.trans (by norm_num)) (h0 2) (by norm_num))
      (t3.trans (by norm_num)) (h0 3) (by norm_num))
      (t4.trans (by norm_num)) (h0 4) (by norm_num))
      (t5.trans (by norm_num)) (h0 5) (by norm_num)
  exact mul_le_mul hE hR
    (Finset.prod_nonneg fun q hq => le_trans zero_le_one (hB1 q (Finset.mem_filter.mp hq).1))
    (by split_ifs <;> norm_num)

def Wl : List ℕ :=
  [223, 307, 487, 601, 613, 853, 967, 1231, 1693, 1777, 1783, 1933, 1951, 2683, 4567, 8191,
    13183, 18127]

def Dl : List ℕ := [2, 5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 59, 73, 109, 157, 179]

-- One core: if no terminal outside the core lies in the witness set, the abundancy is below 2.
theorem close {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 64 ≤ m) (he : 32 ≤ e) (h11 : 11 ∉ P)
    (C : Finset ℕ) (hCP : C ⊆ P) (h241 : 241 ∈ C)
    (hW : ∀ q ∈ P, q ∉ insert 3 (insert 5 C) →
      (∀ s ∈ P, s ∉ insert 3 (insert 5 C) → ¬ s ∣ q + 1) → q ∉ Wl)
    (q0 : ℕ) (hq0 : 178 ≤ q0)
    (hlow : (2 : ℚ) ≤ (∏ p ∈ insert 3 (insert 5 C), (1 + 1 / (p : ℚ))) * (1 + 1 / (q0 : ℚ)))
    (rq : List (ℕ × ℕ))
    (hun : ∀ x ∈ C, x ∉ rq.map Prod.fst → ∃ p ∈ C, x ∣ p + 1)
    (hunC : ∀ x ∈ rq.map Prod.fst, x ∈ C)
    (hprime : ∀ p ∈ 2 :: 11 :: rq.map Prod.fst, p.Prime)
    (hQ : ∀ r ∈ rq, 2 ≤ r.2 ∧ r.2 + 1 ≤ 2 ^ 20)
    (hchk : ∀ r ∈ rq, (sm (r.2 + 1) (2 :: 11 :: rq.map Prod.fst)).all
      (bad r.1 q0 (rq.map Prod.fst) Wl Dl) = true)
    (hnum : (∏ p ∈ insert 3 (insert 5 C), (1 + 1 / (p : ℚ))) * (1 + 1 / (2 : ℚ) ^ 64) *
      (1 + 1 / (11 : ℚ) ^ 32) *
      ((if q0 < 5323 then (5324 / 5322 : ℚ) else 1) * (117128 / 117126) * tails) *
      (rq.map (fun r => ((r.2 : ℚ) + 1) / ((r.2 : ℚ) - 1))).prod < 2) : False := by
  classical
  have hz : Nat.Prime 11 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK E
  obtain ⟨h3P, h5P, h5no, h3only⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.setup5
      hP hz (by norm_num) E hm4
  have hbase : insert 3 (insert 5 C) ⊆ P :=
    Finset.insert_subset h3P (Finset.insert_subset h5P hCP)
  have hN : ∀ c : ℕ, c ∈ P → c ∉ ({11} : Finset ℕ) := fun c hc h =>
    h11 (Finset.mem_singleton.mp h ▸ hc)
  set S := P \ insert 3 (insert 5 C) with hS
  have hSP : ∀ p ∈ S, p ∈ P := fun p hp => (Finset.mem_sdiff.mp hp).1
  have hSb : ∀ p ∈ S, p ∉ insert 3 (insert 5 C) := fun p hp => (Finset.mem_sdiff.mp hp).2
  obtain ⟨g, hg⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_child
    (insert 11 (insert 3 (insert 5 C)))
  have hgS : ∀ p ∈ S, g p ≠ 1 → g p ∈ S := by
    intro p hp h
    obtain ⟨hgp, hg2, hgN⟩ := (hg p).2.2.1 h
    rw [Finset.mem_insert, not_or] at hgN
    have hgP : g p ∈ P := F1 (g p) hgp hg2 (by
      rw [Finset.mem_singleton]
      exact hgN.1) p (hSP p hp) (hg p).1
    exact Finset.mem_sdiff.mpr ⟨hgP, hgN.2⟩
  have hg1 : ∀ p : ℕ, g p ∈ S → g p ≠ 1 := fun p h h1 => by
    have := (hP _ (hSP _ h)).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hpath := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.path_bound g
    (fun p => ((p : ℚ) + 1) / ((p : ℚ) - 1)) S.card S rfl
    (fun p hp => (hP p (hSP p hp)).1.pos)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p h)
      have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hc.1 hc.2.1
        (hP p (hSP p hp)).1 (hP p (hSP p hp)).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h heq => by
      have hc := (hg p).2.2.1 (hg1 p h)
      exact F3 (g p) hc.1 hc.2.1 (hN _ (hSP _ h)) p (hSP p hp) p' (hSP p' hp') (hg p).1
        (heq ▸ (hg p').1))
    (fun p hp => OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B (hP p (hSP p hp)).1.two_le)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p h)
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_step hc.1.two_le
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hc.1 hc.2.1
          (hP p (hSP p hp)).1 (hP p (hSP p hp)).2 (hg p).1))
  set T := S.filter (fun q => g q ∉ S) with hT
  have hTS : ∀ q ∈ T, q ∈ S := fun q hq => (Finset.mem_filter.mp hq).1
  have hTg : ∀ q ∈ T, g q = 1 := fun q hq => by
    by_contra h
    exact (Finset.mem_filter.mp hq).2 (hgS q (hTS q hq) h)
  -- facts on every terminal
  have hodd : ∀ q ∈ T, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 11 ∨ c ∈ C := by
    intro q hq c hc hc2 hcd
    have hmem := (hg q).2.1 (hTg q hq) c hc hc2 hcd
    have hqS := hTS q hq
    simp only [Finset.mem_insert] at hmem
    rcases hmem with h | h | h | h
    · exact Or.inl h
    · subst h
      have h5 := h3only q (hSP q hqS) hcd
      exact absurd (by rw [h5]; simp) (hSb q hqS)
    · subst h
      exact absurd hcd (h5no q (hSP q hqS))
    · exact Or.inr h
  have hq0lt : ∀ q ∈ T, q0 < q := by
    intro q hq
    have hqS := hTS q hq
    by_contra hcon
    rw [not_lt] at hcon
    refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.lower_kill
      (S := insert q (insert 3 (insert 5 C))) hP hz E
      (Finset.insert_subset (hSP q hqS) hbase) ?_
    rw [Finset.prod_insert (hSb q hqS), mul_comm]
    refine hlow.trans (mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun p _ => by positivity))
    have hqpos : (0 : ℚ) < q := by exact_mod_cast (hP q (hSP q hqS)).1.pos
    have hle : (q : ℚ) ≤ q0 := by exact_mod_cast hcon
    have := one_div_le_one_div_of_le hqpos hle
    linarith
  have hqW : ∀ q ∈ T, q ∉ Wl := by
    intro q hq
    have hqS := hTS q hq
    refine hW q (hSP q hqS) (hSb q hqS) (fun s hs hsb hsd => ?_)
    have hmem := (hg q).2.1 (hTg q hq) s (hP s hs).1 (hP s hs).2 hsd
    rcases Finset.mem_insert.mp hmem with h | h
    · exact h11 (h ▸ hs)
    · exact hsb h
  -- the product over the terminals
  have hB1 : ∀ q ∈ T, (1 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_one_le (hP q (hSP q (hTS q hq))).1.two_le
  set T0 := T.filter (fun q => ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 11) with hT0
  set T1 := T.filter (fun q => ¬ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 11) with hT1
  have h0 : ∏ q ∈ T0, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (if q0 < 5323 then (5324 / 5322 : ℚ) else 1) * (117128 / 117126) * tails := by
    refine smooth11 q0 hq0 T0 (fun q hq => ?_)
    obtain ⟨hqT, hleaf⟩ := Finset.mem_filter.mp hq
    have hqS := hTS q hqT
    have hqp := hP q (hSP q hqS)
    have hnW := hqW q hqT
    refine ⟨hqp.1, hq0lt q hqT, ?_, ?_, ?_, ?_⟩
    · intro h
      exact hSb q hqS (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h241))
    · intro h
      exact hnW (by rw [h]; simp [Wl])
    · intro h
      exact hnW (by rw [h]; simp [Wl])
    · obtain ⟨k, j, hkj⟩ :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_mul_pow_of_odd_primes_eq
          (M := q + 1) (z := 11) (by omega) hleaf
      refine ⟨k, j, ?_, hkj⟩
      by_contra hk
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at hkj
      have h1 : Odd q := hqp.1.odd_of_ne_two hqp.2
      have h2 : Odd (11 ^ j) := Odd.pow (by decide)
      rw [← hkj] at h2
      rcases h1 with ⟨u, hu⟩
      rcases h2 with ⟨v, hv⟩
      omega
  have h1 : ∏ q ∈ T1, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (rq.map (fun r => ((r.2 : ℚ) + 1) / ((r.2 : ℚ) - 1))).prod := by
    have hsq : ∀ q ∈ T, ∀ x ∈ rq.map Prod.fst, ¬ x * x ∣ q + 1 := by
      intro q hq x hx
      have hxP := hCP (hunC x hx)
      exact F6 x (hP x hxP).1 (hP x hxP).2 (hN x hxP) q (hSP q (hTS q hq))
    have hinun : ∀ q ∈ T, ∀ c ∈ C, c ∣ q + 1 → c ∈ rq.map Prod.fst := by
      intro q hq c hcC hcd
      by_contra hcon
      obtain ⟨p, hpC, hpd⟩ := hun c hcC hcon
      have hcP := hCP hcC
      have heq := F3 c (hP c hcP).1 (hP c hcP).2 (hN c hcP) p (hCP hpC) q
        (hSP q (hTS q hq)) hpd hcd
      exact hSb q (hTS q hq)
        (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpC))
    refine cover_bound (fun q : ℕ => ((q : ℚ) + 1) / ((q : ℚ) - 1))
      (fun r => ((r.2 : ℚ) + 1) / ((r.2 : ℚ) - 1)) rq T1
      (fun q hq => hB1 q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
      (fun r hr F hF hd => ?_)
    · obtain ⟨hqT, hnleaf⟩ := Finset.mem_filter.mp hq
      push Not at hnleaf
      obtain ⟨c, hc, hc2, hcd, hc11⟩ := hnleaf
      rcases hodd q hqT c hc hc2 hcd with h | h
      · exact absurd h hc11
      · have hu := hinun q hqT c h hcd
        obtain ⟨r, hr, hrc⟩ := List.mem_map.mp hu
        exact ⟨r, hr, hrc ▸ hcd⟩
    · have hrun : r.1 ∈ rq.map Prod.fst := List.mem_map.mpr ⟨r, hr, rfl⟩
      have hrP := hCP (hunC _ hrun)
      have hcard : F.card ≤ 1 := by
        refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
        have haT := (Finset.mem_filter.mp (hF ha)).1
        have hbT := (Finset.mem_filter.mp (hF hb)).1
        exact F3 r.1 (hP _ hrP).1 (hP _ hrP).2 (hN _ hrP) a (hSP a (hTS a haT)) b
          (hSP b (hTS b hbT)) (hd a ha) (hd b hb)
      have hbound : ∀ q ∈ F, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤
          ((r.2 : ℚ) + 1) / ((r.2 : ℚ) - 1) := by
        intro q hqF
        have hqT := (Finset.mem_filter.mp (hF hqF)).1
        have hqS := hTS q hqT
        have hqp := hP q (hSP q hqS)
        refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (hQ r hr).1 ?_
        have hq3 : q % 3 = 1 := by
          have hn3 : ¬ 3 ∣ q + 1 := fun h => by
            have h5 := h3only q (hSP q hqS) h
            exact hSb q hqS (by rw [h5]; simp)
          have hne3 : ¬ 3 ∣ q := fun h => by
            have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp.1).mp h
            exact hSb q hqS (by rw [← h3]; simp)
          omega
        have hq5 : q % 5 ≠ 4 := fun h => h5no q (hSP q hqS) (by omega)
        refine thr r.1 r.2 q0 _ _ _ _ hprime (hQ r hr).2 (hchk r hr) q hqp.1
          (hq0lt q hqT) hq3 hq5 (hqW q hqT) (hd q hqF) (hsq q hqT) (fun c hc hcd => ?_)
        by_cases hc2 : c = 2
        · rw [hc2]
          exact List.mem_cons_self
        rcases hodd q hqT c hc hc2 hcd with h | h
        · rw [h]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hinun q hqT c h hcd))
      have hU1 : (1 : ℚ) ≤ ((r.2 : ℚ) + 1) / ((r.2 : ℚ) - 1) := B_one_le (hQ r hr).1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h | h
      · rw [Finset.card_eq_zero.mp h, Finset.prod_empty]
        exact hU1
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
        rw [ha, Finset.prod_singleton]
        exact hbound a (by rw [ha]; exact Finset.mem_singleton_self a)
  -- assemble
  have hbal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.balance_q
    hP (pow_pos hz.pos e) E
  have hsplit : ∏ p ∈ P, (1 + 1 / (p : ℚ)) =
      (∏ p ∈ S, (1 + 1 / (p : ℚ))) * ∏ p ∈ insert 3 (insert 5 C), (1 + 1 / (p : ℚ)) :=
    (Finset.prod_sdiff hbase).symm
  have hTprod : ∏ q ∈ T, (((q : ℚ) + 1) / ((q : ℚ) - 1)) =
      (∏ q ∈ T0, (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        ∏ q ∈ T1, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    (Finset.prod_filter_mul_prod_filter_not T _ _).symm
  set Sm : ℚ := (if q0 < 5323 then (5324 / 5322 : ℚ) else 1) * (117128 / 117126) * tails
    with hSm
  set U : ℚ := (rq.map (fun r => ((r.2 : ℚ) + 1) / ((r.2 : ℚ) - 1))).prod with hU
  set Bs : ℚ := ∏ p ∈ insert 3 (insert 5 C), (1 + 1 / (p : ℚ)) with hBs
  have hSm0 : 0 ≤ Sm := by
    rw [hSm]
    unfold tails
    split_ifs <;> norm_num
  have hSprod : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ Sm * U := by
    refine hpath.trans ?_
    rw [hTprod]
    exact mul_le_mul h0 h1 (Finset.prod_nonneg fun q hq =>
      le_trans zero_le_one (hB1 q (Finset.mem_filter.mp hq).1)) hSm0
  have hrho1 : 1 + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ 64 := by
    have h2 : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 2 ^ 64) h2
    linarith
  have hrho2 : ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) ≤ 1 + 1 / (11 : ℚ) ^ 32 := by
    have h2 : (11 : ℚ) ^ 32 ≤ (11 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he
    have h3 := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 11 ^ 32) h2
    have h4 : ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) = 1 + 1 / (11 : ℚ) ^ e := by
      have : (11 : ℚ) ^ e ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast
      field_simp
      ring
    rw [h4]
    linarith
  have hBs0 : 0 ≤ Bs := Finset.prod_nonneg fun p _ => by positivity
  have hS0 : 0 ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun p _ => by positivity
  have hfin : (2 : ℚ) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (1 + 1 / (11 : ℚ) ^ 32) * (Sm * U * Bs) := by
    refine le_of_eq_of_le hbal.symm ?_
    rw [hsplit]
    refine mul_le_mul (mul_le_mul hrho1 hrho2 (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_right hSprod hBs0) (mul_nonneg hS0 hBs0) (by positivity)
  have e1 : (1 + 1 / (2 : ℚ) ^ 64) * (1 + 1 / (11 : ℚ) ^ 32) * (Sm * U * Bs) =
      Bs * (1 + 1 / (2 : ℚ) ^ 64) * (1 + 1 / (11 : ℚ) ^ 32) * Sm * U := by ring
  rw [e1] at hfin
  exact absurd (lt_of_le_of_lt hfin hnum) (lt_irrefl _)

end OMA.Gem1052J19

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R2_H4_R1_H2_R2.H1 := by
  classical
  intro n hn hrep h32 _ _ h4 hsplit hcore h64
  have hn0 : n ≠ 0 := hn.2.ne'
  have hz : Nat.Prime 11 := by norm_num
  have h11 := (hrep 11).2 rfl
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have he2 : 2 ≤ n.factorization 11 := (hz.pow_dvd_iff_le_factorization hn0).mp h11.2.2
  have he : 32 ≤ n.factorization 11 := by omega
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({11} : Finset ℕ) → n.factorization r = 1 := by
    intro r hr hr2 hr11
    have hrp := Nat.prime_of_mem_primeFactors hr
    have h1 : 1 ≤ n.factorization r :=
      hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have h2 : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn0).mpr (by omega)
    exact hr11 (Finset.mem_singleton.mpr ((hrep r).1 ⟨hrp, hr2, h2⟩))
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2n hs
  have hf11 : (n.primeFactors.erase 2).filter (fun r => r ∈ ({11} : Finset ℕ)) = {11} := by
    ext r
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · intro h
      subst h
      exact ⟨Finset.mem_erase.mpr ⟨by norm_num,
        Nat.mem_primeFactors.mpr ⟨hz, (dvd_pow_self 11 two_ne_zero).trans h11.2.2, hn0⟩⟩, rfl⟩
  rw [hf11, Finset.prod_singleton, Finset.prod_singleton] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ)) with hPdef
  have hPmem : ∀ p : ℕ, p ∈ P ↔ p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 11 := by
    intro p
    rw [hPdef, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h2, hp, hd, -⟩, h11'⟩
      exact ⟨hp, hd, h2, h11'⟩
    · rintro ⟨hp, hd, h2, h11'⟩
      exact ⟨⟨h2, hp, hd, hn0⟩, h11'⟩
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨((hPmem p).1 hp).1, ((hPmem p).1 hp).2.2.1⟩
  have hPsq : ∀ p ∈ P, ¬ p ^ 2 ∣ n := fun p hp h => by
    have h' := (hPmem p).1 hp
    exact h'.2.2.2 ((hrep p).1 ⟨h'.1, h'.2.2.1, h⟩)
  have h11P : 11 ∉ P := fun h => ((hPmem 11).1 h).2.2.2 rfl
  rw [ha] at E
  have hm4 := h4
  have h12 : padicValNat 2 n % 12 ≠ 6 := by
    intro h6
    have h13 : 13 ∣ 2 ^ padicValNat 2 n + 1 := by
      obtain ⟨j, hj⟩ : ∃ j, padicValNat 2 n = 12 * j + 6 :=
        ⟨padicValNat 2 n / 12, by omega⟩
      have h : (2 ^ (12 * j + 6) + 1) % 13 = 0 := by
        rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
        norm_num
      rw [hj]
      exact Nat.dvd_of_mod_eq_zero h
    have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ n.factorization 11 → c ∈ ({11} : Finset ℕ) :=
      fun c hc hcd =>
        Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
    obtain ⟨-, F2, -, F4, -, -, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK E
    have h13p : Nat.Prime 13 := by norm_num
    have h13P : 13 ∈ P := F2 13 h13p (by norm_num) (by decide) h13
    have h13n : 13 ∣ n := ((hPmem 13).1 h13P).2.1
    have h31 : ¬ 31 ∣ n := by
      rcases hsplit with h | h
      · exact absurd h13n h.1
      · exact h.2
    have no : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → 13 ∣ p + 1 → p ∣ n → False := by
      intro p hp h2 h11' hd hpn
      exact F4 13 h13p (by norm_num) (by decide) h13 p ((hPmem p).2 ⟨hp, hpn, h2, h11'⟩) hd
    obtain ⟨C, hC, hCn⟩ := hcore
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl
    · exact no 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hCn 103 (by simp))
    · exact no 571 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hCn 571 (by simp))
    · exact h31 (hCn 31 (by simp))
    · exact h31 (hCn 31 (by simp))
    · exact h31 (hCn 31 (by simp))
  refine ⟨h12, ?_⟩
  by_contra hno
  obtain ⟨C, hC, hCn⟩ := hcore
  have hCP : (∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ≠ 11) → C ⊆ P := fun h p hp =>
    (hPmem p).2 ⟨(h p hp).1, hCn p hp, (h p hp).2.1, (h p hp).2.2⟩
  have hW : ∀ q ∈ P, q ∉ insert 3 (insert 5 C) →
      (∀ s ∈ P, s ∉ insert 3 (insert 5 C) → ¬ s ∣ q + 1) → q ∉ OMA.Gem1052J19.Wl := by
    intro q hq hqb hterm hqW
    have hq' := (hPmem q).1 hq
    refine hno ⟨q, ?_, C, hC, hCn, hq'.1, hq'.2.2.1, hq'.2.1, hPsq q hq, hqb, ?_⟩
    · simpa [OMA.Gem1052J19.Wl] using hqW
    · intro s hs hs2 hsn hssq hsb
      have hs11 : s ≠ 11 := fun h => hssq (h ▸ h11.2.2)
      exact hterm s ((hPmem s).2 ⟨hs, hsn, hs2, hs11⟩) hsb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl
  · refine OMA.Gem1052J19.close hP E hm4 h64 he h11P _ (hCP (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)) (by simp) hW
      6635 (by norm_num) (by norm_num [Finset.prod_insert])
      [(103, 200000), (241, 50000), (1933, 200000)] (by decide) (by decide)
      (by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl | rfl | rfl) <;> norm_num)
      (by decide) ?_ (by norm_num [Finset.prod_insert, OMA.Gem1052J19.tails])
    simp only [List.forall_mem_cons, List.map_cons, List.map_nil]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      fun _ h => absurd h List.not_mem_nil⟩
  · refine OMA.Gem1052J19.close hP E hm4 h64 he h11P _ (hCP (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)) (by simp) hW
      1356 (by norm_num) (by norm_num [Finset.prod_insert])
      [(127, 100000), (241, 58000), (571, 100000), (967, 100000)] (by decide) (by decide)
      (by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
      (by decide) ?_ (by norm_num [Finset.prod_insert, OMA.Gem1052J19.tails])
    simp only [List.forall_mem_cons, List.map_cons, List.map_nil]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      fun _ h => absurd h List.not_mem_nil⟩
  · refine OMA.Gem1052J19.close hP E hm4 h64 he h11P _ (hCP (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)) (by simp) hW
      463 (by norm_num) (by norm_num [Finset.prod_insert])
      [(43, 5500), (61, 9000), (127, 9000), (223, 9000), (241, 9000)] (by decide) (by decide)
      (by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
      (by decide) ?_ (by norm_num [Finset.prod_insert, OMA.Gem1052J19.tails])
    simp only [List.forall_mem_cons, List.map_cons, List.map_nil]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, fun _ h => absurd h List.not_mem_nil⟩
  · refine OMA.Gem1052J19.close hP E hm4 h64 he h11P _ (hCP (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)) (by simp) hW
      295 (by norm_num) (by norm_num [Finset.prod_insert])
      [(43, 5500), (61, 9000), (127, 9000), (241, 9000), (307, 9000)] (by decide) (by decide)
      (by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
      (by decide) ?_ (by norm_num [Finset.prod_insert, OMA.Gem1052J19.tails])
    simp only [List.forall_mem_cons, List.map_cons, List.map_nil]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, fun _ h => absurd h List.not_mem_nil⟩
  · refine OMA.Gem1052J19.close hP E hm4 h64 he h11P _ (hCP (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)) (by simp) hW
      178 (by norm_num) (by norm_num [Finset.prod_insert])
      [(7, 3000), (43, 3000), (61, 3000), (127, 3000), (241, 3000), (967, 3000)]
      (by decide) (by decide)
      (by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
      (by decide) ?_ (by norm_num [Finset.prod_insert, OMA.Gem1052J19.tails])
    simp only [List.forall_mem_cons, List.map_cons, List.map_nil]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, fun _ h => absurd h List.not_mem_nil⟩


import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1

/-!
The exhausted 5-adic budget leaves at most one non-Mersenne terminal in the
Graham path bound, namely 79. The path through 3 passes through its unique
supplier q. Any prime p supplying q has p + 1 at least 4q by reduction modulo
3 and parity. These two successive edge estimates put the full product below
the unitary-perfect balance. The path bound and the Mersenne tail estimate
are those used in the ancestor reduction of the fixed-supplier problem.
-/

-- Credit: @GodParticle72774
namespace OMA.ExhaustedFiveSupplier

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK54 setup)

theorem impossible {m q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hm : 128 ≤ m) (qP : q ∈ P) (qlo : 149 ≤ q) (qmod : q % 3 = 2)
    (res : ∀ p ∈ P, p ≠ 3 → p ≠ q → p % 3 = 1)
    (spent : ∀ p ∈ P, p ≠ 79 → p ≠ q → ¬ 5 ∣ p + 1) : False := by
  classical
  let K : ℚ := (150 / 149) * (596 / 594)
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let β (p : ℕ) : ℚ := if p = 3 then (4 / 3) * K else if p = q then min (B p) K else B p
  have hq3 : q ≠ 3 := by omega
  have bq_eq : β q = min (B q) K := by simp [β, hq3]
  have b3_eq : β 3 = (4 / 3) * K := by simp [β]
  have qmass : 1 + 1 / (q : ℚ) ≤ 150 / 149 := by
    have h : (149 : ℚ) ≤ q := by exact_mod_cast qlo
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 149) h]
  have hB p (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    by_cases h : p = 3
    · subst p
      norm_num [β, K]
    · by_cases eq : p = q
      · subst p
        rw [bq_eq]
        exact ⟨le_min (one_add_le_B (hP q hp).1.two_le) (qmass.trans (by norm_num [K])), min_le_left _ _⟩
      · simp only [β, if_neg h, if_neg eq]
        exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos p (hp : p ∈ P) : 0 < β p := by
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK54 E
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h eq =>
    Nat.not_prime_one (eq ▸ (hP _ h).1)
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have pair p (hp : p ∈ P) (hgmem : g p ∈ P) : 2 * g p ≤ p + 1 :=
    two_mul_le (hP _ hgmem).1 (hP _ hgmem).2 (hP p hp).1 (hP p hp).2 (hg p).1
  have step p (hp : p ∈ P) (hgmem : g p ∈ P) :
      (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p) := by
    have gen := mul_le_mul_of_nonneg_left (hB p hp).2
      (by positivity : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ))
    by_cases c3 : g p = 3
    · have hd : 3 ∣ p + 1 := c3 ▸ (hg p).1
      have eq : p = q := S2 3 Nat.prime_three (by decide) (by decide) p hp q qP hd (by omega)
      have bq : β q ≤ K := bq_eq.trans_le (min_le_right _ _)
      rw [c3, eq, b3_eq, show 1 + 1 / ((3 : ℕ) : ℚ) = 4/3 by norm_num]
      exact mul_le_mul_of_nonneg_left bq (by norm_num)
    · have generic := gen.trans (B_step (hP _ hgmem).1.two_le (pair p hp hgmem))
      by_cases cq : g p = q
      · have big := pair p hp hgmem
        rw [cq] at big
        have np3 : p ≠ 3 := by omega
        have npq : p ≠ q := by omega
        have pm := res p hp np3 npq
        have po := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
        have qo := (hP q qP).1.eq_two_or_odd.resolve_left (hP q qP).2
        obtain ⟨k, hk⟩ : q ∣ p + 1 := cq ▸ (hg p).1
        have k4 : 4 ≤ k := by
          by_contra! small
          interval_cases k <;> omega
        have lower : 595 ≤ p := by nlinarith only [hk, Nat.mul_le_mul qlo k4]
        have bple : β p ≤ 596 / 594 := (hB p hp).2.trans (by
          exact (B_anti (a := 595) (by norm_num) lower).trans (by norm_num))
        rw [cq] at generic ⊢
        rw [bq_eq]
        exact le_min generic (mul_le_mul qmass bple (hβpos p hp).le (by norm_num))
      · simpa only [β, if_neg c3, if_neg cq, B] using generic
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by have := pair p hp h; have := (hP _ h).1.two_le; omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1) step
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ) := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  let L := (P.filter (fun q => g q ∉ P)).filter
      (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1)
  have hsub : L ⊆ P := fun _ h => hLP _ (Finset.mem_filter.mp h).1
  have hdiv q (hq : q ∈ L) : 5 ∣ q + 1 := by
    obtain ⟨hqL, hn⟩ := Finset.mem_filter.mp hq
    obtain ⟨c, hc, hd⟩ := Nat.exists_prime_and_dvd hn
    have hcd := hd.trans (Nat.ordCompl_dvd (q + 1) 2)
    have hc2 : c ≠ 2 := fun he => Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q) (he ▸ hd)
    have he := Finset.mem_singleton.mp (hleaf q hqL c hc hc2 hcd)
    rwa [he] at hcd
  have hsingle : L ⊆ {79} := by
    intro p hp
    apply Finset.mem_singleton.mpr
    by_contra ne
    have nq : p ≠ q := by
      intro eq
      subst p
      have absurd3 := hleaf q (Finset.mem_filter.mp hp).1 3 Nat.prime_three (by decide) (by omega)
      norm_num at absurd3
    exact spent p (hsub hp) ne nq (hdiv p hp)
  have q79 : 79 ≠ q := by omega
  have b79 : β 79 = 80/78 := by norm_num [β, B, q79]
  have hL : ∏ p ∈ L, β p ≤ 80 / 78 := by
    calc
      _ ≤ ∏ p ∈ ({79} : Finset ℕ), β p := Finset.prod_le_prod_of_subset_of_one_le hsingle
        (fun p hp => (hβpos p (hsub hp)).le)
        (fun p hp _ => by simpa [Finset.mem_singleton.mp hp, b79] using (by norm_num : (1 : ℚ) ≤ 80/78))
      _ = _ := by simp [b79]
  have q7 : 7 ≠ q := by omega
  have q31 : 31 ≠ q := by omega
  have q127 : 127 ≠ q := by omega
  have h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 := by
    norm_num [β, B, K, q7, q31, q127]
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
  have hpL := mul_le_mul hL hmleaves
    (Finset.prod_nonneg fun p hp => (hβpos p (hLP p (Finset.mem_filter.mp hp).1)).le)
    (by norm_num : (0 : ℚ) ≤ 80/78)
  unfold L at hpL
  rw [hsplit] at hpL
  have hp := hpath.trans hpL
  norm_num [β, B, K, q7, q31, q127] at hp
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((626 : ℚ) / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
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
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 65537 / 65536 := by
    have h2 : (2 : ℚ) ^ 16 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega : 16 ≤ m)
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 16 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have ht := mul_le_mul (mul_le_mul_of_nonneg_right hT (by norm_num : (0 : ℚ) ≤ 626/625))
    hp (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  norm_num [one_div] at hEq ht
  linarith only [hEq, ht]

end OMA.ExhaustedFiveSupplier

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1.H3 := by
  intro q hq hq2 hq5 h3 _ hmod _ hval
  have h25 : 5 ^ 2 ∣ q + 1 :=
    (Nat.prime_five.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr hval.ge
  have h150 : 6 * 25 ∣ q + 1 :=
    (by decide : Nat.Coprime 6 25).mul_dvd_of_dvd_of_dvd (by omega) h25
  have qlo := Nat.le_of_dvd (Nat.succ_pos q) h150
  refine ⟨0, ?_⟩
  intro n hn hs he _ hm hqn _ _ _ _ hr hledger
  obtain ⟨hP, _, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn hs
  rw [he] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  have qP : q ∈ P := by
    simp [P, Finset.mem_erase, hq2, hq5, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩]
  apply False.elim
  apply OMA.ExhaustedFiveSupplier.impossible (P := P) hP E hm qP (by omega) (by omega)
  · intro p hp p3 pq
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hp).1
    have hp5 : p ≠ 5 := by simpa using (Finset.mem_filter.mp hp).2
    exact hr p (hP p hp).1 (Nat.dvd_of_mem_primeFactors hpf) (by simp [hp2, hp5, p3, pq])
  · intro p hp h79 pq hd
    have hpe : p ∈ (((n.primeFactors.erase 2).erase 5).erase 79).erase q := by
      obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hp).1
      have hp5 : p ≠ 5 := by simpa using (Finset.mem_filter.mp hp).2
      simp [Finset.mem_erase, hp2, hp5, h79, pq, hpf]
    have hle := Finset.single_le_sum (f := fun p : ℕ => (p + 1).factorization 5)
      (fun _ _ => Nat.zero_le _) hpe
    have hpos := Nat.prime_five.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd
    exact (Nat.not_lt_of_ge (hle.trans hledger)) hpos

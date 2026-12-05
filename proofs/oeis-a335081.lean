import OMAStatements.S_oeis_a335081

/-!
# Proof of OEIS A335081 (Isospectral Chain Conjecture)

Problem: W. Kehowski's Isospectral Chain Conjecture (OEIS A335081), using the spectral basis
of primitive idempotents in `ZMod N` introduced by G. Sobczyk (Amer. Math. Monthly 108, 2001).
Credit: @bdolan02

Proof overview:
For `n = 1`, restrict an isospectral chain of length `2`.
For `n ≥ 2`:
1. Take all primes `p ≤ n` with huge exponents `2 * n * n`, so `p ^ (2 * n * n) > 2 * n * n`
   and the sum of their reciprocals is at most `1 / (2 * n) < 1 - 1 / n`.
2. Using Euler's divergence of `∑ 1 / p` over primes (`not_summable_one_div_on_primes`),
   adjoin consecutive primes `p > 2 * n` (each with exponent `1`) up to the last index `m₁`
   before the reciprocal sum reaches `1`. Since each added reciprocal is `< 1 / (2 * n)`,
   we obtain a finite set `Q` of primes with prime powers `q p = p ^ exp p > n` such that
   `1 - 1 / n < ∑ p ∈ Q, 1 / q p < 1`.
3. Let `M = ∏ p ∈ Q, q p` and `T = ∑ p ∈ Q, M / q p`. Then `a = M - T` satisfies `0 < a`,
   `n * a < M`, and `Nat.Coprime a M`.
4. By Dirichlet's theorem on primes in arithmetic progressions (`Nat.forall_exists_prime_gt_and_eq_mod`),
   pick a prime `q_last > max M (max n m₁)` with `a * q_last ≡ -1 [MOD M]`.
   Set `c_last = (a * q_last + 1) / M` and `N = M * q_last`. Then `0 < c_last`,
   `n * c_last < q_last`, and setting `e p = N / q p` for `p ∈ Q` and `e q_last = c_last * M`
   gives `∑ p ∈ insert q_last Q, e p = N + 1` with every `e p < N / n`.
5. For every `k ∈ [1, n]`, `k ∣ N`, `N / k` has the exact same prime support as `N`,
   every `e p < N / k`, and CRT identifies `spectralBasis (N / k) = (insert q_last Q).image e`,
   whose sum is `N + 1 = k * (N / k) + 1`.
-/

namespace OMA.P_oeis_a335081

open OMA.S_oeis_a335081

private lemma prod_dvd_of_pairwise_coprime {ι : Type*} {s : Finset ι} {f : ι → ℕ} {m : ℕ}
    (hcop : (s : Set ι).Pairwise (fun i j => Nat.Coprime (f i) (f j)))
    (hdvd : ∀ i ∈ s, f i ∣ m) : (∏ i ∈ s, f i) ∣ m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_s : (s : Set ι).Pairwise (fun i j => Nat.Coprime (f i) (f j)) :=
      hcop.mono (by simp)
    have h1 : f a ∣ m := hdvd a (Finset.mem_insert_self a s)
    have h2 : (∏ i ∈ s, f i) ∣ m := ih hcop_s (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    have h3 : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right (fun i hi => hcop (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi)))
    exact h3.mul_dvd_of_dvd_of_dvd h1 h2

private lemma modEq_of_pairwise_coprime {ι : Type*} {s : Finset ι} {f : ι → ℕ} {x y : ℕ}
    (hcop : (s : Set ι).Pairwise (fun i j => Nat.Coprime (f i) (f j)))
    (hmod : ∀ i ∈ s, x ≡ y [MOD f i]) : x ≡ y [MOD ∏ i ∈ s, f i] := by
  wlog hle : x ≤ y generalizing x y
  · exact (this (fun i hi => (hmod i hi).symm) (le_of_not_ge hle)).symm
  rw [Nat.modEq_iff_dvd' hle]
  exact prod_dvd_of_pairwise_coprime hcop (fun i hi => (Nat.modEq_iff_dvd' hle).mp (hmod i hi))

private lemma prime_pow_idempotent_dichotomy {p b x : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    (hidem : p ^ b ∣ x * x - x) : x % p ^ b = 0 ∨ x % p ^ b = 1 := by
  by_cases hx0 : x = 0
  · left; simp [hx0]
  have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx0
  have hmul : x * x - x = x * (x - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hmul] at hidem
  have hcop : Nat.Coprime x (x - 1) := by
    have hsub : x = (x - 1) + 1 := (Nat.sub_add_cancel hx1).symm
    rw [hsub]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (x - 1))
  have hdiv : p ^ b ∣ x ∨ p ^ b ∣ x - 1 := by
    by_cases hp_x : p ∣ x
    · left
      have hcop2 : Nat.Coprime (p ^ b) (x - 1) := by
        apply Nat.Coprime.pow_left
        rw [hp.coprime_iff_not_dvd]
        intro hp_x1
        have h1 : p ∣ x - (x - 1) := Nat.dvd_sub hp_x hp_x1
        have h2 : x - (x - 1) = 1 := by omega
        rw [h2] at h1
        exact hp.not_dvd_one h1
      exact hcop2.dvd_of_dvd_mul_right hidem
    · right
      have hcop1 : Nat.Coprime (p ^ b) x :=
        Nat.Coprime.pow_left b (hp.coprime_iff_not_dvd.mpr hp_x)
      exact hcop1.dvd_of_dvd_mul_left hidem
  rcases hdiv with h1 | h2
  · left; exact Nat.mod_eq_zero_of_dvd h1
  · right
    have hgt1 : 1 < p ^ b := one_lt_pow₀ hp.one_lt (by omega)
    have hmod : x ≡ 1 [MOD p ^ b] := ((Nat.modEq_iff_dvd' hx1).mpr h2).symm
    rw [Nat.ModEq, Nat.mod_eq_of_lt hgt1] at hmod
    exact hmod

private lemma exists_prime_tail_sum_ge (n : ℕ) (B : ℚ) :
    ∃ m : ℕ, 2 * n ≤ m ∧ B ≤ ∑ p ∈ (Finset.Icc (2 * n + 1) m).filter Nat.Prime, (1 : ℚ) / p := by
  by_contra h
  push Not at h
  have hbound : ∀ t : Finset ℕ,
      ∑ k ∈ t, Set.indicator {p : ℕ | p.Prime} (fun j : ℕ => (1 : ℝ) / j) k ≤
        (2 * n + 1 : ℝ) + (B : ℝ) := by
    intro t
    set M := max (2 * n) (t.sup id)
    have hsub : t ⊆ Finset.range (M + 1) := by
      intro x hx
      rw [Finset.mem_range]
      have hxle : x ≤ t.sup id := Finset.le_sup (f := id) hx
      omega
    have hnonneg : ∀ k : ℕ, 0 ≤ Set.indicator {p : ℕ | p.Prime} (fun j : ℕ => (1 : ℝ) / j) k := by
      intro k
      by_cases hk : k ∈ {p : ℕ | p.Prime}
      · simp [Set.indicator_of_mem hk]
      · simp [Set.indicator_of_notMem hk]
    have hle1 : ∑ k ∈ t, Set.indicator {p : ℕ | p.Prime} (fun j : ℕ => (1 : ℝ) / j) k ≤
        ∑ k ∈ Finset.range (M + 1),
          Set.indicator {p : ℕ | p.Prime} (fun j : ℕ => (1 : ℝ) / j) k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hnonneg k)
    have hsplit : Finset.range (M + 1) =
        Finset.range (2 * n + 1) ∪ Finset.Icc (2 * n + 1) M := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range (2 * n + 1)) (Finset.Icc (2 * n + 1) M) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_Icc] at hk2
      omega
    rw [hsplit, Finset.sum_union hdisj] at hle1
    have hhead : ∑ k ∈ Finset.range (2 * n + 1),
        Set.indicator {p : ℕ | p.Prime} (fun j : ℕ => (1 : ℝ) / j) k ≤ (2 * n + 1 : ℝ) := by
      calc ∑ k ∈ Finset.range (2 * n + 1),
            Set.indicator {p : ℕ | p.Prime} (fun j : ℕ => (1 : ℝ) / j) k
          ≤ ∑ _k ∈ Finset.range (2 * n + 1), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro k _
            by_cases hk : k.Prime
            · simp only [Set.indicator_of_mem (show k ∈ {p : ℕ | p.Prime} from hk)]
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.one_le
              exact div_le_one_of_le₀ hk1 (by positivity)
            · simp [Set.indicator_of_notMem (show k ∉ {p : ℕ | p.Prime} from hk)]
        _ = (2 * n + 1 : ℝ) := by simp
    have htail : ∑ k ∈ Finset.Icc (2 * n + 1) M,
        Set.indicator {p : ℕ | p.Prime} (fun j : ℕ => (1 : ℝ) / j) k ≤ (B : ℝ) := by
      have heq : ∑ k ∈ Finset.Icc (2 * n + 1) M,
          Set.indicator {p : ℕ | p.Prime} (fun j : ℕ => (1 : ℝ) / j) k =
          ((∑ p ∈ (Finset.Icc (2 * n + 1) M).filter Nat.Prime, (1 : ℚ) / p : ℚ) : ℝ) := by
        rw [Rat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        by_cases hk : k.Prime
        · simp [hk]
        · simp [hk]
      rw [heq]
      have hM : 2 * n ≤ M := le_max_left _ _
      exact_mod_cast (h M hM).le
    linarith
  have hsum : Summable (Set.indicator {p : ℕ | p.Prime} (fun j : ℕ => (1 : ℝ) / j)) := by
    refine summable_of_sum_le (fun k => ?_) hbound
    by_cases hk : k.Prime
    · simp [Set.indicator_of_mem (show k ∈ {p : ℕ | p.Prime} from hk)]
    · simp [Set.indicator_of_notMem (show k ∉ {p : ℕ | p.Prime} from hk)]
  exact not_summable_one_div_on_primes hsum

private lemma case_ge_two (n : ℕ) (hn : 2 ≤ n) : ∃ N : ℕ, IsospectralChain n N := by
  classical
  set P₀ : Finset ℕ := (Finset.Icc 1 n).filter Nat.Prime
  let exp0 : ℕ := 2 * n * n
  let headSum : ℚ := ∑ p ∈ P₀, (1 : ℚ) / (p ^ exp0 : ℕ)
  have hexp0_pos : 1 ≤ exp0 := by
    dsimp [exp0]; nlinarith
  have hhead_le : headSum ≤ (1 : ℚ) / (2 * n) := by
    have hcard : P₀.card ≤ n := by
      calc P₀.card ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
        _ = n := by simp
    have hterm : ∀ p ∈ P₀, (1 : ℚ) / (p ^ exp0 : ℕ) ≤ (1 : ℚ) / (2 * n * n) := by
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : 2 ≤ p := hpr.two_le
      have hpow : 2 * n * n < p ^ exp0 := by
        calc 2 * n * n = exp0 := rfl
          _ < 2 ^ exp0 := Nat.lt_two_pow_self
          _ ≤ p ^ exp0 := Nat.pow_le_pow_left hp2 exp0
      have hpowQ : ((2 * n * n : ℕ) : ℚ) ≤ (p ^ exp0 : ℕ) := by exact_mod_cast hpow.le
      have hposQ : (0 : ℚ) < ((2 * n * n : ℕ) : ℚ) := by positivity
      have := one_div_le_one_div_of_le hposQ hpowQ
      simpa [Nat.cast_mul, Nat.cast_ofNat] using this
    calc headSum ≤ ∑ _p ∈ P₀, (1 : ℚ) / (2 * n * n) := Finset.sum_le_sum hterm
      _ = (P₀.card : ℚ) * ((1 : ℚ) / (2 * n * n)) := by simp
      _ ≤ (n : ℚ) * ((1 : ℚ) / (2 * n * n)) := by gcongr
      _ = (1 : ℚ) / (2 * n) := by
        have hn0 : (n : ℚ) ≠ 0 := by positivity
        field_simp
  let F : ℕ → ℚ := fun m =>
    headSum + ∑ p ∈ (Finset.Icc (2 * n + 1) m).filter Nat.Prime, (1 : ℚ) / p
  have hF_base : F (2 * n) < 1 := by
    have hval : F (2 * n) = headSum := by simp [F]
    rw [hval]
    have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn
    have h1 : (1 : ℚ) / (2 * n) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hex_ge1 : ∃ m : ℕ, 2 * n ≤ m ∧ (1 : ℚ) ≤ F m := by
    obtain ⟨m, hm, hBm⟩ := exists_prime_tail_sum_ge n (1 - headSum)
    exact ⟨m, hm, by dsimp [F]; linarith⟩
  let m₀ := Nat.find hex_ge1
  have hm₀_spec : 2 * n ≤ m₀ ∧ (1 : ℚ) ≤ F m₀ := Nat.find_spec hex_ge1
  have hm₀_gt : 2 * n < m₀ := by
    rcases lt_or_eq_of_le hm₀_spec.1 with hlt | heq
    · exact hlt
    · exfalso; rw [← heq] at hm₀_spec; linarith [hm₀_spec.2, hF_base]
  set m₁ := m₀ - 1 with hm₁_def
  have hm₁_ge : 2 * n ≤ m₁ := by omega
  have hm₁_succ : m₁ + 1 = m₀ := by omega
  have hF_m₁_lt : F m₁ < 1 := by
    by_contra hge
    push Not at hge
    have hmin := Nat.find_min hex_ge1 (show m₁ < m₀ by omega)
    exact hmin ⟨hm₁_ge, hge⟩
  have hF_diff : F m₀ - F m₁ ≤ (1 : ℚ) / (2 * n + 1) := by
    have hsub : (Finset.Icc (2 * n + 1) m₀).filter Nat.Prime ⊆
        insert m₀ ((Finset.Icc (2 * n + 1) m₁).filter Nat.Prime) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      have hcases : x = m₀ ∨ x ≤ m₁ := by omega
      rcases hcases with rfl | hle
      · left; rfl
      · right; exact ⟨⟨hx.1.1, hle⟩, hx.2⟩
    have hnotmem : m₀ ∉ (Finset.Icc (2 * n + 1) m₁).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hsum_le : ∑ p ∈ (Finset.Icc (2 * n + 1) m₀).filter Nat.Prime, (1 : ℚ) / p ≤
        (1 : ℚ) / m₀ + ∑ p ∈ (Finset.Icc (2 * n + 1) m₁).filter Nat.Prime, (1 : ℚ) / p := by
      calc ∑ p ∈ (Finset.Icc (2 * n + 1) m₀).filter Nat.Prime, (1 : ℚ) / p
          ≤ ∑ p ∈ insert m₀ ((Finset.Icc (2 * n + 1) m₁).filter Nat.Prime), (1 : ℚ) / p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (1 : ℚ) / m₀ + ∑ p ∈ (Finset.Icc (2 * n + 1) m₁).filter Nat.Prime, (1 : ℚ) / p :=
            Finset.sum_insert hnotmem
    have hm₀_ge : ((2 * n + 1 : ℕ) : ℚ) ≤ (m₀ : ℚ) := by exact_mod_cast (show 2 * n + 1 ≤ m₀ by omega)
    have hinv : (1 : ℚ) / (m₀ : ℚ) ≤ (1 : ℚ) / (2 * n + 1) := by
      have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < ((2 * n + 1 : ℕ) : ℚ)) hm₀_ge
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using this
    dsimp [F]
    linarith
  have hF_m₁_gt : (1 : ℚ) - (1 : ℚ) / n < F m₁ := by
    have h1 : (1 : ℚ) - (1 : ℚ) / (2 * n + 1) ≤ F m₁ := by linarith [hm₀_spec.2, hF_diff]
    have h2 : (1 : ℚ) / (2 * n + 1) < (1 : ℚ) / n := by
      have hnQ : (0 : ℚ) < (n : ℚ) := by positivity
      have hlt : (n : ℚ) < 2 * (n : ℚ) + 1 := by linarith
      exact one_div_lt_one_div_of_lt hnQ hlt
    linarith
  -- Assemble the initial set of primes Q = P₀ ∪ S(m₁)
  set S₁ : Finset ℕ := (Finset.Icc (2 * n + 1) m₁).filter Nat.Prime
  set Q : Finset ℕ := P₀ ∪ S₁
  have hdisj_PS : Disjoint P₀ S₁ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
    omega
  have hQ_prime : ∀ p ∈ Q, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp <;> exact (Finset.mem_filter.mp hp).2
  let expQ : ℕ → ℕ := fun p => if p ≤ n then exp0 else 1
  let qQ : ℕ → ℕ := fun p => p ^ expQ p
  have hexpQ_pos : ∀ p ∈ Q, 1 ≤ expQ p := by
    intro p _
    dsimp [expQ]
    split_ifs <;> omega
  have hqQ_gt_n : ∀ p ∈ Q, n < qQ p := by
    intro p hp
    have hpr : p.Prime := hQ_prime p hp
    rcases Finset.mem_union.mp hp with hp0 | hp1
    · have hle : p ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp0).1).2
      have hpow : 2 * n * n < p ^ exp0 :=
        lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hpr.two_le exp0)
      dsimp [qQ, expQ]
      rw [if_pos hle]
      nlinarith
    · have hgt : 2 * n + 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
      have hnotle : ¬ p ≤ n := by omega
      dsimp [qQ, expQ]
      rw [if_neg hnotle, pow_one]
      omega
  have hqQ_pos : ∀ p ∈ Q, 0 < qQ p := fun p hp => by have := hqQ_gt_n p hp; omega
  set M : ℕ := ∏ p ∈ Q, qQ p
  have hM_pos : 0 < M := Finset.prod_pos hqQ_pos
  have hqQ_dvd_M : ∀ p ∈ Q, qQ p ∣ M := fun p hp => Finset.dvd_prod_of_mem qQ hp
  set T : ℕ := ∑ p ∈ Q, M / qQ p
  have hT_eq : (T : ℚ) = (M : ℚ) * F m₁ := by
    have hF_Q : F m₁ = ∑ p ∈ Q, (1 : ℚ) / (qQ p : ℕ) := by
      dsimp [F, headSum]
      rw [Finset.sum_union hdisj_PS]
      congr 1
      · refine Finset.sum_congr rfl (fun p hp => ?_)
        have hle : p ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        simp [qQ, expQ, hle]
      · refine Finset.sum_congr rfl (fun p hp => ?_)
        have hgt : 2 * n + 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hnotle : ¬ p ≤ n := by omega
        simp [qQ, expQ, hnotle]
    rw [hF_Q, Finset.mul_sum]
    dsimp [T]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hdvd := hqQ_dvd_M p hp
    have hpos : (qQ p : ℚ) ≠ 0 := by exact_mod_cast (hqQ_pos p hp).ne'
    rw [Nat.cast_div hdvd hpos]
    ring
  have hT_lt_M : T < M := by
    have hQ : (T : ℚ) < (M : ℚ) := by
      rw [hT_eq]
      have hMQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM_pos
      nlinarith
    exact_mod_cast hQ
  set a : ℕ := M - T with ha_def
  have ha_pos : 0 < a := by omega
  have ha_add_T : a + T = M := Nat.sub_add_cancel hT_lt_M.le
  have hna_lt_M : n * a < M := by
    have hMQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM_pos
    have hnQ : (0 : ℚ) < (n : ℚ) := by positivity
    have h1 : (M : ℚ) * ((1 : ℚ) - (1 : ℚ) / n) < (T : ℚ) := by
      rw [hT_eq]; exact mul_lt_mul_of_pos_left hF_m₁_gt hMQ
    have h2 : (n : ℚ) * ((M : ℚ) - (T : ℚ)) < (M : ℚ) := by
      have h3 : (M : ℚ) - (T : ℚ) < (M : ℚ) / (n : ℚ) := by
        have : (M : ℚ) * (1 - 1 / (n : ℚ)) = (M : ℚ) - (M : ℚ) / (n : ℚ) := by ring
        linarith
      calc (n : ℚ) * ((M : ℚ) - (T : ℚ)) < (n : ℚ) * ((M : ℚ) / (n : ℚ)) :=
            mul_lt_mul_of_pos_left h3 hnQ
        _ = (M : ℚ) := by field_simp
    have haQ : (a : ℚ) = (M : ℚ) - (T : ℚ) := by
      rw [ha_def, Nat.cast_sub hT_lt_M.le]
    have h3 : ((n * a : ℕ) : ℚ) < (M : ℚ) := by
      rw [Nat.cast_mul, haQ]; exact h2
    exact_mod_cast h3
  have ha_cop_M : Nat.Coprime a M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hr_a : r ∣ a := dvd_trans hr_dvd (Nat.gcd_dvd_left a M)
    have hr_M : r ∣ M := dvd_trans hr_dvd (Nat.gcd_dvd_right a M)
    have hr_T : r ∣ T := by
      have hsub : T = M - a := by omega
      rw [hsub]
      exact Nat.dvd_sub hr_M hr_a
    -- r divides M = ∏ p ∈ Q, p ^ expQ p, so r ∈ Q
    have hr_in_Q : r ∈ Q := by
      have hprod : ∃ p ∈ Q, r ∣ qQ p :=
        (hr_prime.prime.dvd_finsetProd_iff qQ).mp hr_M
      obtain ⟨p, hpQ, hrp⟩ := hprod
      have hr_dvd_p : r ∣ p := hr_prime.dvd_of_dvd_pow hrp
      have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime (hQ_prime p hpQ)).mp hr_dvd_p
      exact heq ▸ hpQ
    -- For every x ∈ Q with x ≠ r, r ∣ (M / qQ x)
    have hr_dvd_other : ∀ x ∈ Q.erase r, r ∣ M / qQ x := by
      intro x hx
      have hxQ : x ∈ Q := Finset.mem_of_mem_erase hx
      have hxr : x ≠ r := Finset.ne_of_mem_erase hx
      have hM_split : M = qQ x * ∏ y ∈ Q.erase x, qQ y :=
        (Finset.mul_prod_erase Q qQ hxQ).symm
      have hdiv_eq : M / qQ x = ∏ y ∈ Q.erase x, qQ y := by
        rw [hM_split, Nat.mul_div_cancel_left _ (hqQ_pos x hxQ)]
      rw [hdiv_eq]
      have hr_mem : r ∈ Q.erase x := Finset.mem_erase.mpr ⟨hxr.symm, hr_in_Q⟩
      exact dvd_trans (dvd_pow_self r (by have := hexpQ_pos r hr_in_Q; omega))
        (Finset.dvd_prod_of_mem qQ hr_mem)
    have hr_dvd_sum : r ∣ ∑ x ∈ Q.erase r, M / qQ x :=
      Finset.dvd_sum hr_dvd_other
    have hT_split : T = M / qQ r + ∑ x ∈ Q.erase r, M / qQ x :=
      (Finset.add_sum_erase Q (fun x => M / qQ x) hr_in_Q).symm
    have hr_dvd_self : r ∣ M / qQ r := by
      have hsub : M / qQ r = T - ∑ x ∈ Q.erase r, M / qQ x := by
        rw [hT_split, Nat.add_sub_cancel]
      rw [hsub]
      exact Nat.dvd_sub hr_T hr_dvd_sum
    have hM_split_r : M / qQ r = ∏ y ∈ Q.erase r, qQ y := by
      have h1 : M = qQ r * ∏ y ∈ Q.erase r, qQ y :=
        (Finset.mul_prod_erase Q qQ hr_in_Q).symm
      rw [h1, Nat.mul_div_cancel_left _ (hqQ_pos r hr_in_Q)]
    rw [hM_split_r] at hr_dvd_self
    obtain ⟨y, hy_erase, hry⟩ := (hr_prime.prime.dvd_finsetProd_iff qQ).mp hr_dvd_self
    have hyQ : y ∈ Q := Finset.mem_of_mem_erase hy_erase
    have hyr : y ≠ r := Finset.ne_of_mem_erase hy_erase
    have hr_eq_y : r = y :=
      (Nat.prime_dvd_prime_iff_eq hr_prime (hQ_prime y hyQ)).mp (hr_prime.dvd_of_dvd_pow hry)
    exact hyr hr_eq_y.symm
  -- Step 4: Dirichlet's theorem in ZMod M
  have : NeZero M := ⟨hM_pos.ne'⟩
  let u_unit : (ZMod M)ˣ := -(ZMod.unitOfCoprime a ha_cop_M)⁻¹
  have hu_isUnit : IsUnit (u_unit : ZMod M) := u_unit.isUnit
  let bound : ℕ := max M (max n m₁)
  obtain ⟨q_last, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod hu_isUnit bound
  have hq_gt_M : M < q_last := lt_of_le_of_lt (le_max_left _ _) hq_gt
  have hq_gt_n : n < q_last := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hq_gt
  have hq_gt_m₁ : m₁ < q_last := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hq_gt
  have hq_not_Q : q_last ∉ Q := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h0 | h1
    · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h0).1).2; omega
    · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2; omega
  have hM_dvd_aq1 : M ∣ a * q_last + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hq_mod]
    change ((ZMod.unitOfCoprime a ha_cop_M : (ZMod M)ˣ) : ZMod M) *
      ((-(ZMod.unitOfCoprime a ha_cop_M)⁻¹ : (ZMod M)ˣ) : ZMod M) + 1 = 0
    rw [Units.val_neg, mul_neg, Units.mul_inv, neg_add_cancel]
  set c_last : ℕ := (a * q_last + 1) / M
  have hc_mul : c_last * M = a * q_last + 1 := Nat.div_mul_cancel hM_dvd_aq1
  have hnc_lt_q : n * c_last < q_last := by
    have hmul : n * c_last * M < q_last * M := by
      calc n * c_last * M = n * (c_last * M) := by ring
        _ = n * (a * q_last + 1) := by rw [hc_mul]
        _ = (n * a) * q_last + n := by ring
        _ < (n * a) * q_last + q_last := by omega
        _ = (n * a + 1) * q_last := by ring
        _ ≤ M * q_last := Nat.mul_le_mul_right q_last (by omega)
        _ = q_last * M := by ring
    exact lt_of_mul_lt_mul_right hmul (Nat.zero_le M)
  -- Step 5: Assemble N = M * q_last and prove IsospectralChain n N
  set N : ℕ := M * q_last
  have hN_pos : 0 < N := Nat.mul_pos hM_pos hq_prime.pos
  set Q_all : Finset ℕ := insert q_last Q
  let expAll : ℕ → ℕ := fun p => if p = q_last then 1 else expQ p
  let qAll : ℕ → ℕ := fun p => p ^ expAll p
  let e : ℕ → ℕ := fun p => if p = q_last then c_last * M else (M / qQ p) * q_last
  have hQ_all_prime : ∀ p ∈ Q_all, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpQ
    · exact hq_prime
    · exact hQ_prime p hpQ
  have hexpAll_pos : ∀ p ∈ Q_all, 1 ≤ expAll p := by
    intro p hp
    dsimp [expAll]
    split_ifs
    · exact le_refl 1
    · rcases Finset.mem_insert.mp hp with h | hpQ
      · contradiction
      · exact hexpQ_pos p hpQ
  have hN_prod : N = ∏ p ∈ Q_all, qAll p := by
    rw [Finset.prod_insert hq_not_Q]
    have h1 : qAll q_last = q_last := by simp [qAll, expAll]
    have h2 : ∏ p ∈ Q, qAll p = M := by
      dsimp [M]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hne : p ≠ q_last := fun h => hq_not_Q (h ▸ hp)
      simp [qAll, expAll, hne, qQ]
    rw [h1, h2, mul_comm]
  have he_sum : ∑ p ∈ Q_all, e p = N + 1 := by
    rw [Finset.sum_insert hq_not_Q]
    have h1 : e q_last = c_last * M := by simp [e]
    have h2 : ∑ p ∈ Q, e p = T * q_last := by
      dsimp [T]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hne : p ≠ q_last := fun h => hq_not_Q (h ▸ hp)
      simp [e, hne]
    rw [h1, h2, hc_mul]
    calc a * q_last + 1 + T * q_last = (a + T) * q_last + 1 := by ring
      _ = M * q_last + 1 := by rw [ha_add_T]
      _ = N + 1 := rfl
  have hne_lt_N : ∀ p ∈ Q_all, n * e p < N := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpQ
    · simp only [e, if_true]
      calc n * (c_last * M) = (n * c_last) * M := by ring
        _ < p * M := Nat.mul_lt_mul_of_pos_right hnc_lt_q hM_pos
        _ = N := by dsimp [N]; ring
    · have hne : p ≠ q_last := fun h => hq_not_Q (h ▸ hpQ)
      simp only [e, if_neg hne]
      have hdiv_pos : 0 < M / qQ p := Nat.div_pos (Nat.le_of_dvd hM_pos (hqQ_dvd_M p hpQ)) (hqQ_pos p hpQ)
      have h1 : n * (M / qQ p) < qQ p * (M / qQ p) :=
        Nat.mul_lt_mul_of_pos_right (hqQ_gt_n p hpQ) hdiv_pos
      have h2 : qQ p * (M / qQ p) = M := Nat.mul_div_cancel' (hqQ_dvd_M p hpQ)
      rw [h2] at h1
      calc n * ((M / qQ p) * q_last) = (n * (M / qQ p)) * q_last := by ring
        _ < M * q_last := Nat.mul_lt_mul_of_pos_right h1 hq_prime.pos
        _ = N := rfl
  have hqAll_dvd_e_ne : ∀ p ∈ Q_all, ∀ r ∈ Q_all, r ≠ p → qAll r ∣ e p := by
    intro p hp r hr hrp
    rcases Finset.mem_insert.mp hp with rfl | hpQ
    · -- p = q_last, so r ∈ Q and e q_last = c_last * M
      have hrQ : r ∈ Q := by
        rcases Finset.mem_insert.mp hr with rfl | hrQ
        · exact absurd rfl hrp
        · exact hrQ
      have hqeq : qAll r = qQ r := by simp [qAll, expAll, hrp, qQ]
      simp only [e, if_true]
      rw [hqeq]
      exact dvd_mul_of_dvd_right (hqQ_dvd_M r hrQ) c_last
    · have hp_ne : p ≠ q_last := fun h => hq_not_Q (h ▸ hpQ)
      simp only [e, if_neg hp_ne]
      rcases Finset.mem_insert.mp hr with rfl | hrQ
      · have hqeq : qAll r = r := by simp [qAll, expAll]
        rw [hqeq]
        exact dvd_mul_left r _
      · have hr_ne : r ≠ q_last := fun h => hq_not_Q (h ▸ hrQ)
        have hqeq : qAll r = qQ r := by simp [qAll, expAll, hr_ne, qQ]
        rw [hqeq]
        have hM_split : M / qQ p = ∏ y ∈ Q.erase p, qQ y := by
          have h1 : M = qQ p * ∏ y ∈ Q.erase p, qQ y :=
            (Finset.mul_prod_erase Q qQ hpQ).symm
          rw [h1, Nat.mul_div_cancel_left _ (hqQ_pos p hpQ)]
        rw [hM_split]
        exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem qQ (Finset.mem_erase.mpr ⟨hrp, hrQ⟩)) _
  have he_mod_self : ∀ p ∈ Q_all, e p ≡ 1 [MOD qAll p] := by
    intro p hp
    have hq_dvd_N : qAll p ∣ N := by
      rw [hN_prod]; exact Finset.dvd_prod_of_mem qAll hp
    have hsum_other : qAll p ∣ ∑ x ∈ Q_all.erase p, e x := by
      refine Finset.dvd_sum (fun x hx => ?_)
      exact hqAll_dvd_e_ne x (Finset.mem_of_mem_erase hx) p hp (Finset.ne_of_mem_erase hx).symm
    have hsplit : e p + ∑ x ∈ Q_all.erase p, e x = N + 1 := by
      rw [Finset.add_sum_erase Q_all e hp, he_sum]
    have h1 : e p + ∑ x ∈ Q_all.erase p, e x ≡ e p + 0 [MOD qAll p] :=
      Nat.ModEq.add_left (e p) (Nat.modEq_zero_iff_dvd.mpr hsum_other)
    have h2 : N + 1 ≡ 0 + 1 [MOD qAll p] :=
      Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr hq_dvd_N)
    rw [hsplit, add_zero] at h1
    rw [zero_add] at h2
    exact h1.symm.trans h2
  have he_inj : Set.InjOn e Q_all := by
    intro p1 hp1 p2 hp2 heq
    by_contra hne
    have h0 : qAll p1 ∣ e p2 := hqAll_dvd_e_ne p2 hp2 p1 hp1 hne
    rw [← heq] at h0
    have h1 : e p1 ≡ 1 [MOD qAll p1] := he_mod_self p1 hp1
    have h2 : 0 ≡ 1 [MOD qAll p1] := (Nat.modEq_zero_iff_dvd.mpr h0).symm.trans h1
    have hgt1 : 1 < qAll p1 := by
      have hpr := hQ_all_prime p1 hp1
      have hpos := hexpAll_pos p1 hp1
      exact one_lt_pow₀ hpr.one_lt (by omega)
    rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hgt1] at h2
    omega
  -- Compute N.factorization explicitly
  have hN_fact : ∀ p : ℕ, N.factorization p = if p ∈ Q_all then expAll p else 0 := by
    intro p
    rw [hN_prod, Nat.factorization_prod (fun x hx => pow_ne_zero _ (hQ_all_prime x hx).ne_zero)]
    rw [Finsupp.finsetSum_apply]
    by_cases hp : p ∈ Q_all
    · rw [if_pos hp]
      rw [Finset.sum_eq_single p]
      · rw [Nat.factorization_pow, Finsupp.smul_apply,
          smul_eq_mul, (hQ_all_prime p hp).factorization_self, mul_one]
      · intro b hb hbp
        rw [Nat.factorization_pow, Finsupp.smul_apply,
          smul_eq_mul, (hQ_all_prime b hb).factorization, Finsupp.single_eq_of_ne hbp.symm, mul_zero]
      · intro hnot; exact absurd hp hnot
    · rw [if_neg hp]
      refine Finset.sum_eq_zero (fun b hb => ?_)
      have hbp : b ≠ p := fun h => hp (h ▸ hb)
      rw [Nat.factorization_pow, Finsupp.smul_apply,
        smul_eq_mul, (hQ_all_prime b hb).factorization, Finsupp.single_eq_of_ne hbp.symm, mul_zero]
  -- Now prove IsospectralChain n N!
  refine ⟨N, ?_⟩
  have hbasis_eq : ∀ k ∈ Finset.Icc 1 n,
      k ∣ N ∧ spectralBasis (N / k) = Q_all.image e := by
    intro k hk
    have hk_ge1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_le_n : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hk_pos : 0 < k := by omega
    have hk_fact_lt : ∀ p : ℕ, k.factorization p < N.factorization p ∨ k.factorization p = 0 := by
      intro p
      by_cases hkp : k.factorization p = 0
      · right; exact hkp
      · left
        have hp_mem : p ∈ k.factorization.support := Finsupp.mem_support_iff.mpr hkp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_dvd_k : p ∣ k := Nat.dvd_of_mem_primeFactors hp_mem
        have hp_le_n : p ≤ n := le_trans (Nat.le_of_dvd hk_pos hp_dvd_k) hk_le_n
        have hp_in_P0 : p ∈ P₀ := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp_le_n⟩, hp_prime⟩
        have hp_in_Q : p ∈ Q := Finset.mem_union_left S₁ hp_in_P0
        have hp_in_Qall : p ∈ Q_all := Finset.mem_insert_of_mem hp_in_Q
        have hp_ne_qlast : p ≠ q_last := fun h => hq_not_Q (h ▸ hp_in_Q)
        rw [hN_fact p, if_pos hp_in_Qall]
        dsimp [expAll, expQ]
        rw [if_neg hp_ne_qlast, if_pos hp_le_n]
        have hpow_le_k : p ^ k.factorization p ≤ k :=
          Nat.le_of_dvd hk_pos (Nat.ordProj_dvd k p)
        have hpow_lt : p ^ k.factorization p < p ^ exp0 := by
          have h1 : 2 * n * n < p ^ exp0 :=
            lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp_prime.two_le exp0)
          nlinarith
        exact (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mp hpow_lt
    have hk_dvd_N : k ∣ N := by
      rw [← Nat.factorization_le_iff_dvd hk_pos.ne' hN_pos.ne']
      intro p
      rcases hk_fact_lt p with hlt | h0
      · exact hlt.le
      · rw [h0]; exact Nat.zero_le _
    refine ⟨hk_dvd_N, ?_⟩
    set N' := N / k
    have hN'_mul : k * N' = N := Nat.mul_div_cancel' hk_dvd_N
    have hN'_pos : 0 < N' := Nat.div_pos (Nat.le_of_dvd hN_pos hk_dvd_N) hk_pos
    have hN'_fact : ∀ p : ℕ, N'.factorization p = N.factorization p - k.factorization p := by
      intro p
      have h1 : N.factorization = k.factorization + N'.factorization := by
        rw [← hN'_mul, Nat.factorization_mul hk_pos.ne' hN'_pos.ne']
      have h2 := congrArg (fun f => f p) h1
      simp only [Finsupp.add_apply] at h2
      omega
    have hN'_supp : N'.factorization.support = Q_all := by
      ext p
      rw [Finsupp.mem_support_iff, hN'_fact p]
      by_cases hp : p ∈ Q_all
      · constructor
        · intro _; exact hp
        · intro _
          rcases hk_fact_lt p with hlt | h0
          · omega
          · rw [h0, Nat.sub_zero, hN_fact p, if_pos hp]
            have := hexpAll_pos p hp; omega
      · constructor
        · intro hne
          rw [hN_fact p, if_neg hp] at hne
          omega
        · intro h; exact absurd h hp
    have hN'_prod : ∏ r ∈ Q_all, r ^ N'.factorization r = N' := by
      rw [← hN'_supp]
      exact Nat.prod_factorization_pow_eq_self hN'_pos.ne'
    have hN'_cop : (Q_all : Set ℕ).Pairwise (fun r1 r2 =>
        Nat.Coprime (r1 ^ N'.factorization r1) (r2 ^ N'.factorization r2)) := by
      intro r1 hr1 r2 hr2 hne
      apply Nat.Coprime.pow
      exact (Nat.coprime_primes (hQ_all_prime r1 hr1) (hQ_all_prime r2 hr2)).mpr hne
    have hN'_pow_dvd_qAll : ∀ r ∈ Q_all, r ^ N'.factorization r ∣ qAll r := by
      intro r hr
      dsimp [qAll]
      apply Nat.pow_dvd_pow
      rw [hN'_fact r, hN_fact r, if_pos hr]
      exact Nat.sub_le _ _
    have hN'_pow_gt1 : ∀ r ∈ Q_all, 1 < r ^ N'.factorization r := by
      intro r hr
      have hpos : 0 < N'.factorization r := by
        have : r ∈ N'.factorization.support := hN'_supp ▸ hr
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp this)
      exact one_lt_pow₀ (hQ_all_prime r hr).one_lt hpos.ne'
    have he_lt_N' : ∀ p ∈ Q_all, e p < N' := by
      intro p hp
      have h1 : k * e p < k * N' := by
        calc k * e p ≤ n * e p := Nat.mul_le_mul_right (e p) hk_le_n
          _ < N := hne_lt_N p hp
          _ = k * N' := hN'_mul.symm
      exact lt_of_mul_lt_mul_left h1 (Nat.zero_le k)
    ext x
    simp only [spectralBasis, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx_lt, hx_lt', hx_idem, hx_card⟩
      rw [hN'_supp] at hx_card
      obtain ⟨p, hp_filt⟩ := Finset.card_eq_one.mp hx_card
      have hp_mem : p ∈ Q_all.filter (fun r => x % r ^ N'.factorization r = 1) := by
        rw [hp_filt]; exact Finset.mem_singleton_self p
      have hp_Q : p ∈ Q_all := (Finset.mem_filter.mp hp_mem).1
      have hp_mod1 : x % p ^ N'.factorization p = 1 := (Finset.mem_filter.mp hp_mem).2
      have hx_le_mul : x ≤ x * x := Nat.le_mul_self x
      have hN'_dvd_idem : N' ∣ x * x - x := (Nat.modEq_iff_dvd' hx_le_mul).mp hx_idem.symm
      have hmod_all : ∀ r ∈ Q_all, x ≡ e p [MOD r ^ N'.factorization r] := by
        intro r hr
        by_cases hrp : r = p
        · subst hrp
          have h1 : e r ≡ 1 [MOD r ^ N'.factorization r] :=
            (he_mod_self r hr).of_dvd (hN'_pow_dvd_qAll r hr)
          have h2 : x ≡ 1 [MOD r ^ N'.factorization r] := by
            rw [Nat.ModEq, hp_mod1, Nat.mod_eq_of_lt (hN'_pow_gt1 r hr)]
          exact h2.trans h1.symm
        · have hr_not1 : x % r ^ N'.factorization r ≠ 1 := by
            intro h1
            have : r ∈ Q_all.filter (fun q => x % q ^ N'.factorization q = 1) :=
              Finset.mem_filter.mpr ⟨hr, h1⟩
            rw [hp_filt, Finset.mem_singleton] at this
            exact hrp this
          have hr_dvd_N' : r ^ N'.factorization r ∣ N' := Nat.ordProj_dvd N' r
          have hr_dvd_idem : r ^ N'.factorization r ∣ x * x - x :=
            dvd_trans hr_dvd_N' hN'_dvd_idem
          have hr_b_pos : 1 ≤ N'.factorization r := by
            have : r ∈ N'.factorization.support := hN'_supp ▸ hr
            exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp this)
          rcases prime_pow_idempotent_dichotomy (hQ_all_prime r hr) hr_b_pos hr_dvd_idem with h0 | h1
          · have he0 : r ^ N'.factorization r ∣ e p :=
              dvd_trans (hN'_pow_dvd_qAll r hr) (hqAll_dvd_e_ne p hp_Q r hr hrp)
            rw [Nat.ModEq, h0, Nat.mod_eq_zero_of_dvd he0]
          · exact absurd h1 hr_not1
      have hmod_N' : x ≡ e p [MOD N'] := by
        rw [← hN'_prod]
        exact modEq_of_pairwise_coprime hN'_cop hmod_all
      rw [Nat.ModEq, Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt (he_lt_N' p hp_Q)] at hmod_N'
      exact ⟨p, hp_Q, hmod_N'.symm⟩
    · rintro ⟨p, hp_Q, rfl⟩
      have hlt : e p < N' := he_lt_N' p hp_Q
      refine ⟨hlt, hlt, ?_, ?_⟩
      · -- e p * e p ≡ e p [MOD N']
        rw [← hN'_prod]
        apply modEq_of_pairwise_coprime hN'_cop
        intro r hr
        by_cases hrp : r = p
        · subst hrp
          have h1 : e r ≡ 1 [MOD r ^ N'.factorization r] :=
            (he_mod_self r hr).of_dvd (hN'_pow_dvd_qAll r hr)
          exact (h1.mul h1).trans (by simpa using h1.symm)
        · have h0 : r ^ N'.factorization r ∣ e p :=
            dvd_trans (hN'_pow_dvd_qAll r hr) (hqAll_dvd_e_ne p hp_Q r hr hrp)
          have hmod0 : e p ≡ 0 [MOD r ^ N'.factorization r] := Nat.modEq_zero_iff_dvd.mpr h0
          exact (hmod0.mul hmod0).trans (by simpa using hmod0.symm)
      · -- filter card = 1
        rw [hN'_supp]
        have hfilt : Q_all.filter (fun r => e p % r ^ N'.factorization r = 1) = {p} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hr, hmod1⟩
            by_contra hrp
            have h0 : r ^ N'.factorization r ∣ e p :=
              dvd_trans (hN'_pow_dvd_qAll r hr) (hqAll_dvd_e_ne p hp_Q r hr hrp)
            rw [Nat.mod_eq_zero_of_dvd h0] at hmod1
            omega
          · rintro rfl
            refine ⟨hp_Q, ?_⟩
            have h1 : e r ≡ 1 [MOD r ^ N'.factorization r] :=
              (he_mod_self r hp_Q).of_dvd (hN'_pow_dvd_qAll r hp_Q)
            rw [Nat.ModEq, Nat.mod_eq_of_lt (hN'_pow_gt1 r hp_Q)] at h1
            exact h1
        rw [hfilt, Finset.card_singleton]
  intro k hk
  have hk_pair := hbasis_eq k hk
  have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
  have h1_pair := hbasis_eq 1 h1_mem
  have hbasis_N : spectralBasis N = Q_all.image e := by
    simpa using h1_pair.2
  refine ⟨hk_pair.1, hk_pair.2.trans hbasis_N.symm, ?_⟩
  unfold HasIndex spectralSum
  rw [hk_pair.2, Finset.sum_image he_inj, he_sum]
  have hmul : k * (N / k) = N := Nat.mul_div_cancel' hk_pair.1
  omega

end OMA.P_oeis_a335081

theorem OMA.solution : type_of% @OMA.S_oeis_a335081.main := by
  intro n hn
  by_cases h1 : n = 1
  · subst h1
    obtain ⟨N, hN⟩ := OMA.P_oeis_a335081.case_ge_two 2 (by omega)
    exact ⟨N, fun k hk => hN k (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hk).1, le_trans (Finset.mem_Icc.mp hk).2 (by omega)⟩)⟩
  · exact OMA.P_oeis_a335081.case_ge_two n (by omega)

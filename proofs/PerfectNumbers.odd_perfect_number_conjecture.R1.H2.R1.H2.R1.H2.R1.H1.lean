import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `PerfectNumbers.odd_perfect_number_conjecture.R1.H2.R1.H2.R1.H2.R1.H1`

Proves Norton's (1960) sharp bound: every perfect number `n` with `7 ≤ Nat.minFac n` has at least
`15` distinct prime factors. Indeed, `2 = σ(n) / n < ∏_{p ∣ n} p / (p - 1)`, while the ordered
prime factors of `n` dominate the first `14` primes `≥ 7` (`7, 11, ..., 59`), whose Euler-factor
product is `95993978542907 / 48157949952000 < 2`.
-/

private def nortonPrime : ℕ → ℕ
  | 0 => 7
  | 1 => 11
  | 2 => 13
  | 3 => 17
  | 4 => 19
  | 5 => 23
  | 6 => 29
  | 7 => 31
  | 8 => 37
  | 9 => 41
  | 10 => 43
  | 11 => 47
  | 12 => 53
  | _ => 59

private lemma next_nortonPrime {m p : ℕ} (hm : m < 13) (hp : p.Prime)
    (hgt : nortonPrime m < p) : nortonPrime (m + 1) ≤ p := by
  by_contra hlt
  have hlt' : p < nortonPrime (m + 1) := Nat.lt_of_not_ge hlt
  interval_cases m <;>
    (simp only [nortonPrime] at hgt hlt'; interval_cases p <;> norm_num at hp)

private lemma nortonPrime_ge_seven (j : ℕ) : 7 ≤ nortonPrime j := by
  rcases lt_or_ge j 13 with h | h
  · interval_cases j <;> decide
  · match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => omega
    | k + 13 =>
      have : nortonPrime (k + 13) = 59 := rfl
      omega

private lemma prime_ratio_antitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℚ) / ((b : ℚ) - 1) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
  have ha1 : (0 : ℚ) < (a : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    linarith
  have hb1 : (0 : ℚ) < (b : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast (ha.trans hab)
    linarith
  rw [div_le_div_iff₀ hb1 ha1]
  have habq : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  nlinarith

private lemma geom_sum_div_pow_lt {p e : ℕ} (hp : 2 ≤ p) :
    ((∑ k ∈ Finset.range (e + 1), p ^ k : ℕ) : ℚ) / ((p ^ e : ℕ) : ℚ) <
      (p : ℚ) / ((p : ℚ) - 1) := by
  have hpq : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpe : (0 : ℚ) < ((p ^ e : ℕ) : ℚ) := by
    have : 0 < p ^ e := pow_pos (by omega) e
    exact_mod_cast this
  rw [div_lt_div_iff₀ hpe hp1]
  have hgeom : (∑ k ∈ Finset.range (e + 1), (p : ℚ) ^ k) * ((p : ℚ) - 1) =
      (p : ℚ) ^ (e + 1) - 1 := geom_sum_mul (p : ℚ) (e + 1)
  have hcast : ((∑ k ∈ Finset.range (e + 1), p ^ k : ℕ) : ℚ) =
      ∑ k ∈ Finset.range (e + 1), (p : ℚ) ^ k := by
    push_cast
    rfl
  rw [hcast, hgeom]
  push_cast
  rw [pow_succ']
  linarith

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hperf hmin
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hn_ne1 : n ≠ 1 := by
    intro h1
    have hsum : ∑ d ∈ n.properDivisors, d = n := hperf.1
    rw [h1] at hsum
    norm_num at hsum
  have h1n : 1 < n := by omega
  have hne_pf : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr h1n
  have hsigma : ∑ d ∈ n.divisors, d = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hprod_n : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn_ne
  have htwo_lt : (2 : ℚ) < ∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have hratio : (2 : ℚ) =
        ∏ p ∈ n.primeFactors,
          ((∑ k ∈ Finset.range (n.factorization p + 1), p ^ k : ℕ) : ℚ) /
            ((p ^ n.factorization p : ℕ) : ℚ) := by
      rw [Finset.prod_div_distrib]
      have hnum : (∏ p ∈ n.primeFactors,
          ((∑ k ∈ Finset.range (n.factorization p + 1), p ^ k : ℕ) : ℚ)) = (2 * n : ℚ) := by
        rw [← Nat.cast_prod, ← Nat.sum_divisors hn_ne, hsigma]
        push_cast
        rfl
      have hden : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
        rw [← Nat.cast_prod, hprod_n]
      rw [hnum, hden]
      have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn_ne
      field_simp [hnq]
    rw [hratio]
    refine Finset.prod_lt_prod_of_nonempty ?_ ?_ hne_pf
    · intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hnum_pos : (0 : ℚ) < ((∑ k ∈ Finset.range (n.factorization p + 1), p ^ k : ℕ) : ℚ) := by
        have h1 : 1 ≤ ∑ k ∈ Finset.range (n.factorization p + 1), p ^ k := by
          rw [Finset.sum_range_succ']
          simp
        exact_mod_cast (by omega : 0 < ∑ k ∈ Finset.range (n.factorization p + 1), p ^ k)
      have hden_pos : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := by
        exact_mod_cast (pow_pos hp_prime.pos (n.factorization p))
      exact div_pos hnum_pos hden_pos
    · intro p hp
      exact geom_sum_div_pow_lt (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra hlt15
  have hk14 : n.primeFactors.card ≤ 14 := by omega
  set k : ℕ := n.primeFactors.card
  let e : Fin k ≃o n.primeFactors := n.primeFactors.orderIsoOfFin rfl
  have hdom : ∀ i : Fin k, nortonPrime i.1 ≤ (e i).1 := by
    intro ⟨m, hm⟩
    induction m with
    | zero =>
      have hp_mem : (e ⟨0, hm⟩).1 ∈ n.primeFactors := (e ⟨0, hm⟩).2
      have hp_prime : (e ⟨0, hm⟩).1.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd : (e ⟨0, hm⟩).1 ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
      have hle : Nat.minFac n ≤ (e ⟨0, hm⟩).1 := Nat.minFac_le_of_dvd hp_prime.two_le hp_dvd
      change 7 ≤ (e ⟨0, hm⟩).1
      omega
    | succ m ih =>
      have hm_lt : m < k := by omega
      have hprev : nortonPrime m ≤ (e ⟨m, hm_lt⟩).1 := ih hm_lt
      have hlt_fin : (⟨m, hm_lt⟩ : Fin k) < ⟨m + 1, hm⟩ := Nat.lt_succ_self m
      have hlt_val : (e ⟨m, hm_lt⟩).1 < (e ⟨m + 1, hm⟩).1 := e.strictMono hlt_fin
      have hp_prime : (e ⟨m + 1, hm⟩).1.Prime :=
        Nat.prime_of_mem_primeFactors (e ⟨m + 1, hm⟩).2
      exact next_nortonPrime (by omega) hp_prime (lt_of_le_of_lt hprev hlt_val)
  have hprod_eq :
      ∏ p ∈ n.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
        ∏ i : Fin k, (((e i).1 : ℚ) / (((e i).1 : ℚ) - 1)) := by
    symm
    refine Finset.prod_bij (fun (i : Fin k) _ => (e i).1)
      (fun i _ => (e i).2) ?_ ?_ (fun _ _ => rfl)
    · intro i₁ _ i₂ _ h
      exact e.injective (Subtype.ext h)
    · intro p hp
      exact ⟨e.symm ⟨p, hp⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)⟩
  have hprod_le_fin :
      ∏ i : Fin k, (((e i).1 : ℚ) / (((e i).1 : ℚ) - 1)) ≤
        ∏ i : Fin k, ((nortonPrime i.1 : ℚ) / ((nortonPrime i.1 : ℚ) - 1)) := by
    refine Finset.prod_le_prod ?_ ?_
    · intro i _
      have hp2 : 2 ≤ (e i).1 := (Nat.prime_of_mem_primeFactors (e i).2).two_le
      have hpq : (2 : ℚ) ≤ ((e i).1 : ℚ) := by exact_mod_cast hp2
      exact div_nonneg (by linarith) (by linarith)
    · intro i _
      exact prime_ratio_antitone (by have := nortonPrime_ge_seven i.1; omega) (hdom i)
  have hprod_range :
      ∏ i : Fin k, ((nortonPrime i.1 : ℚ) / ((nortonPrime i.1 : ℚ) - 1)) =
        ∏ j ∈ Finset.range k, ((nortonPrime j : ℚ) / ((nortonPrime j : ℚ) - 1)) :=
    Fin.prod_univ_eq_prod_range (fun j => (nortonPrime j : ℚ) / ((nortonPrime j : ℚ) - 1)) k
  have hprod_14 :
      ∏ j ∈ Finset.range k, ((nortonPrime j : ℚ) / ((nortonPrime j : ℚ) - 1)) ≤
        ∏ j ∈ Finset.range 14, ((nortonPrime j : ℚ) / ((nortonPrime j : ℚ) - 1)) := by
    rw [← Finset.prod_sdiff (Finset.range_mono hk14)]
    have hge1 : (1 : ℚ) ≤
        ∏ j ∈ Finset.range 14 \ Finset.range k,
          ((nortonPrime j : ℚ) / ((nortonPrime j : ℚ) - 1)) := by
      refine Finset.one_le_prod (fun j _ => ?_)
      have hj7 : (7 : ℚ) ≤ (nortonPrime j : ℚ) := by exact_mod_cast nortonPrime_ge_seven j
      rw [one_le_div (by linarith)]
      linarith
    have hnonneg : (0 : ℚ) ≤
        ∏ j ∈ Finset.range k, ((nortonPrime j : ℚ) / ((nortonPrime j : ℚ) - 1)) := by
      refine Finset.prod_nonneg (fun j _ => ?_)
      have hj7 : (7 : ℚ) ≤ (nortonPrime j : ℚ) := by exact_mod_cast nortonPrime_ge_seven j
      exact div_nonneg (by linarith) (by linarith)
    nlinarith
  have hbound :
      ∏ j ∈ Finset.range 14, ((nortonPrime j : ℚ) / ((nortonPrime j : ℚ) - 1)) < 2 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, nortonPrime]
    norm_num
  linarith [htwo_lt, hprod_eq, hprod_le_fin, hprod_range, hprod_14, hbound]

import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `TwinPrimes.twin_primes.R2.H1.R1.H1`

We prove the three steps bridging the normalized `Nat.factorization` Kuhn sum on `p ∈ [59049, X]`
(`p % 6 = 5`) to `OMA.R_TwinPrimes_twin_primes_R2.H1`:
1. `list_count_filter_of_true` + `filter_primeFactorsList_length_eq_sum_factorization`: for every
   `m, B : ℕ`, `((m.primeFactorsList.filter (fun q => decide (q ^ 5 ≤ B))).length)` equals
   `∑ q ∈ m.primeFactors.filter (fun q => q ^ 5 ≤ B), m.factorization q`.
2. `rough_prime_mod_six_eq_five`: every prime `p ≥ 59049 = 3 ^ 10` such that all prime factors `q`
   of `p + 2` satisfy `p < q ^ 10` satisfies `p % 6 = 5`.
3. Splitting `[32, X] = [32, 59048] ∪ [59049, X]` for `X ≥ 59049` and absorbing the fixed finite
   prefix sum using `(c - 13 / 10) * log (log X) → +∞`.
-/

private lemma list_count_filter_of_true (xs : List ℕ) (b : ℕ → Bool) (q : ℕ) (hq : b q = true) :
    (xs.filter b).count q = xs.count q := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filter_cons]
    by_cases haq : a = q
    · rw [haq, hq]
      simp only [↓reduceIte, List.count_cons_self, ih]
    · cases hba : b a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.count_cons_of_ne (by omega), ih]
      · simp only [↓reduceIte]
        rw [List.count_cons_of_ne (by omega), List.count_cons_of_ne (by omega), ih]

private lemma filter_primeFactorsList_length_eq_sum_factorization (m B : ℕ) :
    (m.primeFactorsList.filter (fun q => decide (q ^ 5 ≤ B))).length =
      ∑ q ∈ m.primeFactors.filter (fun q => q ^ 5 ≤ B), m.factorization q := by
  let b : ℕ → Bool := fun q => decide (q ^ 5 ≤ B)
  have hlen : (m.primeFactorsList.filter b).length =
      ∑ q ∈ (m.primeFactorsList.filter b).toFinset, (m.primeFactorsList.filter b).count q :=
    (List.sum_toFinset_count_eq_length (m.primeFactorsList.filter b)).symm
  have hfin : (m.primeFactorsList.filter b).toFinset =
      m.primeFactors.filter (fun q => q ^ 5 ≤ B) := by
    rw [List.toFinset_filter, Nat.toFinset_factors]
    ext q
    simp only [b, Finset.mem_filter, decide_eq_true_eq]
  rw [hlen, hfin]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqb : b q = true := by
    simp only [b, decide_eq_true_eq]
    exact (Finset.mem_filter.mp hq).2
  rw [list_count_filter_of_true m.primeFactorsList b q hqb, Nat.primeFactorsList_count_eq]

private lemma rough_prime_mod_six_eq_five {p : ℕ} (hp_ge : 59049 ≤ p) (hp : p.Prime)
    (hrough : ∀ q ∈ (p + 2).primeFactors, p < q ^ 10) : p % 6 = 5 := by
  have hnot2 : ¬ (2 ∣ p) := by
    intro h2
    have heq : 2 = p := (hp.eq_one_or_self_of_dvd 2 h2).resolve_left (by omega)
    omega
  have hnot3 : ¬ (3 ∣ p) := by
    intro h3
    have heq : 3 = p := (hp.eq_one_or_self_of_dvd 3 h3).resolve_left (by omega)
    omega
  have hnot3_add : ¬ (3 ∣ p + 2) := by
    intro h3
    have hmem : 3 ∈ (p + 2).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, h3, by omega⟩
    have hlt := hrough 3 hmem
    omega
  have hdiv : 6 * (p / 6) + p % 6 = p := Nat.div_add_mod p 6
  have hlt6 : p % 6 < 6 := Nat.mod_lt p (by omega)
  rcases (show p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 4 ∨ p % 6 = 5 by omega)
    with h | h | h | h | h | h
  · exfalso; exact hnot2 ⟨3 * (p / 6), by omega⟩
  · exfalso; exact hnot3_add ⟨2 * (p / 6) + 1, by omega⟩
  · exfalso; exact hnot2 ⟨3 * (p / 6) + 1, by omega⟩
  · exfalso; exact hnot3 ⟨2 * (p / 6) + 1, by omega⟩
  · exfalso; exact hnot2 ⟨3 * (p / 6) + 2, by omega⟩
  · exact h

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R1.H1 := by
  intro c hc hT
  let W : ℕ → ℝ := fun p =>
    (Real.log (p : ℝ) / (p : ℝ)) *
      (1 - (1 / 2 : ℝ) *
        ((∑ q ∈ (p + 2).primeFactors.filter (fun q => q ^ 5 ≤ p ^ 2),
          (p + 2).factorization q : ℕ) : ℝ))
  let S₀ : Finset ℕ := (Finset.Icc 32 59048).filter
    (fun p => p.Prime ∧ ∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10)
  let C₀ : ℝ := ∑ p ∈ S₀, W p
  have hdiff_pos : (0 : ℝ) < c - 13 / 10 := by linarith
  have htend : Filter.Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev_abs : ∀ᶠ X : ℕ in Filter.atTop,
      -C₀ ≤ (c - 13 / 10) * Real.log (Real.log (X : ℝ)) :=
    (htend.const_mul_atTop hdiff_pos).eventually_ge_atTop (-C₀)
  have hev_ge : ∀ᶠ X : ℕ in Filter.atTop, 59049 ≤ X := Filter.eventually_ge_atTop 59049
  filter_upwards [hT, hev_abs, hev_ge] with X hTX hAbs hXge
  let S : Finset ℕ := (Finset.Icc 32 X).filter
    (fun p => p.Prime ∧ ∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10)
  let T : Finset ℕ := (Finset.Icc 59049 X).filter
    (fun p => p.Prime ∧ p % 6 = 5 ∧ ∀ q ∈ (p + 2).primeFactors, p < q ^ 10)
  have hS_eq : S = S₀ ∪ T := by
    ext p
    simp only [S, S₀, T, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h32, hX⟩, hp, hrough⟩
      by_cases hlt : p ≤ 59048
      · exact Or.inl ⟨⟨h32, hlt⟩, hp, hrough⟩
      · have hge : 59049 ≤ p := by omega
        have hrough' : ∀ q ∈ (p + 2).primeFactors, p < q ^ 10 := fun q hq =>
          hrough q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq)
        exact Or.inr ⟨⟨hge, hX⟩, hp, rough_prime_mod_six_eq_five hge hp hrough', hrough'⟩
    · rintro (⟨⟨h32, hlt⟩, hp, hrough⟩ | ⟨⟨hge, hX⟩, hp, _, hrough'⟩)
      · exact ⟨⟨h32, by omega⟩, hp, hrough⟩
      · refine ⟨⟨by omega, hX⟩, hp, fun q hq => ?_⟩
        exact hrough' q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)
  have hdisj : Disjoint S₀ T := by
    rw [Finset.disjoint_left]
    intro p hp₀ hpT
    simp only [S₀, T, Finset.mem_filter, Finset.mem_Icc] at hp₀ hpT
    omega
  have hsum_rew :
      (∑ p ∈ S, (Real.log (p : ℝ) / (p : ℝ)) *
        ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) *
          (((p + 2).primeFactorsList.filter
            (fun q => decide (q ^ 5 ≤ p ^ 2))).length : ℝ)))) =
      (1 / 2 : ℝ) * (C₀ + ∑ p ∈ T, W p) := by
    have hpt :
        (∑ p ∈ S, (Real.log (p : ℝ) / (p : ℝ)) *
          ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) *
            (((p + 2).primeFactorsList.filter
              (fun q => decide (q ^ 5 ≤ p ^ 2))).length : ℝ)))) =
        ∑ p ∈ S, (1 / 2 : ℝ) * W p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [W]
      rw [filter_primeFactorsList_length_eq_sum_factorization (p + 2) (p ^ 2)]
      ring
    rw [hpt, ← Finset.mul_sum, hS_eq, Finset.sum_union hdisj]
  change (13 / 20 : ℝ) * Real.log (Real.log (X : ℝ)) ≤
    ∑ p ∈ S, (Real.log (p : ℝ) / (p : ℝ)) *
      ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) *
        (((p + 2).primeFactorsList.filter
          (fun q => decide (q ^ 5 ≤ p ^ 2))).length : ℝ)))
  rw [hsum_rew]
  have hTX' : c * Real.log (Real.log (X : ℝ)) ≤ ∑ p ∈ T, W p := hTX
  linarith

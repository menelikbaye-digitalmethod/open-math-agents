import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1

-- Proof of CollatzConjecture.collatz_conjecture.R3.H1.R4.H2.R1.H1
-- Credit: @Oceanswave

/-!
Proves `CollatzConjecture.collatz_conjecture.R3.H1.R4.H2.R1.H1`: splits the exceptional reciprocal
sum into even and odd parts, discharges `n ∈ {1, 3}`, and bounds the harmonic sum on `2^k` via
Cauchy condensation.
-/

private lemma collatzStep_two_mul (k : ℕ) : CollatzConjecture.collatzStep (2 * k) = k := by
  unfold CollatzConjecture.collatzStep
  rw [if_pos ⟨k, by omega⟩]
  omega

private lemma collatz_reaches_one_iff_two_mul (k : ℕ) :
    (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * k) = 1) ↔
    (∃ t : ℕ, CollatzConjecture.collatzStep^[t] k = 1) := by
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | zero =>
      simp only [Function.iterate_zero_apply] at ht
      omega
    | succ s =>
      rw [Function.iterate_succ_apply, collatzStep_two_mul] at ht
      exact ⟨s, ht⟩
  · rintro ⟨t, ht⟩
    refine ⟨t + 1, ?_⟩
    rw [Function.iterate_succ_apply, collatzStep_two_mul]
    exact ht

private lemma collatz_reaches_one_of_three :
    ∃ t : ℕ, CollatzConjecture.collatzStep^[t] 3 = 1 := by
  have h3 : CollatzConjecture.collatzStep 3 = 10 := by
    unfold CollatzConjecture.collatzStep
    rw [if_neg (fun ⟨r, hr⟩ => by omega)]
  have h10 : CollatzConjecture.collatzStep 10 = 5 := collatzStep_two_mul 5
  have h5 : CollatzConjecture.collatzStep 5 = 16 := by
    unfold CollatzConjecture.collatzStep
    rw [if_neg (fun ⟨r, hr⟩ => by omega)]
  have h16 : CollatzConjecture.collatzStep 16 = 8 := collatzStep_two_mul 8
  have h8 : CollatzConjecture.collatzStep 8 = 4 := collatzStep_two_mul 4
  have h4 : CollatzConjecture.collatzStep 4 = 2 := collatzStep_two_mul 2
  have h2 : CollatzConjecture.collatzStep 2 = 1 := collatzStep_two_mul 1
  refine ⟨7, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
    h3, h10, h5, h16, h8, h4, h2]

private lemma harmonic_two_pow_ge (k : ℕ) :
    (k : ℚ) / 2 + 1 ≤ ∑ n ∈ Finset.range (2 ^ k), (1 : ℚ) / (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have htail : (1 : ℚ) / 2 ≤
        ∑ j ∈ Finset.range (2 ^ k), (1 : ℚ) / (((2 ^ k + j : ℕ) : ℚ) + 1) := by
      have hconst : (1 : ℚ) / 2 =
          ∑ _j ∈ Finset.range (2 ^ k), (1 : ℚ) / (2 * (2 ^ k : ℚ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        have hpos : (2 : ℚ) ^ k ≠ 0 := by positivity
        field_simp [hpos]
      rw [hconst]
      apply Finset.sum_le_sum
      intro j hj
      have hjlt : j < 2 ^ k := Finset.mem_range.mp hj
      apply one_div_le_one_div_of_le (by positivity)
      have hnat : 2 ^ k + j + 1 ≤ 2 * 2 ^ k := by omega
      have hq : ((2 ^ k + j + 1 : ℕ) : ℚ) ≤ ((2 * 2 ^ k : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hq ⊢
      linarith
    rw [Nat.cast_succ]
    linarith

private lemma sum_exc_le_two_mul_odd (Y : ℕ) :
    (∑ n ∈ @Finset.filter ℕ
      (fun n => 1 ≤ n ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y), (1 : ℚ) / n) ≤
    2 * ∑ m ∈ @Finset.filter ℕ
      (fun m => Odd m ∧ 5 ≤ m ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y), (1 : ℚ) / m := by
  classical
  let S : Finset ℕ := (Finset.range Y).filter
    (fun n => 1 ≤ n ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1)
  let O : Finset ℕ := (Finset.range Y).filter
    (fun m => Odd m ∧ 5 ≤ m ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] m = 1)
  have hS_eq : @Finset.filter ℕ
      (fun n => 1 ≤ n ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y) = S := by
    ext x; simp only [S, Finset.mem_filter]
  have hO_eq : @Finset.filter ℕ
      (fun m => Odd m ∧ 5 ≤ m ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range Y) = O := by
    ext x; simp only [O, Finset.mem_filter]
  rw [hS_eq, hO_eq]
  have hsplit : ∑ n ∈ S, (1 : ℚ) / n =
      (∑ n ∈ S.filter Even, (1 : ℚ) / n) + (∑ n ∈ S.filter (fun n => ¬ Even n), (1 : ℚ) / n) :=
    (Finset.sum_filter_add_sum_filter_not S Even (fun n => (1 : ℚ) / n)).symm
  have hodd_eq : S.filter (fun n => ¬ Even n) = O := by
    ext m
    simp only [S, O, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hmY, hm1, hmexc⟩, hne⟩
      have hmodd : Odd m := ⟨m / 2, by
        by_contra h
        exact hne ⟨m / 2, by omega⟩⟩
      have hm_ne1 : m ≠ 1 := fun h => hmexc (h ▸ ⟨0, rfl⟩)
      have hm_ne3 : m ≠ 3 := fun h => hmexc (h ▸ collatz_reaches_one_of_three)
      obtain ⟨r, hr⟩ := hmodd
      exact ⟨hmY, ⟨r, hr⟩, by omega, hmexc⟩
    · rintro ⟨hmY, ⟨r, hr⟩, hm5, hmexc⟩
      exact ⟨⟨hmY, by omega, hmexc⟩, fun ⟨s, hs⟩ => by omega⟩
  have heven_le : ∑ n ∈ S.filter Even, (1 : ℚ) / n ≤ (1 / 2 : ℚ) * ∑ k ∈ S, (1 : ℚ) / k := by
    have hbij : ∑ n ∈ S.filter Even, (1 : ℚ) / n =
        ∑ k ∈ S.filter (fun k => 2 * k < Y), (1 / 2 : ℚ) * ((1 : ℚ) / k) := by
      refine Finset.sum_bij (fun n _ => n / 2) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [S, Finset.mem_filter, Finset.mem_range] at hn ⊢
        obtain ⟨⟨hnY, hn1, hnexc⟩, ⟨r, hr⟩⟩ := hn
        have hdiv : n / 2 = r := by omega
        have hn2r : n = 2 * r := by omega
        rw [hdiv]
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        intro hreach
        exact hnexc (hn2r ▸ (collatz_reaches_one_iff_two_mul r).mpr hreach)
      · intro a ha b hb hab
        simp only [Finset.mem_filter] at ha hb
        obtain ⟨r, hr⟩ := ha.2
        obtain ⟨s, hs⟩ := hb.2
        omega
      · intro k hk
        simp only [S, Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨⟨_, hk1, hkexc⟩, hk2Y⟩ := hk
        refine ⟨2 * k, ?_, by omega⟩
        simp only [S, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨hk2Y, by omega, ?_⟩, ⟨k, by omega⟩⟩
        intro hreach
        exact hkexc ((collatz_reaches_one_iff_two_mul k).mp hreach)
      · intro n hn
        simp only [S, Finset.mem_filter] at hn
        obtain ⟨⟨_, hn1, _⟩, ⟨r, hr⟩⟩ := hn
        have h2 : n = 2 * (n / 2) := by omega
        have hq : (n : ℚ) = 2 * ((n / 2 : ℕ) : ℚ) := by exact_mod_cast h2
        have hpos : ((n / 2 : ℕ) : ℚ) ≠ 0 := by
          have : 0 < n / 2 := by omega
          exact_mod_cast this.ne'
        rw [hq]
        field_simp [hpos]
    rw [hbij, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
    intro k _ _
    positivity
  rw [hodd_eq] at hsplit
  linarith

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1.H1 := by
  intro hdyad d M hd
  obtain ⟨k, hk, hbound⟩ := hdyad (4 * d) (max M 1) (by omega)
  refine ⟨2 ^ k, le_trans (le_max_left M 1) (le_trans hk (le_of_lt k.lt_two_pow_self)), ?_⟩
  have h1 := sum_exc_le_two_mul_odd (2 ^ k)
  have h2 := harmonic_two_pow_ge k
  have h3 : (4 : ℚ) * (d : ℚ) *
      (∑ m ∈ @Finset.filter ℕ
        (fun m => Odd m ∧ 5 ≤ m ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] m = 1)
        (fun _ => Classical.propDecidable _) (Finset.range (2 ^ k)), (1 : ℚ) / m) ≤ (k : ℚ) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hbound
  have hd0 : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
  nlinarith

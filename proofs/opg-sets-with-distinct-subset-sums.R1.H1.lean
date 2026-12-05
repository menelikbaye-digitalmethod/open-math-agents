import OMAReductions.R_opg_sets_with_distinct_subset_sums_R1

-- Credit: @Oceanswave
/-!
# Cardinality bound for superincreasing sets

Proves `opg-sets-with-distinct-subset-sums.R1.H1`: by induction on `k = S.card`, every
superincreasing finite set `S ⊆ ℕ` satisfies `2 ^ k ≤ S.sum id + 1` and (when nonempty)
`2 ^ (k - 1) ≤ S.max'`. For `S ⊆ Finset.Icc 1 n`, taking `Real.log` yields
`|S| ≤ log n / log 2 + 1`.
-/

private lemma superinc_max : ∀ (k : ℕ) (S : Finset ℕ),
    S.card = k → (∀ x ∈ S, (S.filter (· < x)).sum id < x) →
      2 ^ k ≤ S.sum id + 1 ∧ ∀ h : S.Nonempty, 2 ^ (k - 1) ≤ S.max' h
  | 0, S, hk, _ =>
    ⟨by simp [Finset.card_eq_zero.mp hk],
      fun h ↦ absurd (Finset.card_pos.mpr h) (by omega)⟩
  | k + 1, S, hk, hsup => by
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℕ := S.max' hSne
    have hmS : m ∈ S := Finset.max'_mem S hSne
    let T : Finset ℕ := S.erase m
    have hTf : T = S.filter (· < m) := by
      ext x
      simp only [T, Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun ⟨hxm, hxS⟩ ↦ ⟨hxS, lt_of_le_of_ne (Finset.le_max' S x hxS) hxm⟩,
        fun ⟨hxS, hxm⟩ ↦ ⟨ne_of_lt hxm, hxS⟩⟩
    have hTcard : T.card = k := by rw [Finset.card_erase_of_mem hmS, hk]; omega
    have hTsup : ∀ x ∈ T, (T.filter (· < x)).sum id < x := fun x hxT ↦ by
      have hsub : T.filter (· < x) ⊆ S.filter (· < x) := fun y hy ↦ by
        obtain ⟨hyT, hyx⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hyT, hyx⟩
      exact lt_of_le_of_lt
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
        (hsup x (Finset.mem_of_mem_erase hxT))
    have ih : 2 ^ k ≤ T.sum id + 1 := (superinc_max k T hTcard hTsup).1
    have hmgt : T.sum id < m := by rw [hTf]; exact hsup m hmS
    have hsum : T.sum id + m = S.sum id := Finset.sum_erase_add S id hmS
    exact ⟨by rw [pow_succ]; omega, fun _ ↦ by change 2 ^ k ≤ m; omega⟩

theorem OMA.solution : OMA.R_opg_sets_with_distinct_subset_sums_R1.H1 := by
  intro n S hS _ hsup
  by_cases h0 : S.card = 0
  · have hlogn : 0 ≤ Real.log (n : ℝ) := by
      rcases n with _ | n
      · simp
      · exact Real.log_nonneg (by norm_cast; omega)
    have hdiv : 0 ≤ Real.log (n : ℝ) / Real.log 2 :=
      div_nonneg hlogn (Real.log_pos (by norm_num)).le
    rw [h0, Nat.cast_zero]
    linarith
  · let k : ℕ := S.card - 1
    have hcard : S.card = k + 1 := by omega
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hpow : 2 ^ k ≤ n :=
      le_trans ((superinc_max (k + 1) S hcard hsup).2 hSne)
        (Finset.mem_Icc.mp (hS (Finset.max'_mem S hSne))).2
    have hpowR : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hpow
    have hlog : Real.log ((2 : ℝ) ^ k) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow] at hlog
    have hdiv : (k : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
    rw [hcard, Nat.cast_succ]
    linarith

import OMAStatements.S_oeis_a358704

open OMA.S_oeis_a358704 Filter

theorem a358704_sum_le_prod (S : Finset ℕ) (h : ∀ p ∈ S, 2 ≤ p) :
    ∑ p ∈ S, p ≤ ∏ p ∈ S, p ∧ (S = ∅ ∨ 2 ≤ ∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have h1 := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    have h2 := h a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    rcases h1.2 with h3 | h3
    · subst h3; simp; omega
    · refine ⟨?_, Or.inr ?_⟩ <;> nlinarith [h1.1]

theorem a358704_key0 (N r M : ℕ) (hmin : r.Prime) (hM : N = r * M) (hM2 : 2 ≤ M) :
    2 * ∑ p ∈ N.primeFactors, p ≤ N + 4 := by
  have hr2 := hmin.two_le
  have hM0 : M ≠ 0 := by omega
  have hsub : N.primeFactors = r.primeFactors ∪ M.primeFactors := by
    rw [hM]; exact Nat.primeFactors_mul hmin.ne_zero hM0
  have hu := Finset.sum_union_inter (s₁ := r.primeFactors) (s₂ := M.primeFactors) (f := fun d : ℕ => d)
  have hp' : ∑ x ∈ r.primeFactors, x = r := by rw [hmin.primeFactors]; simp
  have hMs : ∑ p ∈ M.primeFactors, p ≤ M := by
    refine le_trans (a358704_sum_le_prod _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).1 ?_
    exact Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd M)
  rw [hp'] at hu
  rw [hsub]
  have h7 : 2 * r + 2 * M ≤ r * M + 4 := by
    obtain ⟨a, ha⟩ : ∃ a, r = a + 2 := ⟨r - 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, M = b + 2 := ⟨M - 2, by omega⟩
    rw [ha, hb]; nlinarith
  omega

theorem a358704_key (N : ℕ) (h4 : 4 ≤ N) (hc : ¬ N.Prime) :
    2 * ∑ p ∈ N.primeFactors, p ≤ N + 4 := by
  have hmin : N.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨M, hM⟩ := Nat.minFac_dvd N
  have hM2 : 2 ≤ M := by
    by_contra hlt
    have hM1 : M = 1 := by
      rcases Nat.eq_zero_or_pos M with h | h
      · subst h; simp at hM; omega
      · omega
    subst hM1
    exact hc (by rw [Nat.mul_one] at hM; rw [hM]; exact hmin)
  exact a358704_key0 N _ M hmin hM hM2

theorem OMA.solution : type_of% @OMA.S_oeis_a358704.main := by
  have hlow : ∀ m : ℕ, 2 ≤ m → m ∈ B → (m ^ 2 + 2 : ℝ) ≤ q m ∧ 2 * (p m : ℝ) ≤ m ^ 2 + 5 ∧ 0 < p m := by
    intro m hm hB
    obtain ⟨⟨_, hp, hq⟩, hlt⟩ := hB
    have hN0 : m ^ 2 + 1 ≠ 0 := by omega
    have h4 : 4 ≤ m ^ 2 + 1 := by nlinarith
    have hnp : ¬ (m ^ 2 + 1).Prime := by
      intro hpr
      have : q m = 1 := by
        unfold q
        rw [hpr.divisors, Finset.filter_insert, Finset.filter_singleton]
        simp [hpr, Nat.not_prime_one]
      rw [this] at hq; exact Nat.not_prime_one hq
    have hpf : (m ^ 2 + 1).divisors.filter Nat.Prime = (m ^ 2 + 1).primeFactors := by
      ext d; simp [Nat.mem_primeFactors, Nat.mem_divisors, hN0]; tauto
    have hpe : p m = ∑ d ∈ (m ^ 2 + 1).primeFactors, d := by
      unfold p; rw [hpf]; rfl
    have hk := a358704_key _ h4 hnp
    have hq1 : m ^ 2 + 1 + 1 ≤ q m := by
      unfold q
      have hsub : ({1, m ^ 2 + 1} : Finset ℕ) ⊆ (m ^ 2 + 1).divisors.filter fun d : ℕ => ¬ d.Prime := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · simp [Nat.mem_divisors, Nat.not_prime_one]
        · simp [Nat.mem_divisors, hnp]
      have h1 : ∑ x ∈ ({1, m ^ 2 + 1} : Finset ℕ), id x ≤
          ((m ^ 2 + 1).divisors.filter fun d : ℕ => ¬ d.Prime).sum id :=
        Finset.sum_le_sum_of_subset hsub
      rw [Finset.sum_pair (by omega)] at h1
      simp only [id] at h1 ⊢
      omega
    have hp0 : 0 < p m := by
      rw [hpe]
      apply Finset.sum_pos
      · intro i hi; exact (Nat.prime_of_mem_primeFactors hi).pos
      · exact ⟨(m ^ 2 + 1).minFac, Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, hN0⟩⟩
    refine ⟨?_, ?_, hp0⟩
    · exact_mod_cast (by omega : m ^ 2 + 2 ≤ q m)
    · rw [hpe]; exact_mod_cast (by omega : 2 * ∑ d ∈ (m ^ 2 + 1).primeFactors, d ≤ m ^ 2 + 5)
  have hg : Tendsto (fun m : ℕ => 2 - 6 / ((m : ℝ) ^ 2 + 5)) atTop (nhds 2) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ 2 + 5) atTop atTop :=
      tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop (two_ne_zero)).comp tendsto_natCast_atTop_atTop)
    have := (tendsto_const_nhds (x := (2:ℝ))).sub (h1.const_div_atTop 6)
    simpa using this
  have hg' := hg.mono_left (inf_le_left : atTop ⊓ principal B ≤ atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg' tendsto_const_nhds ?_ ?_
  · rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 2] with m hm hB
    obtain ⟨h1, h2, h3⟩ := hlow m hm hB
    have h3' : (0 : ℝ) < p m := by exact_mod_cast h3
    rw [le_div_iff₀ h3']
    have h5 : (0:ℝ) < (m:ℝ)^2 + 5 := by positivity
    have : (2 - 6 / ((m : ℝ) ^ 2 + 5)) * p m ≤ q m := by
      have e : (2 - 6 / ((m : ℝ) ^ 2 + 5)) = 2 * ((m:ℝ)^2 + 2) / ((m:ℝ)^2 + 5) := by field_simp; ring
      rw [e, div_mul_eq_mul_div, div_le_iff₀ h5]
      nlinarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (m:ℝ)^2 + 2 by positivity)]
    exact this
  · rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 2] with m hm hB
    obtain ⟨_, h2, h3⟩ := hlow m hm hB
    have h3' : (0 : ℝ) < p m := by exact_mod_cast h3
    rw [div_le_iff₀ h3']
    have : q m < 2 * p m := hB.2
    exact_mod_cast this.le

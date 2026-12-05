import OMAStatements.S_mo_437455

open scoped BigOperators

private theorem logSmall (c : ℝ) (hc : 0 < c) : ∃ n : ℕ, 1 < n ∧ 2 * (c * Real.log n) < n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((4*c + 1)^2 + 1)
  have nn : (1 : ℝ) < n := by nlinarith [sq_nonneg (4*c+1)]
  have np : (0 : ℝ) < n := by linarith
  refine ⟨n, by exact_mod_cast nn, ?_⟩
  have hsq := Real.sq_sqrt np.le
  have hsp := Real.sqrt_pos.2 np
  have hlt : 4*c < Real.sqrt n := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hsp.le
    have := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 4*c)
    nlinarith
  have hlog := Real.log_le_sub_one_of_pos hsp
  rw [Real.log_sqrt np.le] at hlog
  have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4*c by positivity)
  have := mul_lt_mul_of_pos_right hlt hsp
  nlinarith

private theorem coinWeight (n : ℕ) (A : Finset (Fin n)) :
    (1/2 : ℝ) ^ A.card * (1 - (1/2 : ℝ)) ^ (n - A.card) = (1/2 : ℝ) ^ n := by
  have hA : A.card ≤ n := by simpa using Finset.card_le_univ A
  rw [show 1 - (1/2 : ℝ) = 1/2 by norm_num, ← pow_add, Nat.add_sub_of_le hA]

theorem OMA.solution : type_of% @OMA.S_mo_437455.main := by
  classical
  intro h
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨n, hn, hlarge⟩ := logSmall c hc
  let f : Finset (Finset (Fin n)) := Finset.univ.image fun x : Fin n => {x}
  obtain ⟨g, hg, hb⟩ := h n hn (1/2) (by norm_num) (by norm_num) f
  have hcost : 0 < c * Real.log (n : ℝ) := by
    exact mul_pos hc (Real.log_pos (by exact_mod_cast hn))
  have rhs : (∑ A : Finset (Fin n), (if (f ∩ A.powerset).card = 0 then 0 else
      (1/2 : ℝ) ^ A.card * (1 - (1/2 : ℝ)) ^ (n-A.card))) < 1 := by
    let C : ℝ := (1/2 : ℝ)^n
    have hC : 0 < C := by positivity
    calc
      _ < ∑ _ : Finset (Fin n), C := by
        apply Finset.sum_lt_sum
        · intro A hA
          split_ifs
          · exact hC.le
          · exact (coinWeight n A).le
        · refine ⟨∅, Finset.mem_univ _, ?_⟩
          have hf0 : (∅ : Finset (Fin n)) ∉ f := by simp [f]
          have hfe : f ∩ (∅ : Finset (Fin n)).powerset = ∅ := by
            ext S
            simp only [Finset.mem_inter, Finset.mem_powerset, Finset.subset_empty, Finset.notMem_empty, iff_false]
            rintro ⟨hS, rfl⟩
            exact hf0 hS
          rw [hfe]
          simpa only [Finset.card_empty, if_true] using hC
      _ = 1 := by
        simp [C, Fintype.card_finset, Nat.cast_pow]
  let a : ℝ := (1/2) / (c * Real.log (n : ℝ))
  have ha : 0 < a := div_pos (by norm_num) hcost
  have lhs : 1 ≤ ∑ B ∈ g, a ^ B.card := by
    by_cases he : (∅ : Finset (Fin n)) ∈ g
    · simpa using (Finset.single_le_sum (fun B _ => pow_nonneg ha.le B.card) he)
    · have hsub : f ⊆ g := by
        intro A hA
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hA
        subst A
        obtain ⟨B, hB, hBA⟩ := hg _ hA
        rcases Finset.subset_singleton_iff.mp hBA with hB0 | hBS
        · exact False.elim (he (hB0 ▸ hB))
        · exact hBS ▸ hB
      have hsum : ∑ A ∈ f, a ^ A.card = (n : ℝ) * a := by
        calc
          _ = ∑ _ ∈ f, a := by
            apply Finset.sum_congr rfl
            intro A hA
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
            simp
          _ = _ := by simp [f, Finset.card_image_of_injective _ Finset.singleton_injective]
      calc
        1 ≤ (n : ℝ) * a := by
          dsimp [a]
          rw [← mul_div_assoc, le_div_iff₀ hcost]
          linarith
        _ = ∑ A ∈ f, a ^ A.card := hsum.symm
        _ ≤ ∑ B ∈ g, a ^ B.card := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun A _ _ => pow_nonneg ha.le _)
  exact (not_lt_of_ge lhs) (lt_of_le_of_lt hb rhs)

import OMAStatements.S_mo_214784

open OMA.S_mo_214784 Polynomial

private theorem grouped {n : ℕ} (hn : 0 < n) (ζ : ℂ) (hz : IsPrimitiveRoot ζ n)
    (S : Finset (Fin n)) (k : ℕ) :
    (∑ T ∈ S.powersetCard k, ∏ a ∈ T, ζ ^ a.val) =
      ∑ r : Fin n, (residueCount S k r : ℂ) * ζ ^ r.val := by
  classical
  let idx (T : Finset (Fin n)) : Fin n := ⟨(∑ a ∈ T, a.val) % n, Nat.mod_lt _ hn⟩
  calc
    _ = ∑ T ∈ S.powersetCard k, ζ ^ (idx T).val := by
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.prod_pow_eq_pow_sum]
      exact (by simpa [idx, hz.eq_orderOf] using (pow_mod_orderOf ζ (∑ a ∈ T, a.val)).symm)
    _ = ∑ r : Fin n, ∑ T ∈ (S.powersetCard k).filter (fun T => idx T = r), ζ ^ (idx T).val :=
      (Finset.sum_fiberwise _ _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [Finset.sum_filter]
      have hh (T : Finset (Fin n)) : (if idx T = r then ζ ^ (idx T).val else 0) =
          (if (∑ a ∈ T, a.val) % n = r.val then ζ ^ r.val else 0) := by
        by_cases h : idx T = r
        · simp [h, ← show (idx T).val = (∑ a ∈ T, a.val) % n from rfl]
        · have h' : (∑ a ∈ T, a.val) % n ≠ r.val := fun e => h (Fin.ext e)
          simp [h, h']
      simp_rw [hh]
      rw [← Finset.sum_filter]
      simp [residueCount]

private theorem coefficient {n : ℕ} (hn : 0 < n) (ζ : ℂ) (hz : IsPrimitiveRoot ζ n)
    (S : Finset (Fin n)) (j : ℕ) (hj : j ≤ S.card) :
    (rootProduct ζ S).coeff j = (-1 : ℂ)^(S.card-j) *
      ∑ r : Fin n, (residueCount S (S.card-j) r : ℂ) * ζ^r.val := by
  classical
  simp only [rootProduct, sub_eq_add_neg, ← map_neg]
  rw [Finset.prod_X_add_C_coeff _ _ hj, ← grouped hn ζ hz, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hT).2]

theorem OMA.solution : type_of% @OMA.S_mo_214784.main := by
  intro n hn ζ hz S
  constructor
  · intro h k hk
    simpa [coefficient hn ζ hz S (S.card - k) (Nat.sub_le _ _), Nat.sub_sub_self hk]
      using h (S.card - k)
  · intro h j
    by_cases hj : j ≤ S.card
    · simpa [coefficient hn ζ hz S j hj] using h (S.card-j) (Nat.sub_le _ _)
    · refine ⟨0, le_rfl, ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt]
      · simp
      · rw [rootProduct, natDegree_finsetProd_X_sub_C_eq_card]
        exact Nat.lt_of_not_ge hj

import OMAStatements.S_mo_322707
import Mathlib

open MvPolynomial OMA.S_mo_322707

theorem OMA.solution : type_of% @OMA.S_mo_322707.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k L _ _ _ a z D N hz hd
    let F := IntermediateField.adjoin k (Set.range a)
    let a' : Fin 2 → F := fun i => ⟨a i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
    have hm (Q : MvPolynomial (Fin 2) k) : aeval a Q ∈ F := by
      have h : F.val.comp (aeval a') = aeval a := by
        ext i
        simp [a']
      rw [← h]
      exact (aeval a' Q).property
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      intro w hw
      rcases hw with hw | hw
      · subst w
        rw [(eq_div_iff hd).2 hz]
        exact F.div_mem (hm N) (hm D)
      · exact IntermediateField.subset_adjoin k _ hw
    · exact IntermediateField.adjoin_le_iff.mpr (fun w hw =>
        IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem z hw))
  · intro k _ D N P a hd
    let z := eval a N / eval a D
    have hz : z * eval a D = eval a N := (div_mul_cancel₀ _ hd)
    have hmul : eval a (cleared D N P) = Polynomial.eval₂ (eval a) z P * eval a D ^ P.natDegree := by
      rw [cleared, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [map_mul, map_pow]
      rw [← hz, mul_pow, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le (Polynomial.le_natDegree_of_mem_supp i hi)]
      ring
    rw [hmul, mul_eq_zero, or_iff_left (pow_ne_zero _ hd)]
    exact ⟨fun h => ⟨z, hz, h⟩, fun ⟨w, hw, hp⟩ => by
      have he : w = z := (eq_div_iff hd).2 hw
      simpa [he] using hp⟩
  · let X₁ : MvPolynomial (Fin 2) ℚ := X 0
    let X₂ : MvPolynomial (Fin 2) ℚ := X 1
    let P := Polynomial.C X₁ * Polynomial.X + Polynomial.C (-1 : MvPolynomial (Fin 2) ℚ)
    refine ⟨X₁, X₁ * X₂, P, fun _ => 0, fun _ => 1, X₁ * X₂ - 1, ?_, ?_, ?_, ?_⟩
    · refine ⟨1, ?_, ?_, ?_⟩ <;> simp [X₁, X₂, P]
    · unfold cleared
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      by_cases h : i = 0
      · have hd : P.natDegree = 1 := Polynomial.natDegree_linear (a := X₁) (b := -1) (X_ne_zero (0 : Fin 2))
        simp [h, hd, X₁, X₂]
      · simp [X₁, X₂, zero_pow h]
    · simp [X₁, X₂]
    · intro c z hz hp
      simp [X₁, X₂, P] at hz hp ⊢
      linear_combination -hz + hp

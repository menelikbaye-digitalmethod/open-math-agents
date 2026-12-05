import OMAStatements.S_mo_306305

open MvPolynomial

private lemma isHomogeneous_prod_one {K : Type} [Field K] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin 3) K)
    (hf : ∀ j ∈ s, (f j).IsHomogeneous 1) :
    (∏ j ∈ s, f j).IsHomogeneous s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty]
    exact isHomogeneous_one (Fin 3) K
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma exists_sep_linear {K : Type} [Field K] (u v : Fin 3 → K)
    (hv : v ≠ 0) (hnp : ∀ a : K, u ≠ a • v) :
    ∃ L : MvPolynomial (Fin 3) K, L.IsHomogeneous 1 ∧ eval v L = 0 ∧ eval u L ≠ 0 := by
  have hdet : ∃ a b : Fin 3, u a * v b - u b * v a ≠ 0 := by
    by_contra h
    push Not at h
    have ⟨b, hb⟩ : ∃ b : Fin 3, v b ≠ 0 := by
      by_contra h0; push Not at h0; exact hv (funext h0)
    apply hnp (u b / v b)
    ext a
    simp only [Pi.smul_apply, smul_eq_mul]
    have hab := h a b
    have heq : u a * v b = u b * v a := sub_eq_zero.mp hab
    field_simp [hb]
    exact heq
  obtain ⟨a, b, hab⟩ := hdet
  refine ⟨C (v b) * X a - C (v a) * X b, ?_, ?_, ?_⟩
  · have h1 : (C (v b) * X a : MvPolynomial (Fin 3) K).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (Fin 3) (v b)).mul (isHomogeneous_X K a)
    have h2 : (C (v a) * X b : MvPolynomial (Fin 3) K).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (Fin 3) (v a)).mul (isHomogeneous_X K b)
    exact h1.sub h2
  · simp [eval_sub, eval_mul, eval_C, eval_X]; ring
  · simp only [eval_sub, eval_mul, eval_C, eval_X]
    intro h0
    apply hab
    rw [mul_comm (u a), mul_comm (u b)]
    exact h0

theorem OMA.solution : type_of% @OMA.S_mo_306305.main := by
  intro K _ s p hp0 hnp v
  classical
  cases s with
  | zero =>
    refine ⟨0, isHomogeneous_zero (Fin 3) K 0, fun i => Fin.elim0 i⟩
  | succ m =>
    have hbasis : ∀ i : Fin (m + 1), ∃ g : MvPolynomial (Fin 3) K,
        g.IsHomogeneous m ∧ eval (p i) g = 1 ∧ ∀ j : Fin (m + 1), j ≠ i → eval (p j) g = 0 := by
      intro i
      have hex : ∀ j : Fin (m + 1), ∃ L : MvPolynomial (Fin 3) K,
          j ≠ i → L.IsHomogeneous 1 ∧ eval (p j) L = 0 ∧ eval (p i) L ≠ 0 := by
        intro j
        by_cases hji : j ≠ i
        · obtain ⟨L, hL⟩ := exists_sep_linear (p i) (p j) (hp0 j) (hnp i j hji.symm)
          exact ⟨L, fun _ => hL⟩
        · exact ⟨0, fun h => absurd h hji⟩
      choose L hL using hex
      let S : Finset (Fin (m + 1)) := Finset.univ.erase i
      have hScard : S.card = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      let P : MvPolynomial (Fin 3) K := ∏ j ∈ S, L j
      have hPhom : P.IsHomogeneous m := by
        rw [← hScard]
        exact isHomogeneous_prod_one S L fun j hj => (hL j (Finset.ne_of_mem_erase hj)).1
      have hPne : eval (p i) P ≠ 0 := by
        simp only [P, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun j hj => (hL j (Finset.ne_of_mem_erase hj)).2.2
      refine ⟨C ((eval (p i) P)⁻¹) * P, ?_, ?_, ?_⟩
      · simpa using (isHomogeneous_C (Fin 3) ((eval (p i) P)⁻¹)).mul hPhom
      · simp [map_mul, eval_C, inv_mul_cancel₀ hPne]
      · intro j hji
        simp only [map_mul, eval_C, P, map_prod]
        have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hzero : ∏ k ∈ S, eval (p j) (L k) = 0 :=
          Finset.prod_eq_zero hjS (hL j hji).2.1
        rw [hzero, mul_zero]
    choose g hg_hom hg_one hg_zero using hbasis
    refine ⟨∑ i : Fin (m + 1), C (v i) * g i, ?_, ?_⟩
    · simp only [Nat.add_sub_cancel]
      exact IsHomogeneous.sum Finset.univ _ m fun i _ => by
        simpa using (isHomogeneous_C (Fin 3) (v i)).mul (hg_hom i)
    · intro k
      rw [map_sum, Finset.sum_eq_single k]
      · simp [map_mul, eval_C, hg_one k]
      · intro j _ hjk
        simp [map_mul, eval_C, hg_zero j k hjk.symm]
      · intro h; exact absurd (Finset.mem_univ k) h

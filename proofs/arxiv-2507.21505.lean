import OMAStatements.S_arxiv_2507_21505

open OMA.S_arxiv_2507_21505 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_21505.main := by
  have r1 : (PresentedGroup.of 1 : G) * PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹
      = PresentedGroup.of 0 ^ 2 := by
    have h : (PresentedGroup.mk rels (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
        (FreeGroup.of 0 ^ 2)⁻¹) : G) = 1 :=
      PresentedGroup.one_of_mem (by simp [rels])
    simp only [map_mul, map_inv, map_pow] at h
    exact mul_inv_eq_one.mp h
  have r2 : (PresentedGroup.of 2 : G) * PresentedGroup.of 0 * (PresentedGroup.of 2)⁻¹
      = PresentedGroup.of 1 := by
    have h : (PresentedGroup.mk rels (FreeGroup.of 2 * FreeGroup.of 0 * (FreeGroup.of 2)⁻¹ *
        (FreeGroup.of 1)⁻¹) : G) = 1 :=
      PresentedGroup.one_of_mem (by simp [rels])
    simp only [map_mul, map_inv] at h
    exact mul_inv_eq_one.mp h
  have key : ∀ k : ℕ, (PresentedGroup.of 1 : G) ^ k * PresentedGroup.of 0 *
      ((PresentedGroup.of 1 : G) ^ k)⁻¹ = PresentedGroup.of 0 ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : (PresentedGroup.of 1 : G) ^ (k + 1) * PresentedGroup.of 0 *
          ((PresentedGroup.of 1 : G) ^ (k + 1))⁻¹ =
          PresentedGroup.of 1 * ((PresentedGroup.of 1 : G) ^ k * PresentedGroup.of 0 *
          ((PresentedGroup.of 1 : G) ^ k)⁻¹) * (PresentedGroup.of 1)⁻¹ := by
        rw [pow_succ']; group
      rw [this, ih, ← conj_pow, r1, ← pow_mul, pow_succ']
  have inv : ∀ l : List (Fin 3 × Bool),
      ((l.reverse.map (fun p => (p.1, !p.2))).map letter).prod = ((l.map letter).prod)⁻¹ := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      have hp : letter (p.1, !p.2) = (letter p)⁻¹ := by
        rcases p with ⟨i, b⟩
        cases b <;> simp [letter]
      simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, ih, hp]
  intro m
  induction m with
  | zero => exact ⟨[(0, true)], by simp, by simp [letter, tower]⟩
  | succ m ih =>
    obtain ⟨l, hl, hprod⟩ := ih
    refine ⟨[(2, true)] ++ l ++ [(2, false), (0, true), (2, true)] ++
      (l.reverse.map (fun p => (p.1, !p.2))) ++ [(2, false)], ?_, ?_⟩
    · simp only [List.length_append, List.length_map, List.length_reverse, List.length_cons,
        List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.map_append, List.prod_append, inv, hprod]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, letter,
        if_true, Bool.false_eq_true, if_false]
      show _ = (PresentedGroup.of 0 : G) ^ (2 ^ tower m)
      rw [← key, ← r2, conj_pow]
      group

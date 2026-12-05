import OMAReductions.R_mo_77804_R1

open OMA.S_mo_77804

private lemma sum_min_eq : ∀ N k : ℕ, k ≤ N →
    (∑ v : Fin N, min v.val k) = k * (N - k) + k * (k - 1) / 2 := by
  intro N
  induction N with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ N ih =>
    intro k hk
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hle : k ≤ N
    · rw [ih k hle, min_eq_right hle]
      have : k * (N + 1 - k) = k * (N - k) + k := by
        rw [show N + 1 - k = (N - k) + 1 by omega, mul_add, mul_one]
      omega
    · have hk_eq : k = N + 1 := by omega
      subst hk_eq
      have hmin : ∀ v : Fin N, min v.val (N + 1) = min v.val N := by
        intro v; omega
      simp_rw [hmin]
      rw [ih N le_rfl, min_eq_left (by omega : N ≤ N + 1)]
      have h1 : (N + 1) * N = N * (N - 1) + 2 * N := by
        cases N with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
      have h2 : (N + 1) * N / 2 = N * (N - 1) / 2 + N := by
        rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      simp only [Nat.sub_self, mul_zero, zero_add, Nat.add_sub_cancel]
      omega

theorem OMA.solution : OMA.R_mo_77804_R1.H1 := by
  intro N k hk
  let E : Finset (Fin N × Fin N) := Finset.univ.filter (fun e => e.2.val < e.1.val ∧ e.2.val < k)
  refine ⟨E, ?_, ?_, ?_⟩
  · intro v hreach
    have hlt : ∀ u w : Fin N, Relation.TransGen (fun a b => (a, b) ∈ E) u w → w.val < u.val := by
      intro u w h
      induction h with
      | single hab =>
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hab
        exact hab.1
      | tail _ hbc ih =>
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hbc
        exact lt_trans hbc.1 ih
    exact lt_irrefl v.val (hlt v v hreach)
  · have hdeg : ∀ v : Fin N, (E.filter (fun e => e.1 = v)).card = min v.val k := by
      intro v
      have hbij : (E.filter (fun e => e.1 = v)).card = (Finset.univ : Finset (Fin (min v.val k))).card := by
        refine Finset.card_bij (fun e he => ⟨e.2.val, ?_⟩) ?_ ?_ ?_
        · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
          omega
        · intro _ _; exact Finset.mem_univ _
        · intro e₁ he₁ e₂ he₂ heq
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
          have hval : e₁.2.val = e₂.2.val := congrArg (Fin.val (n := min v.val k)) heq
          exact Prod.ext (he₁.2.trans he₂.2.symm) (Fin.ext hval)
        · intro j _
          have hj := j.isLt
          refine ⟨(v, ⟨j.val, by omega⟩), ?_, rfl⟩
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨by omega, by omega⟩, trivial⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    intro v
    rw [hdeg v]
    exact min_le_right _ _
  · have hdeg : ∀ v : Fin N, (E.filter (fun e => e.1 = v)).card = min v.val k := by
      intro v
      have hbij : (E.filter (fun e => e.1 = v)).card = (Finset.univ : Finset (Fin (min v.val k))).card := by
        refine Finset.card_bij (fun e he => ⟨e.2.val, ?_⟩) ?_ ?_ ?_
        · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
          omega
        · intro _ _; exact Finset.mem_univ _
        · intro e₁ he₁ e₂ he₂ heq
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
          have hval : e₁.2.val = e₂.2.val := congrArg (Fin.val (n := min v.val k)) heq
          exact Prod.ext (he₁.2.trans he₂.2.symm) (Fin.ext hval)
        · intro j _
          have hj := j.isLt
          refine ⟨(v, ⟨j.val, by omega⟩), ?_, rfl⟩
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨by omega, by omega⟩, trivial⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hsum : E.card = ∑ v : Fin N, (E.filter (fun e => e.1 = v)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext e
        simp
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hsum]
    simp_rw [hdeg]
    exact sum_min_eq N k hk

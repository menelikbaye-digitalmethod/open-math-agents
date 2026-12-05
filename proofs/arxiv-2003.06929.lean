import OMAStatements.S_arxiv_2003_06929

open OMA.S_arxiv_2003_06929

/-- One arrow from vertex zero to vertex one, and one loop at vertex one. -/
private def testArrows : Arrows 2 := fun _ j => if j = 1 then 1 else 0

private abbrev testDim (i : Fin 2) : ℕ :=
  match i.val with
  | 0 => 1
  | _ => 0

private lemma one_at_zero : testDim 0 = 1 := rfl

private lemma zero_at_one : testDim 1 = 0 := rfl

private lemma arrow_target (i j : Fin 2) (k : Fin (testArrows i j)) :
    testDim j = 0 := by
  fin_cases j
  · have hk : k.val < 0 := k.isLt
    omega
  · exact zero_at_one

private def zeroArrows (K : Type) [Field K] : QuiverRep K testArrows testDim :=
  fun _ _ _ => 0

private lemma rep_unique {K : Type} [Field K] (M N : QuiverRep K testArrows testDim) :
    M = N := by
  funext i j k r s
  exact Fin.elim0 (Fin.cast (arrow_target i j k) r)

private lemma idempotent_scalar {L : Type} [Field L]
    (e : ∀ i, Matrix (Fin (testDim i)) (Fin (testDim i)) L)
    (he : ∀ i, e i * e i = e i) :
    (∀ i, e i = 0) ∨ (∀ i, e i = 1) := by
  have hmul : e 0 0 0 * e 0 0 0 = e 0 0 0 := by
    have h := congrFun (congrFun (he 0) 0) 0
    change (e 0 * e 0) 0 0 = e 0 0 0 at h
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (0 : Fin (testDim 0))
      (Finset.mem_univ _) (fun j _ hj => (hj (Fin.eq_zero j)).elim)] at h
    exact h
  have hfac : e 0 0 0 * (e 0 0 0 - 1) = 0 := by
    rw [mul_sub, mul_one, hmul, sub_self]
  rcases mul_eq_zero.mp hfac with hzero | hone
  · left
    intro i
    fin_cases i
    · apply Matrix.ext
      intro j k
      have hj : j = 0 := Fin.eq_zero j
      have hk : k = 0 := Fin.eq_zero k
      simpa [hj, hk] using hzero
    · apply Matrix.ext
      intro j _
      exact Fin.elim0 j
  · right
    have hone' : e 0 0 0 = 1 := sub_eq_zero.mp hone
    intro i
    fin_cases i
    · apply Matrix.ext
      intro j k
      have hj : j = 0 := Fin.eq_zero j
      have hk : k = 0 := Fin.eq_zero k
      subst j
      subst k
      simpa [Matrix.one_apply] using hone'
    · apply Matrix.ext
      intro j _
      exact Fin.elim0 j

private lemma singleton_kac : IsKacPolynomial testArrows testDim (1 : Polynomial ℤ) := by
  intro K _ _
  let M : AbsoluteRep K testArrows testDim :=
    ⟨zeroArrows K, ⟨0, by decide⟩, fun e he _ => idempotent_scalar e he⟩
  have : Subsingleton (AbsoluteRep K testArrows testDim) :=
    ⟨fun x y => Subtype.ext (rep_unique x.val y.val)⟩
  let : Unique (IsoClasses K testArrows testDim) :=
    { default := Quot.mk _ M
      uniq := by
        intro x
        induction x using Quot.ind
        exact congrArg (Quot.mk _) (Subsingleton.elim _ _) }
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2003_06929.main) := by
  intro h
  have bad := h 2 testArrows testDim 1 singleton_kac (by simp)
  norm_num [testArrows, testDim, Fin.sum_univ_two] at bad

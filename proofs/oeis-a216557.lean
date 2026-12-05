import OMAStatements.S_oeis_a216557

open OMA.S_oeis_a216557

/-- Extend a prefix by one digit. A cut within the block 10 is completed by 0. -/
private theorem extend_right (w u v : Word) (h : u ++ v = step w) :
    ∃ r : Digit, ∃ t : Word, step t = u ++ [r] := by
  induction w generalizing u v with
  | nil =>
    have hu : u = [] := (List.append_eq_nil_iff.mp h).1
    exact ⟨2, [1], by subst u; decide⟩
  | cons d ds ih =>
    cases u with
    | nil => exact ⟨2, [1], by decide⟩
    | cons a as =>
      by_cases nine : d = 9
      · subst d
        change a :: (as ++ v) = 1 :: 0 :: step ds at h
        obtain ⟨ha, hh⟩ := List.cons.inj h
        subst a
        cases as with
        | nil => exact ⟨0, [9], by decide⟩
        | cons z zs =>
          obtain ⟨hz, hzrest⟩ := List.cons.inj hh
          subst z
          obtain ⟨r,t,ht⟩ := ih zs v hzrest
          exact ⟨r, 9 :: t, by change 1 :: 0 :: step t = _; rw [ht]; rfl⟩
      · simp only [step, List.flatMap_cons, bump, if_neg nine, List.singleton_append,
          List.cons_append, List.cons.injEq] at h
        obtain ⟨r,t,ht⟩ := ih as v h.2
        exact ⟨r, d :: t, by simpa [step, bump, nine, h.1] using congrArg (List.cons (d+1)) ht⟩

/-- Extend a suffix on the left, using a nonzero first input digit. A cut within
the block 10 is completed by 1. At a block boundary we prepend the output of 1. -/
private theorem extend_left (w u v : Word) (h : u ++ v = step w) :
    ∃ l : Digit, l ≠ 0 ∧ ∃ t, canonical t ∧ step t = l :: v := by
  induction w generalizing u v with
  | nil =>
    have hv : v = [] := (List.append_eq_nil_iff.mp h).2
    refine ⟨2, by decide, [1], Or.inr ⟨1, [], by decide, rfl⟩, ?_⟩
    subst v; decide
  | cons d ds ih =>
    cases u with
    | nil =>
      refine ⟨2, by decide, 1 :: d :: ds, Or.inr ⟨1,_,by decide,rfl⟩, ?_⟩
      change 2 :: step (d :: ds) = 2 :: v
      rw [← h]; rfl
    | cons a as =>
      by_cases nine : d = 9
      · subst d
        change a :: (as ++ v) = 1 :: 0 :: step ds at h
        obtain ⟨_, h⟩ := List.cons.inj h
        cases as with
        | nil =>
          refine ⟨1, by decide, 9 :: ds, Or.inr ⟨9,_,by decide,rfl⟩, ?_⟩
          change 1 :: 0 :: step ds = 1 :: v
          exact congrArg (List.cons 1) h.symm
        | cons z zs => exact ih zs v (List.cons.inj h).2
      · simp only [step, List.flatMap_cons, bump, if_neg nine, List.singleton_append,
          List.cons_append, List.cons.injEq] at h
        exact ih as v h.2

theorem OMA.solution : type_of% @OMA.S_oeis_a216557.main := by
  intro n _ missing
  have empty : {k : ℕ | 0 < k ∧ n.IsInfix (step^[k] n)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro k ⟨hk, h⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨u,v,eq⟩ := h
    obtain ⟨r,t,ht⟩ := extend_right _ (u++n) v eq
    obtain ⟨l,hl,s,hs,he⟩ := extend_left t u (n++[r]) (by simpa [List.append_assoc] using ht.symm)
    exact missing l r ⟨s,hs,by simpa [OMA.S_oeis_a216557.normalize, hl] using he⟩
  simp [returnTime, empty]

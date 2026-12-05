import OMAStatements.S_mo_198162

open OMA.S_mo_198162 OMA.S_mo_198162.Tree

private theorem fits_iff (a b : Tree) : fits a b = true ↔ below a b := by
  induction a generalizing b with
  | leaf =>
    simp only [fits, true_iff]
    intro w
    cases w <;> simp [leavesAt, nodes]
  | fork l r il ir =>
    cases b with
    | leaf =>
      simp only [fits, Bool.false_eq_true, false_iff]
      intro h
      have := h []
      simp [leavesAt, nodes] at this
    | fork u v =>
      simp only [fits, Bool.and_eq_true, il, ir]
      constructor
      · rintro ⟨hl, hr⟩ w
        cases w with
        | nil =>
          have h1 := hl []
          have h2 := hr []
          simp [leavesAt, nodes] at *
          omega
        | cons b w => cases b <;> simpa [leavesAt] using (by first | exact hl w | exact hr w)
      · intro h
        exact ⟨fun w => by simpa [leavesAt] using h (false :: w),
          fun w => by simpa [leavesAt] using h (true :: w)⟩

private theorem join_rule (l r : Tree) (hl : monotoneTree l) (hr : monotoneTree r) :
    monotoneTree (fork l r) ↔ compatible l r = true := by
  simp only [monotoneTree, hl, hr, true_and, ← fits_iff]
  cases l <;> cases r <;>
    simp_all [compatible, fits, monotoneTree, ← fits_iff, and_assoc, and_comm, and_left_comm]

private theorem member (k : ℕ) (t : Tree) :
    t ∈ level k ↔ nodes t = k ∧ monotoneTree t := by
  induction k using Nat.strong_induction_on generalizing t with
  | h k ih =>
    cases k with
    | zero => cases t <;> simp [level, nodes, monotoneTree]
    | succ k =>
      rw [level]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨i, ⟨l, r⟩, ⟨⟨hl, hr⟩, hc⟩, rfl⟩
        obtain ⟨h1, h2⟩ := (ih _ i.isLt l).mp hl
        obtain ⟨h3, h4⟩ := (ih (k-i.val) (by omega) r).mp hr
        exact ⟨by simp [nodes, h1, h3]; have := i.isLt; omega, (join_rule l r h2 h4).mpr hc⟩
      · rintro ⟨hk, hm⟩
        cases t with
        | leaf => simp [nodes] at hk
        | fork l r =>
          simp only [nodes] at hk
          have h1 := hm.1
          have h2 := hm.2.1
          let i : Fin (k+1) := ⟨nodes l, by omega⟩
          refine ⟨i, (l,r), ⟨⟨(ih _ i.isLt l).mpr ⟨rfl,h1⟩,
            (ih (k-i.val) (by omega) r).mpr ⟨?_,h2⟩⟩, (join_rule l r h1 h2).mp hm⟩,rfl⟩
          dsimp [i]
          omega

theorem OMA.solution : type_of% @OMA.S_mo_198162.main := by
  intro n hn
  let e : {t : Tree // nodes t + 1 = n ∧ monotoneTree t} ≃ ↥(level (n-1)) :=
    Equiv.subtypeEquivRight fun t => by rw [member]; exact and_congr_left fun _ => by omega
  simpa using Nat.card_congr e

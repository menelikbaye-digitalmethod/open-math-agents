import OMAStatements.S_arxiv_2603_08542

open OMA.S_arxiv_2603_08542 in
theorem OMA.step (π : ℤ → ℤ) (hπ : Function.Bijective π)
    (hL : ∀ a : ℤ, (leftSet π a).Finite) (hR : ∀ a : ℤ, (rightSet π a).Finite) (a : ℤ) :
    (L π (a + 1) : ℤ) - (R π (a + 1) : ℤ) = (L π a : ℤ) - (R π a : ℤ) := by
  obtain ⟨c, hc⟩ := hπ.2 (a + 1)
  have h1 : ∀ i, π i = a + 1 ↔ i = c := fun i =>
    ⟨fun h => hπ.1 (h.trans hc.symm), fun h => h ▸ hc⟩
  have h3 : π (a + 1) = a + 1 ↔ c = a + 1 := by
    rw [h1]; exact eq_comm
  have h2 : ∀ i, i = a + 1 → π i = π (a + 1) := fun i h => by rw [h]
  have mL : ∀ a i, i ∈ leftSet π a ↔ i ≤ a ∧ a < π i := fun _ _ => Iff.rfl
  have mR : ∀ a i, i ∈ rightSet π a ↔ a < i ∧ π i ≤ a := fun _ _ => Iff.rfl
  unfold L R
  rcases lt_trichotomy (π (a + 1)) (a + 1) with h | h | h
  · rcases lt_or_gt_of_ne (fun h' : c = a + 1 => by omega) with h' | h'
    · have eA : leftSet π a = insert c (leftSet π (a + 1)) := by
        ext i
        simp only [mL, Set.mem_insert_iff]
        have := h1 i; have := h2 i; omega
      have eB : rightSet π a = insert (a + 1) (rightSet π (a + 1)) := by
        ext i
        simp only [mR, Set.mem_insert_iff]
        have := h1 i; have := h2 i; omega
      rw [eA, eB, Set.ncard_insert_of_notMem (by rw [mL]; omega) (hL _),
        Set.ncard_insert_of_notMem (by rw [mR]; omega) (hR _)]
      push_cast; ring
    · have eA : leftSet π (a + 1) = leftSet π a := by
        ext i
        simp only [mL]
        have := h1 i; have := h2 i; omega
      have eB : insert (a + 1) (rightSet π (a + 1)) = insert c (rightSet π a) := by
        ext i
        simp only [mR, Set.mem_insert_iff]
        have := h1 i; have := h2 i; omega
      have := congrArg Set.ncard eB
      rw [Set.ncard_insert_of_notMem (by rw [mR]; omega) (hR _),
        Set.ncard_insert_of_notMem (by rw [mR]; omega) (hR _)] at this
      rw [eA]; omega
  · have eA : leftSet π (a + 1) = leftSet π a := by
      ext i
      simp only [mL]
      have := h1 i; have := h2 i; omega
    have eB : rightSet π (a + 1) = rightSet π a := by
      ext i
      simp only [mR]
      have := h1 i; have := h2 i; omega
    rw [eA, eB]
  · rcases lt_or_gt_of_ne (fun h' : c = a + 1 => by omega) with h' | h'
    · have eA : insert c (leftSet π (a + 1)) = insert (a + 1) (leftSet π a) := by
        ext i
        simp only [mL, Set.mem_insert_iff]
        have := h1 i; have := h2 i; omega
      have eB : rightSet π (a + 1) = rightSet π a := by
        ext i
        simp only [mR]
        have := h1 i; have := h2 i; omega
      have := congrArg Set.ncard eA
      rw [Set.ncard_insert_of_notMem (by rw [mL]; omega) (hL _),
        Set.ncard_insert_of_notMem (by rw [mL]; omega) (hL _)] at this
      rw [eB]; omega
    · have eA : leftSet π (a + 1) = insert (a + 1) (leftSet π a) := by
        ext i
        simp only [mL, Set.mem_insert_iff]
        have := h1 i; have := h2 i; omega
      have eB : rightSet π (a + 1) = insert c (rightSet π a) := by
        ext i
        simp only [mR, Set.mem_insert_iff]
        have := h1 i; have := h2 i; omega
      rw [eA, eB, Set.ncard_insert_of_notMem (by rw [mL]; omega) (hL _),
        Set.ncard_insert_of_notMem (by rw [mR]; omega) (hR _)]
      push_cast; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08542.main := by
  intro π hπ hL hR a b
  have key : ∀ a : ℤ, (OMA.S_arxiv_2603_08542.L π a : ℤ) - (OMA.S_arxiv_2603_08542.R π a : ℤ)
      = (OMA.S_arxiv_2603_08542.L π 0 : ℤ) - (OMA.S_arxiv_2603_08542.R π 0 : ℤ) := by
    intro a
    induction a using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [OMA.step π hπ hL hR, ih]
    | pred n ih =>
      have := OMA.step π hπ hL hR (-(n : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [← this, ih]
  rw [key a, key b]

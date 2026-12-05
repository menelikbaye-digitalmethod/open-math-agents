import OMAStatements.S_mo_480978

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_480978 Set

private theorem consistent {n : ℕ} (d : Deal n) (h : Hist n) :
    d ∈ candidates h ↔ play d h.length = h := by
  induction h with
  | nil => simp [candidates, play]
  | cons r h ih =>
    change (d ∈ candidates h ∧ record h d (fun i => strategy h i (d i)) = r) ↔
      record (play d h.length) d (fun i => strategy (play d h.length) i (d i)) ::
        play d h.length = r :: h
    rw [List.cons.injEq, ih]
    constructor
    · rintro ⟨ht, hr⟩
      exact ⟨by simpa only [ht] using hr, ht⟩
    · rintro ⟨hr, ht⟩
      exact ⟨ht, by simpa only [ht] using hr⟩

theorem OMA.solution : type_of% @OMA.S_mo_480978.main := by
  classical
  intro n _ h i x _ _ _ b
  let score := fun a : Bool => mass i x (candidates h ∩ {d | win h d i a})
  have fiber (a : Bool) : {d : Deal n | play d h.length = h ∧ win h d i a} =
      candidates h ∩ {d | win h d i a} := by
    ext d
    exact and_congr_left fun _ => (consistent d h).symm
  unfold survival
  rw [fiber, fiber]
  apply ENNReal.div_le_div_right
  change score b ≤ score (decide (score false ≤ score true))
  by_cases hle : score false ≤ score true
  · cases b <;> simp [hle]
  · cases b <;> simp [hle, le_of_not_ge hle]

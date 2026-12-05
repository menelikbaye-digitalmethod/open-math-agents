import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Exclude a recorded configuration using the intersection of top row 5 with its designated middle row. -/

namespace OMA.IsolatedRows723

open Finset

abbrev Row := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
abbrev Point := Fin 19 ⊕ Fin 92

lemma impossibleIntersection (M : Row → Point → Bool) (a : Fin 6) (b : Fin 37)
    (meet : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (balance : ∀ x : Fin 92,
      (univ.filter fun c : Fin 37 => M (.inr (.inl c)) (.inr x) = true).card +
      2 * (univ.filter fun t : Fin 6 => M (.inl t) (.inr x) = true).card = 4)
    (miss : ∀ p : Fin 19, M (.inl a) (.inl p) = true →
      M (.inr (.inl b)) (.inl p) = true → False)
    (cover : ∀ c : Fin 37, c ≠ b → ∃ p : Fin 19,
      M (.inr (.inl c)) (.inl p) = true ∧
      (M (.inl a) (.inl p) = true ∨ M (.inr (.inl b)) (.inl p) = true)) : False := by
  obtain ⟨p, hp, _⟩ := meet (.inl a) (.inr (.inl b)) (by simp)
  cases p with
  | inl p => exact miss p hp.1 hp.2
  | inr x =>
    let A := univ.filter fun t : Fin 6 => M (.inl t) (.inr x) = true
    let B := univ.filter fun c : Fin 37 => M (.inr (.inl c)) (.inr x) = true
    have hA : 0 < A.card := card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hp.1⟩⟩
    have hB : 0 < B.card := card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, hp.2⟩⟩
    have hx : B.card + 2 * A.card = 4 := balance x
    -- Both counts are positive, so the balance forces exactly two middle rows through x.
    obtain ⟨c, hc, hcb⟩ := exists_mem_ne (s := B) (by omega) b
    have hcx : M (.inr (.inl c)) (.inr x) = true := (mem_filter.mp hc).2
    obtain ⟨q, hcq, hq⟩ := cover c hcb
    -- The second middle row already meets one of the original rows at the marked point q.
    have noRepeat (l : Row) (hne : (.inr (.inl c) : Row) ≠ l)
        (hlx : M l (.inr x) = true) (hlq : M l (.inl q) = true) : False := by
      have eq := (meet (.inr (.inl c)) l hne).unique
        (y₁ := Sum.inr x) (y₂ := Sum.inl q) ⟨hcx, hlx⟩ ⟨hcq, hlq⟩
      cases eq
    rcases hq with ha | hb
    · exact noRepeat (.inl a) (by simp) hp.1 ha
    · exact noRepeat (.inr (.inl b)) (by simpa using hcb) hp.2 hb

lemma excludeEntry (M : Row → Point → Bool) (i : Fin 50)
    {layout : Fin 19 → Finset (Fin 6)} {rep : Fin 50 → Fin 37 → Finset (Fin 19)}
    {entries : List (Fin 50 × Fin 37)}
    (meet : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (balance : ∀ x : Fin 92,
      (univ.filter fun c : Fin 37 => M (.inr (.inl c)) (.inr x) = true).card +
      2 * (univ.filter fun t : Fin 6 => M (.inl t) (.inr x) = true).card = 4)
    (move : Equiv.Perm (Fin 19)) (rows : Equiv.Perm (Fin 6)) (middle : Equiv.Perm (Fin 37))
    (top : ∀ p a, a ∈ layout p ↔ M (.inl (rows a)) (.inl (move p)) = true)
    (triple : ∀ b, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true) =
      (rep i (middle b)).map move.toEmbedding)
    (hi : i ∈ entries.map Prod.fst)
    (catalogue : ∀ e ∈ entries,
      (∀ p ∈ rep e.1 e.2, 5 ∉ layout p) ∧
      ∀ c : Fin 37, c ≠ e.2 → ∃ p ∈ rep e.1 c, 5 ∈ layout p ∨ p ∈ rep e.1 e.2) :
    False := by
  obtain ⟨⟨j, d⟩, he, rfl⟩ := List.mem_map.mp hi
  obtain ⟨miss, cover⟩ := catalogue (j, d) he
  have incidence (c : Fin 37) (p : Fin 19) :
      p ∈ rep j (middle c) ↔ M (.inr (.inl c)) (.inl (move p)) = true := by
    simpa using ((Finset.ext_iff.mp (triple c)) (move p)).symm
  apply impossibleIntersection M (rows 5) (middle.symm d) meet balance
  · intro q htop hmid
    obtain ⟨p, rfl⟩ := move.surjective q
    have hmem := (incidence (middle.symm d) p).2 hmid
    exact miss p (by simpa using hmem) ((top p 5).2 htop)
  · intro c hne
    have hne' : middle c ≠ d := by
      intro h
      exact hne (by rw [← h, middle.symm_apply_apply])
    obtain ⟨p, hpc, hp⟩ := cover (middle c) hne'
    refine ⟨move p, (incidence c p).1 hpc, ?_⟩
    rcases hp with hp | hp
    · exact Or.inl ((top p 5).1 hp)
    · exact Or.inr ((incidence (middle.symm d) p).1 (by simpa using hp))

end OMA.IsolatedRows723

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro M i hLayout hRecorded hi
  obtain ⟨valid, _⟩ := hLayout
  obtain ⟨_, _, meet, _, _, _, _, _, balance⟩ := valid
  obtain ⟨move, rows, middle, top, triple⟩ := hRecorded
  apply IsolatedRows723.excludeEntry M i meet balance move rows middle top triple hi
  decide +kernel

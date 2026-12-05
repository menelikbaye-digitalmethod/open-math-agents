import OMAStatements.S_mo_64383

open OMA.S_mo_64383

theorem OMA.solution : type_of% @OMA.S_mo_64383.main := by
  classical
  intro V N
  have build (E : V → V → Prop) (s : V) (T : Set V) (hs : s ∈ T)
      (hn : ∀ v ∈ T, ∃ w ∈ T, E v w) : HasPath E s T := by
    have step (v : T) : ∃ w : T, E v.val w.val := by
      obtain ⟨w, hw, he⟩ := hn v v.property
      exact ⟨⟨w, hw⟩, he⟩
    let p : ℕ → T := Nat.rec ⟨s, hs⟩ (fun _ v => (step v).choose)
    exact ⟨fun i => (p i).val, rfl, fun i => (step (p i)).choose_spec, fun i => (p i).property⟩
  constructor
  · rintro ⟨s, E, hserial, hrep⟩
    constructor
    · intro X hX Y hXY
      obtain ⟨p, hroot, he, hp⟩ := (hrep X).mp hX
      exact (hrep Y).mpr ⟨p, hroot, he, fun i => hXY (hp i)⟩
    have hole (U : Rejected N s) : ∃ v ∈ U.val, ∀ w ∈ U.val, ¬ E v w := by
      by_contra! h
      exact U.property.2 ((hrep U.val).mpr (build E s U.val U.property.1 h))
    let c (U : Rejected N s) := (hole U).choose
    have allowed (v w : V) (he : E v w) : w ∉ forbidden c v := by
      rintro ⟨U, rfl, hw⟩
      exact (hole U).choose_spec.2 w hw he
    refine ⟨s, c, fun U => (hole U).choose_spec.1, ?_, ?_⟩
    · intro v
      obtain ⟨w, hw⟩ := hserial v
      exact ⟨w, allowed v w hw⟩
    · intro X hX
      obtain ⟨p, hs, he, hp⟩ := (hrep X).mp hX
      refine ⟨Set.range p, ?_, ⟨0, hs⟩, ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact hp i
      · rintro _ ⟨i, rfl⟩
        exact ⟨p (i + 1), ⟨i + 1, rfl⟩, allowed _ _ (he i)⟩
  · rintro ⟨up, s, c, hchoice, hserial, hpos⟩
    let E (v w : V) := w ∉ forbidden c v
    refine ⟨s, E, hserial, ?_⟩
    intro X
    constructor
    · intro hX
      obtain ⟨T, hTX, hs, hT⟩ := hpos X hX
      obtain ⟨p, hp, he, hmem⟩ := build E s T hs hT
      exact ⟨p, hp, he, fun i => hTX (hmem i)⟩
    · rintro ⟨p, hs, he, hmem⟩
      apply up (Set.range p) _ X (Set.range_subset_iff.mpr hmem)
      by_contra h
      let U : Rejected N s := ⟨Set.range p, ⟨0, hs⟩, h⟩
      obtain ⟨i, hi⟩ := hchoice U
      exact he i ⟨U, hi.symm, ⟨i + 1, rfl⟩⟩

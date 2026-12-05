import OMAStatements.S_mo_472243

open OMA.S_mo_472243

private theorem rayAlternative (S : Cut → Prop) (hc : CompactSet S)
    (p m : ℚ) (hpm : p < m) :
    (∃ x, S x ∧ x.lo p) ∨ (∀ x, S x → x.hi m) := by
  let W := {x : Cut // S x ∧ x.lo p}
  let U : Option W → Cut → Prop
    | none, x => x.hi m
    | some _, x => x.lo p
  have hOpen : ∀ i, OpenSet (U i) := by
    intro i x hx
    cases i with
    | none =>
      obtain ⟨a, ha⟩ := x.hasLo
      exact ⟨a, m, ha, hx, fun _ _ hy => hy⟩
    | some w =>
      obtain ⟨b, hb⟩ := x.hasHi
      exact ⟨p, b, hx, hb, fun _ hy _ => hy⟩
  obtain ⟨l, hl⟩ := hc (Option W) U hOpen (by
    intro x hx
    rcases x.located hpm with h | h
    · exact ⟨some ⟨x, hx, h⟩, h⟩
    · exact ⟨none, h⟩)
  have finiteCases (xs : List (Option W)) :
      Nonempty W ∨ ∀ i ∈ xs, i = none := by
    induction xs with
    | nil => exact Or.inr (fun i hi => (List.not_mem_nil hi).elim)
    | cons i is ih =>
      cases i with
      | some w => exact Or.inl ⟨w⟩
      | none =>
        rcases ih with hw | h
        · exact Or.inl hw
        · exact Or.inr (fun _ hk => (List.mem_cons.mp hk).elim id (h _))
  rcases finiteCases l with hw | he
  · obtain ⟨w⟩ := hw
    exact Or.inl ⟨w.val, w.property⟩
  · right
    intro x hx
    obtain ⟨i, hi, hu⟩ := hl x hx
    cases he i hi
    exact hu

theorem OMA.solution : type_of% @OMA.S_mo_472243.main := by
  intro trans between above S hS hB hc
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hB
  let L (q : ℚ) := ∃ x, S x ∧ x.lo q
  let R (q : ℚ) := ∃ t, t < q ∧ ∀ x, S x → x.hi t
  let s : Cut := {
    lo := L
    hi := R
    hasLo := by
      obtain ⟨p, hp⟩ := a.hasLo
      exact ⟨p, a, ha, hp⟩
    hasHi := by
      obtain ⟨t, ht⟩ := b.hasHi
      obtain ⟨q, htq⟩ := above t
      exact ⟨q, t, htq, fun x hx => (hb x hx).2 t ht⟩
    down := by
      rintro p q hpq ⟨x, hx, hq⟩
      exact ⟨x, hx, x.down hpq hq⟩
    up := by
      rintro p q hpq ⟨t, ht, h⟩
      exact ⟨t, trans ht hpq, h⟩
    roundLo := by
      rintro p ⟨x, hx, hp⟩
      obtain ⟨q, hpq, hq⟩ := x.roundLo hp
      exact ⟨q, hpq, x, hx, hq⟩
    roundHi := by
      rintro q ⟨t, ht, h⟩
      obtain ⟨m, htm, hmq⟩ := between ht
      exact ⟨m, hmq, t, htm, h⟩
    sep := by
      rintro p q ⟨x, hx, hp⟩ ⟨t, ht, h⟩
      exact trans (x.sep hp (h x hx)) ht
    located := by
      intro p q hpq
      obtain ⟨m, hpm, hmq⟩ := between hpq
      rcases rayAlternative S hc p m hpm with h | h
      · exact Or.inl h
      · exact Or.inr ⟨m, hmq, h⟩ }
  refine ⟨s, ?_, fun _ h => h⟩
  intro x hx
  refine ⟨fun _ h => ⟨x, hx, h⟩, ?_⟩
  rintro q ⟨t, ht, h⟩
  exact x.up ht (h x hx)

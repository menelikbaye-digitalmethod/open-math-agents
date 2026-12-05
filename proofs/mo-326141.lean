import OMAStatements.S_mo_326141

/-! Original formalization in PR #42549. Principal upper sets and strict
linear-extension tails suffice. Splitting at a linear minimum reduces both
the second piece and the intersection to erasing that minimum. -/
open OMA.S_mo_326141 Finset

theorem OMA.solution : type_of% @OMA.S_mo_326141.main := by
  intro α _ _ _
  classical
  let f : α →o LinearExtension α := toLinearExtension
  have hf : Function.Injective f := fun _ _ h => h
  let cut (a b : Option α) : Finset α :=
    univ.filter fun y => a.elim True (· ≤ y) ∧ b.elim True (fun x => f x < f y)
  let F := (univ : Finset (Option α × Option α)).image fun p => cut p.1 p.2
  have memC a b y : y ∈ cut a b ↔ a.elim True (· ≤ y) ∧ b.elim True (fun x => f x < f y) := by
    simp [cut]
  have family a b : cut a b ∈ F :=
    mem_image_of_mem (fun p : Option α × Option α => cut p.1 p.2) (mem_univ (a, b))
  have upper a b : IsUpperSet (cut a b : Set α) := by
    intro y z hyz hy
    have h := (memC a b y).mp hy
    apply (memC a b z).mpr
    exact ⟨by cases a; exacts [trivial, h.1.trans hyz],
      by cases b; exacts [trivial, h.2.trans_le (f.monotone hyz)]⟩
  have eraseCut {a b x} (hx : x ∈ cut a b) (hxMin : ∀ y ∈ cut a b, f x ≤ f y) :
      (cut a b).erase x = cut a (some x) := by
    ext y
    rw [mem_erase, memC a (some x) y]
    change (y ≠ x ∧ y ∈ cut a b) ↔ a.elim True (· ≤ y) ∧ f x < f y
    constructor
    · rintro ⟨hyx, hy⟩
      exact ⟨((memC a b y).1 hy).1, lt_of_le_of_ne (hxMin y hy) (fun e => hyx (hf e.symm))⟩
    · rintro ⟨hy, hxy⟩
      refine ⟨fun e => hxy.ne' (congrArg f e), (memC a b y).2 ⟨hy, ?_⟩⟩
      have h := ((memC a b x).1 hx).2
      cases b
      · trivial
      · exact h.trans hxy
  refine ⟨F, ?_, ⟨?_, ?_, ?_⟩⟩
  · simpa [pow_two] using (card_image_le (s := (univ : Finset (Option α × Option α)))
      (f := fun p => cut p.1 p.2))
  · have he : cut none none = univ := by ext y; simp [memC]
    exact he ▸ family none none
  · rintro U hU
    obtain ⟨⟨a,b⟩, _, rfl⟩ := mem_image.mp hU
    exact upper a b
  · intro U hU
    obtain ⟨⟨a,b⟩, _, rfl⟩ := mem_image.mp hU
    by_cases he : cut a b = ∅
    · exact .inl he
    by_cases hleast : ∃ x ∈ cut a b, ∀ y ∈ cut a b, x ≤ y
    · exact .inr (.inl hleast)
    obtain ⟨x, hx, hmin⟩ := exists_min_image (cut a b) f (nonempty_iff_ne_empty.mpr he)
    let V := cut (some x) none
    have v y : y ∈ V ↔ x ≤ y := by simp [V, memC]
    have hs : V ⊆ cut a b := fun y hy => upper a b ((v y).1 hy) hx
    have vp : V ⊂ cut a b := Finset.ssubset_iff_subset_ne.mpr ⟨hs, fun e =>
      hleast ⟨x, hx, fun y hy => (v y).1 (e.symm ▸ hy)⟩⟩
    have hw : (cut a b).erase x ∈ F := eraseCut hx hmin ▸ family a (some x)
    have hi : V ∩ (cut a b).erase x = V.erase x := by
      ext y
      simp only [mem_inter, mem_erase]
      exact ⟨fun ⟨hv, hn, _⟩ => ⟨hn, hv⟩, fun ⟨hn, hv⟩ => ⟨hv, hn, hs hv⟩⟩
    refine .inr (.inr ⟨V, family (some x) none, _, hw, vp, erase_ssubset hx, ?_, ?_⟩)
    · refine le_antisymm (union_subset hs (erase_subset _ _)) ?_
      intro y hy
      by_cases h : y = x
      · subst y
        exact mem_union_left _ ((v x).2 le_rfl)
      · exact mem_union_right _ (mem_erase.2 ⟨h, hy⟩)
    · rw [hi, eraseCut ((v x).2 le_rfl) (fun y hy => f.monotone ((v y).1 hy))]
      exact family (some x) (some x)

import OMAStatements.S_arxiv_1912_06302

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_06302.main := by
  intro n hn c symm uses
  have fin3 : ∀ x y z w : Fin 3, x ≠ y → z ≠ x → z ≠ y → w = x ∨ w = y ∨ w = z := by decide
  have ex3 : ∀ x y : Fin 3, ∃ z : Fin 3, z ≠ x ∧ z ≠ y := by decide
  have htwo : ∃ a b d, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ c a b = c a d ∧ c a b ≠ c b d := by
    by_contra! h
    have cl {x y z : Fin n} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) (e : c x y = c x z) :
        c y z = c x y := (h x y z h1 h2 h3 e).symm
    let a : Fin n := ⟨0, by omega⟩
    let v (k : Fin 4) : Fin n := ⟨k.1 + 1, by omega⟩
    obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin 4, c a (v i) = c a (v j) ∧ i ≠ j := by
      by_contra! hp
      have := Fintype.card_le_of_injective (fun k => c a (v k)) hp
      simp at this
    set b := v i; set d := v j; set f := c a b
    have hab : a ≠ b := fun e => by have := congrArg Fin.val e; simp [a, b, v] at this
    have had : a ≠ d := fun e => by have := congrArg Fin.val e; simp [a, d, v] at this
    have hbd : b ≠ d := fun e => hne (Fin.ext (by have := congrArg Fin.val e; simp [b, d, v] at this; omega))
    have hbd_f : c b d = f := cl hab had hbd hij
    have hall : ∀ z, a ≠ z → c a z = f := by
      intro z haz
      by_cases hz : z = b ∨ z = d
      · rcases hz with rfl | rfl; exact rfl; exact hij.symm
      push Not at hz
      by_contra hne
      have aux {u : Fin n} (hau : a ≠ u) (huz : u ≠ z) (huf : c a u = f) :
          c z u ≠ f ∧ c z u ≠ c a z :=
        ⟨fun e => hne ((cl hau.symm huz haz (by rw [symm u a, huf, symm u z, e])).trans (by rw [symm u a, huf])),
         fun e => hne ((symm a z).trans ((cl haz.symm huz.symm hau (by rw [symm z a, e])).symm.trans huf))⟩
      obtain ⟨h1, h2⟩ := aux hab hz.1.symm rfl
      obtain ⟨h3, h4⟩ := aux had hz.2.symm hij.symm
      have hez : c z b = c z d := by
        rcases fin3 f (c a z) (c z b) (c z d) (Ne.symm hne) h1 h2 with e | e | e
        · exact absurd e h3
        · exact absurd e h4
        · exact e.symm
      exact h1 ((cl hz.1 hz.2 hbd hez).symm.trans hbd_f)
    obtain ⟨g, hg, _⟩ := ex3 f f
    obtain ⟨u, w, huw, hcuw⟩ := uses g
    apply hg; rw [← hcuw]
    by_cases hu : a = u
    · subst u; exact hall w huw
    by_cases hw : a = w
    · subst w; exact (symm u a).trans (hall u hu)
    exact (cl hu hw huw ((hall u hu).trans (hall w hw).symm)).trans (hall u hu)
  obtain ⟨a, b, d, hab, had, hbd, hsame, hdiff⟩ := htwo
  obtain ⟨g, hg1, hg2⟩ := ex3 (c a b) (c b d)
  obtain ⟨u, v, huv, huvg⟩ := uses g
  by_contra! noR
  have out : ∀ p q, p ≠ q → c p q = g → p ≠ a ∧ p ≠ b ∧ p ≠ d := by
    intro p q hpq hpg
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · have : q ≠ p ∧ q ≠ b ∧ q ≠ d := by grind
      have := noR d b p q hbd.symm had.symm this.2.2.symm hab.symm this.2.1.symm hpq; grind
    · have : q ≠ a ∧ q ≠ p ∧ q ≠ d := by grind
      have := noR a d p q had hab this.1.symm hbd.symm this.2.2.symm hpq; grind
    · have : q ≠ a ∧ q ≠ b ∧ q ≠ p := by grind
      have := noR a b p q hab had this.1.symm hbd this.2.1.symm hpq; grind
  obtain ⟨hua, hub, hud⟩ := out u v huv huvg
  obtain ⟨hva, hvb, hvd⟩ := out v u huv.symm ((symm v u).trans huvg)
  rcases fin3 (c a b) (c b d) g (c b u) hdiff hg1 hg2 with h1 | h1 | h1
  · have := noR d b u v hbd.symm hud.symm hvd.symm hub.symm hvb.symm huv; grind
  · have := noR a b u v hab hua.symm hva.symm hub.symm hvb.symm huv; grind
  · have := noR a d b u had hab hua.symm hbd.symm hud.symm hub.symm; grind

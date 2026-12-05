import OMAStatements.S_mo_311559

universe u

namespace ZetaAux

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- A maximal chain, in a usable form. -/
def Full (D : Set B) : Prop :=
  (∀ x ∈ D, ∀ y ∈ D, x ≤ y ∨ y ≤ x) ∧ ∀ x, (∀ c ∈ D, c ≤ x ∨ x ≤ c) → x ∈ D

def Dc (D : Set B) : Set B := {x | xᶜ ∈ D}

theorem Dc_Dc (D : Set B) : Dc (Dc D) = D := by
  ext x; simp [Dc]

theorem full_Dc {D : Set B} (h : Full D) : Full (Dc D) := by
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
  · rcases h.1 _ hx _ hy with h1 | h1
    · right; exact compl_le_compl_iff_le.mp h1
    · left; exact compl_le_compl_iff_le.mp h1
  · show xᶜ ∈ D
    apply h.2
    intro c hc
    have : cᶜ ∈ Dc D := by simp [Dc, hc]
    rcases hx _ this with h1 | h1
    · right; exact compl_le_iff_compl_le.mp h1
    · left; exact le_compl_comm.mp h1

theorem full_maxChain : Full (maxChain (· ≤ ·) : Set B) := by
  have hm := maxChain_spec (r := (· ≤ · : B → B → Prop))
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
  · by_cases hxy : x = y
    · left; exact hxy.le
    · exact hm.1 hx hy hxy
  · have hc : IsChain (· ≤ ·) (insert x (maxChain (· ≤ ·) : Set B)) :=
      hm.1.insert fun c hc _ => (hx c hc).symm
    have := hm.2 hc (Set.subset_insert _ _)
    rw [this]; exact Set.mem_insert _ _

def P (D : Set B) (b : B) : B := sSup {c | c ∈ D ∧ c ≤ b}

theorem P_le (D : Set B) (b : B) : P D b ≤ b := sSup_le fun _ hc => hc.2

theorem P_mono (D : Set B) {b b' : B} (h : b ≤ b') : P D b ≤ P D b' :=
  sSup_le_sSup fun _ hc => ⟨hc.1, hc.2.trans h⟩

theorem compl_le_of_sup_eq_top {b c : B} (h : b ⊔ c = ⊤) : cᶜ ≤ b := by
  have : cᶜ = cᶜ ⊓ (b ⊔ c) := by rw [h, inf_top_eq]
  rw [this, inf_sup_left, compl_inf_self, sup_bot_eq]
  exact inf_le_right

theorem disj {D : Set B} (h : Full D) {b : B} (hb : b ≠ ⊤) : P D b ⊓ P (Dc D) b = ⊥ := by
  have : P D b ≤ (P (Dc D) b)ᶜ := by
    refine sSup_le fun c hc => ?_
    rw [le_compl_iff_disjoint_right]
    apply disjoint_sSup_iff.mpr
    intro x hx
    rcases h.1 _ hc.1 _ hx.1 with h1 | h1
    · exact le_compl_iff_disjoint_right.mp h1
    · exfalso; apply hb
      have h2 : cᶜ ≤ b := (compl_le_iff_compl_le.mp h1).trans hx.2
      exact top_le_iff.mp (by rw [← sup_compl_eq_top (x := c)]; exact sup_le hc.2 h2)
  exact disjoint_iff.mp (le_compl_iff_disjoint_right.mp this)

theorem supcond {D : Set B} (h : Full D) (hat : ∀ a : B, ¬ IsAtom a) {b : B} (hb : b ≠ ⊤) :
    (⨆ (b' : {b : B // b ≠ ⊤}) (_ : b ≤ b'), P D b') = (P (Dc D) b)ᶜ := by
  apply le_antisymm
  · refine iSup₂_le fun b' hbb' => ?_
    rw [le_compl_iff_disjoint_right, disjoint_iff]
    exact le_bot_iff.mp ((inf_le_inf_left _ (P_mono _ hbb')).trans (disj h b'.2).le)
  · set L : Set B := {c | c ∈ D ∧ ¬ cᶜ ≤ b} with hL
    set l := sSup L with hl
    set m := (P (Dc D) b)ᶜ with hmdef
    have hS : ∀ c ∈ D, cᶜ ≤ b → m ≤ c := by
      intro c hc hcb
      rw [hmdef, compl_le_iff_compl_le]
      exact le_sSup ⟨by simp [Dc, hc], hcb⟩
    have hLm : l ≤ m := by
      refine sSup_le fun c hc => ?_
      rw [hmdef, le_compl_iff_disjoint_right]
      apply disjoint_sSup_iff.mpr
      intro x hx
      rcases h.1 _ hc.1 _ hx.1 with h1 | h1
      · exact (le_compl_iff_disjoint_right).mp h1
      · exact absurd ((compl_le_iff_compl_le.mp h1).trans hx.2) hc.2
    have hml : m ≤ l := by
      by_contra hne
      have hd : m ⊓ lᶜ ≠ ⊥ := by
        intro h0
        exact hne (by rwa [← sdiff_eq, sdiff_eq_bot_iff] at h0)
      obtain ⟨e, he, hed⟩ : ∃ e, e < m ⊓ lᶜ ∧ e ≠ ⊥ := by
        have := hat (m ⊓ lᶜ)
        simp only [IsAtom, not_and, not_forall] at this
        obtain ⟨e, he, hne⟩ := this hd
        exact ⟨e, he, hne⟩
      have hem : e ≤ m := he.le.trans inf_le_left
      have hel : e ≤ lᶜ := he.le.trans inf_le_right
      have hx : l ⊔ e ∈ D := by
        apply h.2
        intro c hc
        by_cases hcb : cᶜ ≤ b
        · right; exact sup_le (hLm.trans (hS c hc hcb)) (hem.trans (hS c hc hcb))
        · left; exact (le_sSup ⟨hc, hcb⟩ : c ≤ l).trans le_sup_left
      by_cases hxb : (l ⊔ e)ᶜ ≤ b
      · have h1 := hS _ hx hxb
        have : m ⊓ lᶜ ≤ e := by
          calc m ⊓ lᶜ ≤ (l ⊔ e) ⊓ lᶜ := inf_le_inf_right _ h1
            _ = e ⊓ lᶜ := by rw [inf_sup_right, inf_compl_self, bot_sup_eq]
            _ ≤ e := inf_le_left
        exact absurd (lt_of_lt_of_le he this) (lt_irrefl _)
      · have h1 : l ⊔ e ≤ l := le_sSup ⟨hx, hxb⟩
        have : e ≤ l ⊓ lᶜ := le_inf (le_sup_right.trans h1) hel
        rw [inf_compl_self] at this
        exact hed (le_bot_iff.mp this)
    refine hml.trans (sSup_le fun c hc => ?_)
    have hne : b ⊔ c ≠ ⊤ := fun h0 => hc.2 (compl_le_of_sup_eq_top h0)
    exact le_iSup₂_of_le (f := fun (b' : {b : B // b ≠ ⊤}) (_ : b ≤ b') => P D b')
      ⟨b ⊔ c, hne⟩ le_sup_left (le_sSup ⟨hc.1, le_sup_right⟩)

end ZetaAux

open ZetaAux in
theorem OMA.solution : type_of% @OMA.S_mo_311559.main := by
  intro B _ hat
  set D : Set B := maxChain (· ≤ ·)
  have hD : Full D := full_maxChain
  refine ⟨fun b => (P D b, P (Dc D) b), ⟨fun b => ⟨P_le _ _, P_le _ _⟩, fun b => disj hD b.2⟩,
    fun b b' h => ⟨P_mono _ h, P_mono _ h⟩, fun b => ⟨?_, ?_⟩⟩
  · exact supcond hD hat b.2
  · have := supcond (full_Dc hD) hat b.2
    rw [Dc_Dc] at this
    exact this

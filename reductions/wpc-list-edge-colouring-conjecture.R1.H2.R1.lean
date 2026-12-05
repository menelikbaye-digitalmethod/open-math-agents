import OMAReductions.R_wpc_list_edge_colouring_conjecture_R1

/-!
# Restrict the list edge-colouring conjecture to large order and small palettes

The bounded-order input is Ohba's theorem (Noel–Reed–Wu, arXiv:1211.1999)
applied to the simple conflict graph on the edges of the multigraph.
Its order is `|E|` and its chromatic number is `chromaticIndex ends`.
The project has an accepted proof at `proofs/OhbaConjecture.ohba_conjecture.lean`.

For the remaining large-order branch, the Small Pot Lemma of Kierstead and
Reed–Sudakov replaces a failed list assignment by one whose union has fewer
colours than edges. The proof below uses a maximal Hall-deficient set.
-/
namespace OMA.R_wpc_list_edge_colouring_conjecture_R1_H2_R1

open OMA.S_wpc_list_edge_colouring_conjecture Finset

/-- A failed assignment with uniform lists has a failed assignment on the
    same relation, with the same list size and fewer colours than objects. -/
private theorem small_pot {E C : Type*} [Fintype E] [DecidableEq C] (adj : E → E → Prop)
    (hirr : ∀ a, ¬ adj a a) (k : ℕ) (L : E → Finset C) (hL : ∀ e, (L e).card = k)
    (bad : ¬ ∃ c : E → C, (∀ a b, adj a b → c a ≠ c b) ∧ ∀ a, c a ∈ L a) :
    ∃ L' : E → Finset C, (∀ e, (L' e).card = k) ∧
      (univ.biUnion L').card < Fintype.card E ∧ (¬ ∃ c : E → C, (∀ a b, adj a b → c a ≠ c b) ∧ ∀ a, c a ∈ L' a) := by
  classical
  have hdef : ∃ S : Finset E, (S.biUnion L).card < S.card := by
    by_contra! hn
    obtain ⟨c, ci, cm⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp hn
    exact bad ⟨c, fun a b h hab => hirr b (ci hab ▸ h), cm⟩
  let sets := univ.filter (fun S : Finset E => (S.biUnion L).card < S.card)
  have hsets : sets.Nonempty := by
    obtain ⟨S, hS⟩ := hdef
    exact ⟨S, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
  obtain ⟨S, hS, hmax⟩ := sets.exists_max_image card hsets
  let P := S.biUnion L
  have hP : P.card < S.card := (mem_filter.mp hS).2
  let Outside := {e : E // e ∉ S}
  let outsideLists (e : Outside) := L e.val \ P
  have outHall (T : Finset Outside) : T.card ≤ (T.biUnion outsideLists).card := by
    by_contra! ht
    let U : Finset E := T.image Subtype.val
    have hUcard : U.card = T.card := card_image_of_injective T Subtype.val_injective
    have hdisj : Disjoint S U := by
      apply disjoint_left.mpr
      intro a ha hau
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hau
      exact u.property ha
    have hcard : (S ∪ U).card = S.card + T.card := by rw [card_union_of_disjoint hdisj, hUcard]
    have hsub : (S ∪ U).biUnion L ⊆ P ∪ T.biUnion outsideLists := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
      by_cases hxP : x ∈ P
      · exact mem_union_left _ hxP
      · have heU : e ∈ U := (mem_union.mp he).resolve_left fun heS => hxP (mem_biUnion.mpr ⟨e, heS, hxe⟩)
        obtain ⟨u, hu, rfl⟩ := mem_image.mp heU
        exact mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hxe, hxP⟩⟩)
    have hsmall : ((S ∪ U).biUnion L).card < (S ∪ U).card := by
      calc
        _ ≤ (P ∪ T.biUnion outsideLists).card := card_le_card hsub
        _ ≤ P.card + (T.biUnion outsideLists).card := card_union_le _ _
        _ < _ := by rw [hcard]; omega
    have hlarge := hmax (S ∪ U) (mem_filter.mpr ⟨mem_univ _, hsmall⟩)
    rw [hcard] at hlarge
    omega
  obtain ⟨d, dinj, dm⟩ := (all_card_le_biUnion_card_iff_exists_injective outsideLists).mp outHall
  have hSpos : 0 < S.card := by omega
  obtain ⟨e₀, he₀⟩ := card_pos.mp hSpos
  have incl (e : E) (he : e ∈ S) : L e ⊆ P := fun c hc => mem_biUnion.mpr ⟨e, he, hc⟩
  let L' (e : E) := if e ∈ S then L e else L e₀
  have hL' (e : E) : (L' e).card = k := by by_cases he : e ∈ S <;> simp [L', he, hL]
  have pot : univ.biUnion L' ⊆ P := by
    intro c hc
    obtain ⟨e, _, he⟩ := mem_biUnion.mp hc
    by_cases h : e ∈ S
    · exact incl e h (by simpa [L', h] using he)
    · exact incl e₀ he₀ (by simpa [L', h] using he)
  refine ⟨L', hL', (card_le_card pot).trans_lt (hP.trans_le (card_le_univ S)), ?_⟩
  intro h
  obtain ⟨c, cprop, cm⟩ := h
  let recolor (e : E) : C := if he : e ∈ S then c e else d ⟨e, he⟩
  have hinside (e : E) (he : e ∈ S) : c e ∈ L e := by simpa [L', he] using cm e
  refine bad ⟨recolor, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simpa [recolor, ha, hb] using cprop a b hab
    · have h₁ := incl a ha (hinside a ha)
      have h₂ := (mem_sdiff.mp (dm ⟨b, hb⟩)).2
      have hne : c a ≠ d ⟨b, hb⟩ := by intro h; exact h₂ (by rw [← h]; exact h₁)
      simpa [recolor, ha, hb] using hne
    · have h₁ := (mem_sdiff.mp (dm ⟨a, ha⟩)).2
      have h₂ := incl b hb (hinside b hb)
      have hne : d ⟨a, ha⟩ ≠ c b := by intro h; exact h₁ (by rw [h]; exact h₂)
      simpa [recolor, ha, hb] using hne
    · simp only [recolor, dif_neg ha, dif_neg hb]
      intro hEq
      have heq : a = b := congrArg Subtype.val (dinj hEq)
      subst b
      exact hirr a hab
  · intro e
    by_cases he : e ∈ S
    · simpa [recolor, he] using hinside e he
    · simpa [recolor, he] using (mem_sdiff.mp (dm ⟨e, he⟩)).1


/-- The consequence of Ohba's theorem for the edge-conflict graph. -/
def H1 : Prop := ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    Fintype.card E ≤ 2 * chromaticIndex ends + 1 →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = chromaticIndex ends) →
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e

/-- The remaining connected nonbipartite case, with strictly fewer colours than edges. -/
def H2 : Prop := ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) →
    (¬ ∃ side : V → Bool, ∀ e : E, ∀ u v : V, ends e = s(u, v) → side u ≠ side v) →
    (∀ e f : E, Relation.ReflTransGen (Adj ends) e f) →
    4 ≤ chromaticIndex ends →
    2 * chromaticIndex ends + 1 < Fintype.card E →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = chromaticIndex ends) →
    (Finset.univ.biUnion L).card < Fintype.card E →
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e

theorem main : H1 → H2 → OMA.R_wpc_list_edge_colouring_conjecture_R1.H2 := by
  intro bounded large V E _ ends hloop hnobip hconn hk _ L hL
  by_cases hs : Fintype.card E ≤ 2 * chromaticIndex ends + 1
  · exact bounded V E ends hs L hL
  · by_contra hbad
    obtain ⟨L', hL', hpot, hbad'⟩ :=
      small_pot (Adj ends) (fun e h => h.1 rfl) (chromaticIndex ends) L hL hbad
    exact hbad' (large V E ends hloop hnobip hconn hk (Nat.lt_of_not_ge hs) L' hL' hpot)

end OMA.R_wpc_list_edge_colouring_conjecture_R1_H2_R1

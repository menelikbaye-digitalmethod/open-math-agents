import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2

/-! Molloy and Reed, A bound on the total chromatic number, sections 3–7.
Thin only the one-hop neighbourhoods. Hall matching gives disjoint recipients
for the candidate lists, after which ordinary greedy list colouring suffices. -/

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R2

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {d : ℕ} (e : G.edgeSet → Fin (d + 1))

theorem match_rows {I R : Type*} [Fintype I] [DecidableEq R] (rows : I → Finset R)
    {s : ℕ} (hs : 0 < s) (hleft : ∀ i, s ≤ (rows i).card)
    (hright : ∀ r, (univ.filter fun i => r ∈ rows i).card ≤ s) :
    ∃ m : I → R, Function.Injective m ∧ ∀ i, m i ∈ rows i := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' rows).mp
  intro S
  refine Nat.le_of_mul_le_mul_right ?_ hs
  apply card_mul_le_card_mul (fun i r => r ∈ rows i)
  · intro i hi
    apply (hleft i).trans
    apply card_le_card
    intro r hr
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hr⟩,hr⟩
  · intro r _
    exact (card_le_card (filter_subset_filter (fun i => r ∈ rows i) (subset_univ S))).trans (hright r)

open Classical in
theorem finish
    (he : ∀ a b : G.edgeSet, a ≠ b →
      (∃ u, u ∈ (a : Sym2 V) ∧ u ∈ (b : Sym2 V)) → e a ≠ e b)
    (W : Finset V) (g : V → Fin (d+1))
    (hp : ∀ x ∉ W, ∀ y ∉ W, G.Adj x y → g x ≠ g y)
    {B : ℕ} (hb : ∀ u, {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet,
      ∃ v ∈ a, v ∉ W ∧ g v = e ⟨a,ha⟩}.ncard ≤ B)
    {s : ℕ} (hs : 0 < s) (sparse : ∀ u, ((G.neighborFinset u) ∩ W).card ≤ s)
    (slack : ∀ x ∈ W, (s+1)*s ≤
      (univ.filter fun a : Fin (d+1) => ∀ y ∉ W, G.Adj x y → a ≠ g y).card) :
    ∃ f : V → Fin (d+1), (∀ x y, G.Adj x y → f x ≠ f y) ∧ ∀ u,
      {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, f v = e ⟨a,ha⟩}.ncard ≤ B+2 := by
  classical
  let hit (x : V) (a : Fin (d+1)) (u : V) : Prop := ∃ h : s(x,u) ∈ G.edgeSet, a = e ⟨s(x,u),h⟩
  let A (x : V) := univ.filter fun a : Fin (d+1) => ∀ y ∉ W, G.Adj x y → a ≠ g y
  have unique_hit {x u v : V} {a : Fin (d+1)}
      (hu : hit x a u) (hv : hit x a v) : u = v := by
    obtain ⟨hu,ha⟩ := hu
    obtain ⟨hv,hb⟩ := hv
    by_contra h
    apply he ⟨_,hu⟩ ⟨_,hv⟩ _ ⟨x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ (ha.symm.trans hb)
    intro h'
    exact h ((Sym2.mkEmbedding x).injective (congrArg Subtype.val h'))
  let R := V ⊕ (V × Fin (d+1))
  let dest (x : V) (a : Fin (d+1)) : R := if h : ∃ u, hit x a u then
    Sum.inl h.choose else Sum.inr (x,a)
  have dest_hit {x a u} (h : hit x a u) : dest x a = Sum.inl u := by
    have ex := Exists.intro u h
    simp only [dest,dif_pos ex]
    exact congrArg Sum.inl (unique_hit ex.choose_spec h)
  have dest_real {x a u} (h : dest x a = Sum.inl u) : hit x a u := by
    unfold dest at h
    split at h
    · rename_i hex
      exact Sum.inl.inj h ▸ hex.choose_spec
    · contradiction
  have dest_private {x a p} (h : dest x a = Sum.inr p) : (x,a) = p := by
    unfold dest at h
    split at h
    · contradiction
    · exact Sum.inr.inj h
  have dinj (x : V) : Function.Injective (dest x) := by
    intro a b h
    cases hval : dest x a with
    | inl u => exact (dest_real hval).choose_spec.trans (dest_real (h.symm.trans hval)).choose_spec.symm
    | inr p => exact congrArg Prod.snd ((dest_private hval).trans (dest_private (h.symm.trans hval)).symm)
  let I := Fin (s+1)
  let J := Fin s
  have embedding (x : W) : Nonempty ((I × J) ↪ ↥(A x)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [I,J,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
      (show (s+1)*s ≤ (A x).card from slack x x.property)
  let colour (x : W) (p : I × J) := ((embedding x).some p).val
  have cinj (x : W) : Function.Injective (colour x) := fun _ _ h =>
    (embedding x).some.injective (Subtype.ext h)
  let res (x : W) (p : I × J) := dest x (colour x p)
  have rinj (x : W) : Function.Injective (res x) := (dinj x).comp (cinj x)
  let rows (z : W × I) := univ.image fun j : J => res z.1 (z.2,j)
  have hleft (z : W × I) : s ≤ (rows z).card := by
    have inj : Function.Injective (fun j : J => res z.1 (z.2,j)) := fun _ _ eq =>
      congrArg Prod.snd (rinj z.1 eq)
    simp [rows,card_image_of_injective _ inj,J]
  have source {r : R} {z : W × I} (h : r ∈ rows z) : ∃ j, res z.1 (z.2,j) = r := by
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    exact ⟨j,hj⟩
  have hright (r : R) : (univ.filter fun z => r ∈ rows z).card ≤ s := by
    let S := univ.filter fun z => r ∈ rows z
    have get {z : W × I} (hz : z ∈ S) := source (mem_filter.mp hz).2
    have inj : (↑S : Set (W × I)).InjOn (fun z => z.1.val) := by
      rintro ⟨x,i⟩ hx ⟨y,k⟩ hy hxy
      obtain rfl : x = y := Subtype.ext hxy
      obtain ⟨j,hj⟩ := get hx
      obtain ⟨l,hl⟩ := get hy
      have eq : (i,j) = (k,l) := rinj x (hj.trans hl.symm)
      exact congrArg (Prod.mk x) (congrArg Prod.fst eq)
    cases r with
    | inl u =>
      apply (card_le_card_of_injOn _ ?_ inj).trans (sparse u)
      intro z hz
      obtain ⟨j,hj⟩ := get hz
      have h := dest_real hj
      exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr (G.mem_edgeSet.mp h.choose).symm,z.1.property⟩
    | inr p =>
      have bound : S.card ≤ ({p.1} : Finset V).card := by
        apply card_le_card_of_injOn _ ?_ inj
        intro z hz
        obtain ⟨j,hj⟩ := get hz
        exact mem_singleton.mpr (congrArg Prod.fst (dest_private hj))
      exact bound.trans (by rw [card_singleton]; omega)
  obtain ⟨m,hm,hmrow⟩ := match_rows rows hs hleft hright
  choose j hj using fun z => source (hmrow z)
  let cand (x : W) (i : I) := colour x (i,j (x,i))
  have match_eq (x : W) (i : I) : dest x (cand x i) = m (x,i) := hj (x,i)
  let palette (x : W) := univ.image (cand x)
  have large (x : W) : (palette x).card = s+1 := by
    have inj : Function.Injective (cand x) := fun i k h => congrArg Prod.fst (cinj x h)
    simp [palette,card_image_of_injective _ inj,I]
  have greedy : ∀ S ⊆ W, ∃ c : V → Fin (d+1),
      (∀ x (hx : x ∈ W), x ∈ S → c x ∈ palette ⟨x,hx⟩) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨g,by simp,by simp⟩
    | @insert x S hx ih =>
      intro sub
      obtain ⟨hxW,hSW⟩ := insert_subset_iff.mp sub
      obtain ⟨c,hc,hpS⟩ := ih hSW
      let banned := ((G.neighborFinset x) ∩ S).image c
      have small : banned.card ≤ s := card_image_le.trans ((card_le_card
        (inter_subset_inter_left hSW)).trans (sparse x))
      obtain ⟨a,ha,free⟩ := exists_mem_notMem_of_card_lt_card
        (show banned.card < (palette ⟨x,hxW⟩).card by rw [large]; omega)
      have fresh (y) (hy : y ∈ S) (hxy : G.Adj x y) : a ≠ c y := by
        rintro rfl
        exact free (mem_image_of_mem _ (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hxy,hy⟩))
      refine ⟨Function.update c x a,?_,?_⟩
      · intro y hyW hy
        rcases mem_insert.mp hy with rfl | hy
        · simpa using ha
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hy hx)] using hc y hyW hy
      · intro y hy z hz hAdj
        by_cases eq : y = x
        · subst y
          simpa [Function.update_of_ne hAdj.ne.symm] using fresh z ((mem_insert.mp hz).resolve_left hAdj.ne.symm) hAdj
        · by_cases eq' : z = x
          · subst z
            simpa [Function.update_of_ne eq] using (fresh y ((mem_insert.mp hy).resolve_left eq) hAdj.symm).symm
          · simpa [Function.update_of_ne eq,Function.update_of_ne eq'] using
              hpS y ((mem_insert.mp hy).resolve_left eq) z ((mem_insert.mp hz).resolve_left eq') hAdj
  obtain ⟨c,hc',hproper⟩ := greedy W Subset.rfl
  have pick (x : V) (hx : x ∈ W) : ∃ i, cand ⟨x,hx⟩ i = c x := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (hc' x hx hx)
    exact ⟨i,hi⟩
  have hc (x : V) (hx : x ∈ W) : c x ∈ A x := by
    obtain ⟨i,hi⟩ := pick x hx
    rw [← hi]
    exact ((embedding ⟨x,hx⟩).some _).property
  have separate {x y u} (hx : x ∈ W) (hy : y ∈ W) (h : hit x (c x) u) (h' : hit y (c y) u) : x = y := by
    obtain ⟨i,hi⟩ := pick x hx
    obtain ⟨k,hk⟩ := pick y hy
    have e1 := match_eq ⟨x,hx⟩ i
    have e2 := match_eq ⟨y,hy⟩ k
    rw [hi,dest_hit h] at e1
    rw [hk,dest_hit h'] at e2
    exact congrArg (fun z : W × I => z.1.val) (hm (e1.symm.trans e2))
  let f (x : V) := if x ∈ W then c x else g x
  refine ⟨f,?_,?_⟩
  · intro x y hadj
    by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> simp only [f,if_pos,hx,hy]
    · exact hproper x hx y hy hadj
    · exact (mem_filter.mp (hc x hx)).2 y hy hadj
    · exact Ne.symm ((mem_filter.mp (hc y hy)).2 x hx hadj.symm)
    · exact hp x hx y hy hadj
  · intro u
    let old : Set (Sym2 V) := {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, v ∉ W ∧ g v = e ⟨a,ha⟩}
    let self : Set (Sym2 V) := {a | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, f u = e ⟨a,ha⟩}
    let incoming : Set (Sym2 V) := {a | ∃ x ∈ W, a = s(x,u) ∧ hit x (c x) u}
    have hself : self.ncard ≤ 1 := by
      apply (Set.ncard_le_one (Set.toFinite self)).mpr
      rintro a ⟨hu,ha,hea⟩ b ⟨hv,hb,heb⟩
      by_contra h
      exact he ⟨_,ha⟩ ⟨_,hb⟩ (fun eq => h (congrArg Subtype.val eq)) ⟨u,hu,hv⟩ (hea.symm.trans heb)
    have hin : incoming.ncard ≤ 1 := by
      apply (Set.ncard_le_one (Set.toFinite incoming)).mpr
      rintro a ⟨x,hx,rfl,hitx⟩ b ⟨y,hy,rfl,hity⟩
      by_cases eq : x = y
      · rw [eq]
      · exact (eq (separate hx hy hitx hity)).elim
    have sub : {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, f v = e ⟨a,ha⟩} ⊆
        (old ∪ self) ∪ incoming := by
      rintro a ⟨hu,ha,v,hv,eq⟩
      by_cases hw : v ∈ W
      · by_cases h : v = u
        · subst v
          exact Or.inl (Or.inr ⟨hu,ha,eq⟩)
        · obtain rfl := (Sym2.mem_and_mem_iff h).mp ⟨hv,hu⟩
          exact Or.inr ⟨v,hw,rfl,ha,by simpa [f,hw] using eq⟩
      · exact Or.inl (Or.inl ⟨hu,ha,v,hv,hw,by simpa [f,hw] using eq⟩)
    have h₁ := Set.ncard_le_ncard sub
    have h₂ := Set.ncard_union_le (old ∪ self) incoming
    have h₃ := Set.ncard_union_le old self
    have hold : old.ncard ≤ B := hb u
    omega

/-- Phases 1–3 provide a proper partial colouring with uniformly bounded
reject degree and a positive fraction of the palette in reserve. -/
def H1 : Prop := open Classical in
  ∃ D B k : ℕ, 0 < k ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), D ≤ d → G.IsRegularOfDegree d →
  ∀ e : G.edgeSet → Fin (d+1), (∀ a b : G.edgeSet, a ≠ b →
    (∃ u, u ∈ (a : Sym2 V) ∧ u ∈ (b : Sym2 V)) → e a ≠ e b) →
  ∃ (U : Finset V) (f : V → Fin (d+1)), (∀ x ∉ U, ∀ y ∉ U, G.Adj x y → f x ≠ f y) ∧
    (∀ u, {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet,
      ∃ v ∈ a, v ∉ U ∧ f v = e ⟨a,ha⟩}.ncard ≤ B) ∧
    ∀ x ∈ U, d ≤ k * ((univ.filter fun a : Fin (d+1) => ∀ y ∉ U, G.Adj x y → a ≠ f y).card -
      ((G.neighborFinset x) ∩ U).card)

/-- Phase 4, step 1. Thin the uncoloured set until each one-hop neighbourhood has
at most s remaining vertices, with at least s(s+1) colours available. -/
def H2 : Prop := open Classical in
  ∀ k B : ℕ, 0 < k → ∃ D T : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), D ≤ d → G.IsRegularOfDegree d →
  ∀ e : G.edgeSet → Fin (d+1), (∀ a b : G.edgeSet, a ≠ b →
    (∃ u, u ∈ (a : Sym2 V) ∧ u ∈ (b : Sym2 V)) → e a ≠ e b) →
  ∀ (U : Finset V) (f : V → Fin (d+1)), (∀ x ∉ U, ∀ y ∉ U, G.Adj x y → f x ≠ f y) →
  (∀ u, {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet,
    ∃ v ∈ a, v ∉ U ∧ f v = e ⟨a,ha⟩}.ncard ≤ B) →
  (∀ x ∈ U, d ≤ k * ((univ.filter fun a : Fin (d+1) => ∀ y ∉ U, G.Adj x y → a ≠ f y).card -
    ((G.neighborFinset x) ∩ U).card)) →
  ∃ W ⊆ U, ∃ g : V → Fin (d+1), (∀ x ∉ U, g x = f x) ∧
    (∀ x ∉ W, ∀ y ∉ W, G.Adj x y → g x ≠ g y) ∧
    (∀ u, {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet,
      ∃ v ∈ a, v ∉ W ∧ g v = e ⟨a,ha⟩}.ncard ≤ B+T) ∧
    ∃ s : ℕ, 0 < s ∧ (∀ u, ((G.neighborFinset u) ∩ W).card ≤ s) ∧
      ∀ x ∈ W, (s+1)*s ≤ (univ.filter fun a : Fin (d+1) => ∀ y ∉ W, G.Adj x y → a ≠ g y).card

theorem main : H1 → H2 → OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2.H2 := by
  rintro ⟨D,B,k,hk,h₁⟩ h₂
  obtain ⟨D',T,h₂⟩ := h₂ k B hk
  refine ⟨max D D',B+T+2,?_⟩
  intro V _ _ G _ d hd hreg e he
  obtain ⟨U,f,hp,hb,hr⟩ := h₁ G d (le_trans (le_max_left _ _) hd) hreg e he
  obtain ⟨W,_,g,_,hg,hB,s,hpos,hs,ha⟩ := h₂ G d (le_trans (le_max_right _ _) hd) hreg e he U f hp hb hr
  exact finish G e he W g hg hB hpos hs ha

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R2

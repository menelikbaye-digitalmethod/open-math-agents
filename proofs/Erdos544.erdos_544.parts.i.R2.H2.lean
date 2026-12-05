import OMAReductions.R_Erdos544_erdos_544_parts_i_R2

-- Step Erdos544.erdos_544.parts.i.R2.H2
open SimpleGraph

namespace OMAE544

lemma fc_mono {n m k l : ℕ} (hnm : n ≤ m)
    (hn : ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)) :
    ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l) := by
  intro G hG
  let e : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let H := G.comap e
  let f : H ↪g G := SimpleGraph.Embedding.comap e G
  exact hn H ⟨hG.1.comap f.isContained, hG.2.comap f.complEquiv.isContained⟩

lemma fc_choose (k l : ℕ) :
    ∀ G : SimpleGraph (Fin ((l + k).choose l)), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l) := by
  intro G hG
  classical
  let c (s : Finset (Fin ((l + k).choose l))) : Bool :=
    decide (G.IsClique (s : Set _))
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose l k c Finset.univ (by simp)
    with ⟨s, _, hs, hm⟩ | ⟨s, _, hs, hm⟩
  · apply hG.2 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    have hn : ¬ G.Adj x y := by simpa [c, hxy] using hc
    exact (G.compl_adj x y).2 ⟨hxy, hn⟩
  · apply hG.1 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    simpa [c, hxy] using hc

lemma lt_R {n k l : ℕ}
    (hG : ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree l) :
    n < SimpleGraph.classicalRamsey k l := by
  have heq : SimpleGraph.classicalRamsey k l = sInf {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)} := by
    simp only [SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey,
      not_and_or, SimpleGraph.not_cliqueFree_iff_top_isContained]
  have hmem : SimpleGraph.classicalRamsey k l ∈ {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)} :=
    heq ▸ Nat.sInf_mem ⟨_, fc_choose k l⟩
  by_contra hle
  push Not at hle
  obtain ⟨G, hG1, hG2⟩ := hG
  exact fc_mono hle hmem G ⟨hG1, hG2⟩

variable {o r : ℕ} (G : SimpleGraph (Fin o ⊕ Fin r))

def adjH : Fin o ⊕ (Bool × Option (Fin r)) → Fin o ⊕ (Bool × Option (Fin r)) → Prop
  | .inl x, .inl y => G.Adj (.inl x) (.inl y)
  | .inl x, .inr (_, i) => ∃ a, i = some a ∧ G.Adj (.inl x) (.inr a)
  | .inr (_, i), .inl x => ∃ a, i = some a ∧ G.Adj (.inl x) (.inr a)
  | .inr (b, i), .inr (c, j) => b ≠ c ∧ (i ≠ j ∨ i = none)

def Hg : SimpleGraph (Fin o ⊕ (Bool × Option (Fin r))) where
  Adj := adjH G
  symm := ⟨fun u v h => by
    rcases u with x | ⟨b, i⟩ <;> rcases v with y | ⟨c, j⟩ <;> simp only [adjH] at h ⊢
    · exact G.adj_symm h
    · exact h
    · exact h
    · refine ⟨Ne.symm h.1, ?_⟩
      rcases h.2 with h2 | h2
      · exact Or.inl (Ne.symm h2)
      · by_cases hij : i = j
        · subst hij; exact Or.inr h2
        · exact Or.inl (Ne.symm hij)⟩
  loopless := ⟨fun u h => by
    rcases u with x | ⟨b, i⟩ <;> simp only [adjH] at h
    · exact G.irrefl h
    · exact h.1 rfl⟩

end OMAE544

open OMAE544 in
theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_i_R2.H2 := by
  intro k o r G tri small ind sep
  classical
  have triG : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → False := fun u v w h1 h2 h3 =>
    tri {u, v, w} (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
  have htri : (Hg G).CliqueFree 3 := by
    intro s hs
    rw [is3Clique_iff] at hs
    obtain ⟨u, v, w, huv, huw, hvw, -⟩ := hs
    -- helper facts
    have c2 : ∀ x y (b : Bool) i, adjH G (.inl x) (.inl y) → adjH G (.inl x) (.inr (b, i)) →
        adjH G (.inl y) (.inr (b, i)) → False := by
      intro x y b i h1 h2 h3
      simp only [adjH] at h1 h2 h3
      obtain ⟨a, rfl, ha⟩ := h2
      obtain ⟨a', ha', hb⟩ := h3
      cases ha'
      exact triG _ _ _ h1 ha hb
    have c1 : ∀ x (b c : Bool) i j, adjH G (.inl x) (.inr (b, i)) → adjH G (.inl x) (.inr (c, j)) →
        adjH G (.inr (b, i)) (.inr (c, j)) → False := by
      intro x b c i j h1 h2 h3
      simp only [adjH] at h1 h2 h3
      obtain ⟨a, rfl, ha⟩ := h1
      obtain ⟨a', rfl, hb⟩ := h2
      have := sep x a a' ha hb
      subst this
      rcases h3.2 with h | h <;> simp at h
    have S : ∀ {u v}, adjH G u v → adjH G v u := fun h => (Hg G).adj_symm h
    change adjH G _ _ at huv huw hvw
    rcases u with x | ⟨b, i⟩ <;> rcases v with y | ⟨c, j⟩ <;> rcases w with z | ⟨d, l⟩
    · exact triG _ _ _ huv huw hvw
    · exact c2 x y d l huv huw hvw
    · exact c2 x z c j huw huv (S hvw)
    · exact c1 x c d j l huv huw hvw
    · exact c2 y z b i hvw (S huv) (S huw)
    · exact c1 y b d i l (S huv) hvw huw
    · exact c1 z b c i j (S huw) (S hvw) huv
    · simp only [adjH] at huv huw hvw
      cases b <;> cases c <;> cases d <;> simp_all
  have hind : (Hg G)ᶜ.CliqueFree (k+1) := by
    intro s hs
    have hcl := hs.1
    have hns : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ adjH G u v := fun u hu v hv huv =>
      ((compl_adj (Hg G) u v).1 (hcl hu hv huv)).2
    let sA : Finset (Fin r) := Finset.univ.filter (fun a => ∃ b, Sum.inr (b, some a) ∈ s)
    let t := s.toLeft.disjSum sA
    have ht : (Gᶜ).IsClique (t : Set (Fin o ⊕ Fin r)) := by
      intro u hu v hv huv
      rw [compl_adj]
      refine ⟨huv, ?_⟩
      simp only [Finset.mem_coe, t] at hu hv
      rcases u with x | a <;> rcases v with y | a'
      · rw [Finset.inl_mem_disjSum, Finset.mem_toLeft] at hu hv
        have := hns _ hu _ hv (by simpa using huv)
        simpa [adjH] using this
      · rw [Finset.inl_mem_disjSum, Finset.mem_toLeft] at hu
        rw [Finset.inr_mem_disjSum] at hv
        obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hv).2
        have := hns _ hu _ hb (by simp)
        simp only [adjH] at this
        exact fun h => this ⟨a', rfl, h⟩
      · rw [Finset.inl_mem_disjSum, Finset.mem_toLeft] at hv
        rw [Finset.inr_mem_disjSum] at hu
        obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hu).2
        have := hns _ hv _ hb (by simp)
        simp only [adjH] at this
        exact fun h => this ⟨a, rfl, G.adj_symm h⟩
      · exact ind a a'
    have htk : t.card < k := by
      by_contra hle
      push Not at hle
      obtain ⟨u, hu, hcu⟩ := Finset.exists_subset_card_eq hle
      exact small u ⟨ht.subset (by exact_mod_cast hu), hcu⟩
    have hS2 : s.toRight.card ≤ sA.card + 1 := by
      by_cases h : ∃ p ∈ s.toRight, ∃ q ∈ s.toRight, p.1 ≠ q.1
      · obtain ⟨⟨b, i⟩, hp, ⟨c, j⟩, hq, hbc⟩ := h
        rw [Finset.mem_toRight] at hp hq
        have h1 := hns _ hp _ hq (by simp_all)
        simp only [adjH, not_and, not_or] at h1
        obtain ⟨hij, hi⟩ := h1 hbc
        push Not at hij
        subst hij
        obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hi
        have haA : a ∈ sA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hp⟩
        have hsub : s.toRight ⊆ {(true, some a), (false, some a)} := by
          intro ⟨d, l⟩ hd
          rw [Finset.mem_toRight] at hd
          have hl : l = some a := by
            by_contra hl
            have e1 : d = b := by
              by_contra hdb
              have := hns _ hd _ hp (by simp [hl])
              simp only [adjH, not_and, not_or] at this
              exact (this hdb).1 hl
            have e2 : d = c := by
              by_contra hdc
              have := hns _ hd _ hq (by simp [hl])
              simp only [adjH, not_and, not_or] at this
              exact (this hdc).1 hl
            exact hbc (e1 ▸ e2)
          subst hl
          cases d <;> simp
        have h2 := Finset.card_le_card hsub
        have h3 : ({(true, some a), (false, some a)} : Finset (Bool × Option (Fin r))).card ≤ 2 :=
          Finset.card_le_two
        have h4 : 1 ≤ sA.card := Finset.card_pos.mpr ⟨a, haA⟩
        omega
      · push Not at h
        rcases s.toRight.eq_empty_or_nonempty with he | ⟨⟨b0, i0⟩, h0⟩
        · simp [he]
        · have hsub : s.toRight ⊆ (insert none (sA.map ⟨some, Option.some_injective _⟩)).image
              (fun i => (b0, i)) := by
            intro ⟨d, l⟩ hd
            have hdb : d = b0 := h _ hd _ h0
            subst hdb
            rw [Finset.mem_image]
            refine ⟨l, ?_, rfl⟩
            rcases l with _ | a
            · simp
            · rw [Finset.mem_toRight] at hd
              simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
              exact Or.inr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, hd⟩, rfl⟩
          have h2 := Finset.card_le_card hsub
          have h3 := Finset.card_image_le (s := insert none (sA.map ⟨some, Option.some_injective _⟩))
            (f := fun i => (b0, i))
          have h4 := Finset.card_insert_le none (sA.map ⟨some, Option.some_injective _⟩)
          rw [Finset.card_map] at h4
          omega
    have hcs := Finset.card_toLeft_add_card_toRight (u := s)
    have hct : t.card = s.toLeft.card + sA.card := Finset.card_disjSum _ _
    have := hs.2
    omega
  -- transfer to Fin
  have hcard : Fintype.card (Fin o ⊕ (Bool × Option (Fin r))) = o + 2*r + 2 := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]; ring
  let e := Fintype.equivFinOfCardEq hcard
  apply lt_R
  refine ⟨(Hg G).comap e.symm, ?_, ?_⟩
  · let f : (Hg G).comap e.symm.toEmbedding ↪g Hg G := SimpleGraph.Embedding.comap e.symm.toEmbedding (Hg G)
    exact htri.comap f.isContained
  · let f : (Hg G).comap e.symm.toEmbedding ↪g Hg G := SimpleGraph.Embedding.comap e.symm.toEmbedding (Hg G)
    exact hind.comap f.complEquiv.isContained

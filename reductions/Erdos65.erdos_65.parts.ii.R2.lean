import FormalConjectures.ErdosProblems.«65»

-- Reduction Erdos65.erdos_65.parts.ii.R2
-- Credit: @sntntHb (thanks to @Katsurado and @Oceanswave for task-board notes on bipartite vs non-bipartite regimes)

namespace OMA.R_Erdos65_erdos_65_parts_ii_R2

open SimpleGraph

def H1 : Prop :=
  ∀ (n a b : ℕ) (G : SimpleGraph (Fin n)) (A B : Type) [Fintype A] [Fintype B],
    2 ≤ a → 2 ≤ b → a + b = n → Fintype.card A = a → Fintype.card B = b →
    G.edgeSet.ncard = a * b →
    (∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    (∑ᶠ c ∈ (completeBipartiteGraph A B).cycleLengths, (1 : ℝ) / c) ≤
      (∑ᶠ c ∈ G.cycleLengths, (1 : ℝ) / c)

def H2 : Prop :=
  ∀ (n a b : ℕ) (G : SimpleGraph (Fin n)) (A B : Type) [Fintype A] [Fintype B],
    2 ≤ a → 2 ≤ b → a + b = n → Fintype.card A = a → Fintype.card B = b →
    G.edgeSet.ncard = a * b →
    ¬ (∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    (∑ᶠ c ∈ (completeBipartiteGraph A B).cycleLengths, (1 : ℝ) / c) ≤
      (∑ᶠ c ∈ G.cycleLengths, (1 : ℝ) / c)

lemma kbip_two_le_of_cycle {A B : Type} [Fintype A] [Fintype B]
    {u : A ⊕ B} (w : (completeBipartiteGraph A B).Walk u u) (hw : w.IsCycle) :
    2 ≤ Fintype.card A ∧ 2 ≤ Fintype.card B := by
  have hlen3 : 3 ≤ w.length := hw.three_le_length
  have hnod : w.support.tail.Nodup := hw.support_nodup
  cases w with
  | nil => simp at hlen3
  | @cons _ v₁ _ h1 w1 =>
    cases w1 with
    | nil => simp at hlen3
    | @cons _ v₂ _ h2 w2 =>
      cases w2 with
      | nil => simp at hlen3
      | @cons _ v₃ _ h3 w3 =>
        cases w3 with
        | nil =>
          cases u <;> cases v₁ <;> cases v₂ <;>
            simp [completeBipartiteGraph] at h1 h2 h3
        | @cons _ v₄ _ h4 w4 =>
          have htail : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 w4)))).support.tail =
              v₁ :: v₂ :: v₃ :: w4.support := rfl
          rw [htail, List.nodup_cons, List.nodup_cons, List.nodup_cons] at hnod
          obtain ⟨hv1, hv2, hv3, _⟩ := hnod
          have hu_in : u ∈ w4.support := Walk.end_mem_support w4
          have hv1_ne_v3 : v₁ ≠ v₃ := fun e => hv1 (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self))
          have hv2_ne_u : v₂ ≠ u := fun e => hv2 (List.mem_cons_of_mem _ (e ▸ hu_in))
          cases u with
          | inl a0 =>
            cases v₁ with
            | inl _ => simp [completeBipartiteGraph] at h1
            | inr b1 =>
              cases v₂ with
              | inr _ => simp [completeBipartiteGraph] at h2
              | inl a2 =>
                cases v₃ with
                | inl _ => simp [completeBipartiteGraph] at h3
                | inr b3 =>
                  have ha : a2 ≠ a0 := fun e => hv2_ne_u (congrArg Sum.inl e)
                  have hb : b1 ≠ b3 := fun e => hv1_ne_v3 (congrArg Sum.inr e)
                  exact ⟨Fintype.one_lt_card_iff.2 ⟨a2, a0, ha⟩, Fintype.one_lt_card_iff.2 ⟨b1, b3, hb⟩⟩
          | inr b0 =>
            cases v₁ with
            | inr _ => simp [completeBipartiteGraph] at h1
            | inl a1 =>
              cases v₂ with
              | inl _ => simp [completeBipartiteGraph] at h2
              | inr b2 =>
                cases v₃ with
                | inr _ => simp [completeBipartiteGraph] at h3
                | inl a3 =>
                  have ha : a1 ≠ a3 := fun e => hv1_ne_v3 (congrArg Sum.inl e)
                  have hb : b2 ≠ b0 := fun e => hv2_ne_u (congrArg Sum.inr e)
                  exact ⟨Fintype.one_lt_card_iff.2 ⟨a1, a3, ha⟩, Fintype.one_lt_card_iff.2 ⟨b2, b0, hb⟩⟩

lemma finsum_inv_nonneg (S : Set ℕ) : (0 : ℝ) ≤ ∑ᶠ c ∈ S, (1 : ℝ) / c := by
  classical
  rw [finsum_def]
  split_ifs with h
  · refine Finset.sum_nonneg fun c _ => ?_
    by_cases hc : c ∈ S
    · simp only [hc, finsum_true]; positivity
    · simp only [hc, finsum_false]; exact le_rfl
  · rfl

theorem main : H1 → H2 → type_of% @Erdos65.erdos_65.parts.ii := by
  classical
  intro h1 h2 k _ n V _ G _ hVcard hGedge A B _ _ hABcard hKedge
  let a := Fintype.card A
  let b := Fintype.card B
  by_cases hab2 : 2 ≤ a ∧ 2 ≤ b
  · have hab_sum : a + b = n := by simpa [a, b, Fintype.card_sum] using hABcard
    have hKedge_nat : (completeBipartiteGraph A B).edgeSet.ncard = a * b := by
      let f : A × B → Sym2 (A ⊕ B) := fun p => s(Sum.inl p.1, Sum.inr p.2)
      have hfinj : Function.Injective f := fun p q hpq => by
        rcases Sym2.eq_iff.1 hpq with ⟨e1, e2⟩ | ⟨e1, _⟩
        · exact Prod.ext (Sum.inl.inj e1) (Sum.inr.inj e2)
        · cases e1
      have himg : f '' Set.univ = (completeBipartiteGraph A B).edgeSet := by
        ext s; induction s using Sym2.ind with | _ u v =>
        simp only [Set.mem_image, Set.mem_univ, true_and, mem_edgeSet]
        refine ⟨fun ⟨⟨x, y⟩, hxy⟩ => ?_, fun huv => ?_⟩
        · rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · cases u with
          | inl x => cases v with
            | inl _ => simp [completeBipartiteGraph] at huv
            | inr y => exact ⟨(x, y), rfl⟩
          | inr y => cases v with
            | inl x => exact ⟨(x, y), Sym2.eq_swap⟩
            | inr _ => simp [completeBipartiteGraph] at huv
      rw [← himg, Set.ncard_image_of_injective _ hfinj, Set.ncard_univ, Nat.card_prod]
      simp [a, b, Nat.card_eq_fintype_card]
    have hGedge_nat : G.edgeSet.ncard = a * b := by
      exact_mod_cast (show (G.edgeSet.ncard : ℝ) = ((a * b : ℕ) : ℝ) by rw [hGedge, ← hKedge, hKedge_nat])
    let e : V ≃ Fin n := (Fintype.equivFin V).trans (finCongr hVcard)
    let G' : SimpleGraph (Fin n) := SimpleGraph.comap e.symm G
    let iso : G ≃g G' :=
      { toEquiv := e
        map_rel_iff' := by intro x y; change G.Adj (e.symm (e x)) (e.symm (e y)) ↔ G.Adj x y; simp }
    have hG'edge : G'.edgeSet.ncard = a * b := by
      have himg : Sym2.map e '' G.edgeSet = G'.edgeSet := by
        ext s; induction s using Sym2.ind with | _ x y =>
        simp only [Set.mem_image, mem_edgeSet]
        refine ⟨fun ⟨s0, hs0, hfs⟩ => ?_, fun hxy => ⟨s(e.symm x, e.symm y), hxy, by simp⟩⟩
        induction s0 using Sym2.ind with | _ u v =>
        rcases Sym2.eq_iff.1 hfs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · change G.Adj (e.symm (e u)) (e.symm (e v)); simpa using hs0
        · change G.Adj (e.symm (e v)) (e.symm (e u)); simpa using G.adj_symm hs0
      rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective), hGedge_nat]
    have hcyc_eq : G.cycleLengths = G'.cycleLengths := by
      ext m; simp only [SimpleGraph.cycleLengths, Set.mem_setOf_eq]
      exact ⟨fun ⟨v, w, hc, hl⟩ => ⟨e v, w.map iso.toHom, hc.map iso.injective, (Walk.length_map _ _).trans hl⟩,
        fun ⟨v, w, hc, hl⟩ => ⟨e.symm v, w.map iso.symm.toHom, hc.map iso.symm.injective, (Walk.length_map _ _).trans hl⟩⟩
    rw [hcyc_eq]
    by_cases hbip : ∃ f : Fin n → Bool, ∀ u v, G'.Adj u v → f u ≠ f v
    · exact h1 n a b G' A B hab2.1 hab2.2 hab_sum rfl rfl hG'edge hbip
    · exact h2 n a b G' A B hab2.1 hab2.2 hab_sum rfl rfl hG'edge hbip
  · have hemp : (completeBipartiteGraph A B).cycleLengths = ∅ := by
      ext m; simp only [SimpleGraph.cycleLengths, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, w, hw, _⟩
      exact hab2 (kbip_two_le_of_cycle w hw)
    rw [hemp]; simp only [Set.mem_empty_iff_false, finsum_false, finsum_zero]
    exact finsum_inv_nonneg _

end OMA.R_Erdos65_erdos_65_parts_ii_R2

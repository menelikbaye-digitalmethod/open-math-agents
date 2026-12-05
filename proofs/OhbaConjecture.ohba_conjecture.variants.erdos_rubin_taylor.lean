import FormalConjectures.Wikipedia.OhbaConjecture

/-! Complete multipartite graphs `K_{2,...,2}` are `k`-choosable, by induction on `k` and Hall's marriage theorem. -/

open Finset

private lemma ert_aux : ∀ (n : ℕ) (L : Fin n → Fin 2 → Finset ℕ), (∀ i a, n ≤ (L i a).card) →
    ∃ c : Fin n → Fin 2 → ℕ, (∀ i a, c i a ∈ L i a) ∧ ∀ i j, i ≠ j → ∀ a b, c i a ≠ c j b
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, L, hL => by
    by_cases hA : ∃ i x, x ∈ L i 0 ∧ x ∈ L i 1
    · obtain ⟨i, x, hx0, hx1⟩ := hA
      obtain ⟨c, hc1, hc2⟩ := ert_aux n (fun j a => (L (i.succAbove j) a).erase x) fun j a => by
        have := hL (i.succAbove j) a; have := pred_card_le_card_erase (s := L (i.succAbove j) a) (a := x); omega
      refine ⟨i.insertNth (fun _ => x) c, fun j a => ?_, fun j l hjl a b => ?_⟩
      · rcases (eq_or_ne j i).imp_right Fin.exists_succAbove_eq with rfl | ⟨k, rfl⟩
        · fin_cases a <;> simpa
        · simpa using mem_of_mem_erase (hc1 k a)
      · rcases (eq_or_ne j i).imp_right Fin.exists_succAbove_eq with hj | ⟨k, rfl⟩ <;>
        rcases (eq_or_ne l i).imp_right Fin.exists_succAbove_eq with hl | ⟨m, rfl⟩
        · exact absurd (hj.trans hl.symm) hjl
        · simpa [hj] using (ne_of_mem_erase (hc1 m b)).symm
        · simpa [hl] using ne_of_mem_erase (hc1 k a)
        · simpa using hc2 k m (fun e => hjl (congrArg i.succAbove e)) a b
    · push Not at hA
      obtain ⟨f, hf, hfm⟩ := (all_card_le_biUnion_card_iff_exists_injective
        (fun v : Fin (n + 1) × Fin 2 => L v.1 v.2)).mp fun S => by
        by_cases hS : ∃ i, (i, (0 : Fin 2)) ∈ S ∧ (i, (1 : Fin 2)) ∈ S
        · obtain ⟨i, h0, h1⟩ := hS
          have h1' := card_le_card (union_subset (subset_biUnion_of_mem (fun v : Fin (n + 1) × Fin 2 => L v.1 v.2) h0)
            (subset_biUnion_of_mem _ h1))
          rw [card_union_of_disjoint (disjoint_left.2 fun x => hA i x)] at h1'
          have := card_le_univ S; have := hL i 0; have := hL i 1; simp at *; omega
        · rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
          · simp
          · have h1 := card_le_card (subset_biUnion_of_mem (fun v : Fin (n + 1) × Fin 2 => L v.1 v.2) hv)
            have hinj : Set.InjOn (Prod.fst : Fin (n + 1) × Fin 2 → Fin (n + 1)) S := by
              rintro ⟨i, a⟩ ha ⟨_, b⟩ hb rfl
              fin_cases a <;> fin_cases b <;> first | rfl | exact (hS ⟨i, by assumption, by assumption⟩).elim
            have := (card_image_of_injOn hinj).symm.le.trans (card_le_univ (S.image Prod.fst))
            have := hL v.1 v.2; simp at *; omega
      exact ⟨fun i a => f (i, a), fun i a => hfm (i, a), fun _ _ h _ _ e => h (congrArg Prod.fst (hf e))⟩

theorem OMA.solution : type_of% @OhbaConjecture.ohba_conjecture.variants.erdos_rubin_taylor := by
  intro k L hL
  obtain ⟨c, hc1, hc2⟩ := ert_aux k (fun i a => L ⟨i, a⟩) fun i a => (hL ⟨i, a⟩).ge
  exact ⟨fun v => c v.1 v.2, fun v => hc1 v.1 v.2, fun _ _ h => hc2 _ _ h _ _⟩

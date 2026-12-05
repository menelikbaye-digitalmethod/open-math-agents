import OMAStatements.S_arxiv_2512_15486

open OMA.S_arxiv_2512_15486 Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2512_15486.main) := fun h => by
  have K : ∀ a b c d e f : Fin 4, (∀ x, a = x ∨ b = x ∨ c = x ∨ d = x) → (∀ x, a = x ∨ b = x ∨ c = x ∨ e = x) →
      (∀ x, a = x ∨ b = x ∨ c = x ∨ f = x) → 3 ≤ numUnique ![a, b, c, d, e, f] := by decide
  let E : Finset (Finset (Fin 6)) := {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}}
  have L : ∀ k (φ : Fin 6 → Fin k), IsPanchromatic E φ → k ≤ 4 := fun k φ hφ => by
    have := card_le_card (s := univ) (t := ({0, 1, 2, 3} : Finset (Fin 6)).image φ) fun c _ => by
      obtain ⟨v, hv, rfl⟩ := hφ {0, 1, 2, 3} (by simp [E]) c; exact mem_image_of_mem φ hv
    simpa using this.trans card_image_le
  have U : ∀ φ : Fin 6 → Fin 4, IsPanchromatic E φ → 3 ≤ numUnique φ := fun φ hφ => by
    have C : ∀ j, ({0, 1, 2, j} : Finset (Fin 6)) ∈ E → ∀ x, φ 0 = x ∨ φ 1 = x ∨ φ 2 = x ∨ φ j = x := fun j he x => by
      obtain ⟨v, hv, rfl⟩ := hφ _ he x; simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> simp
    convert K _ _ _ _ _ _ (C 3 (by simp [E])) (C 4 (by simp [E])) (C 5 (by simp [E]))
    funext i; fin_cases i <;> rfl
  have P0 : IsPanchromatic E ![(0 : Fin 4), 1, 2, 3, 3, 3] := by
    intro e he; simp [E] at he; rcases he with rfl | rfl | rfl <;> decide
  have P1 : IsPanchromatic E ![(0 : Fin 3), 1, 2, 0, 1, 2] := by
    intro e he; simp [E] at he; rcases he with rfl | rfl | rfl <;> decide
  refine absurd (h (Fin 6) E 4 3 3 ⟨⟨_, P0⟩, fun k ⟨φ, hφ⟩ => L k φ hφ⟩ ⟨⟨_, P0, by decide⟩, fun u ⟨φ, hφ, hu⟩ => hu ▸ U φ hφ⟩
    ⟨⟨_, P1, by decide⟩, fun k ⟨φ, hφ, h2⟩ => ?_⟩) ?_
  · by_contra hk
    obtain rfl : k = 4 := by have := L k φ hφ; omega
    have := U φ hφ
    have : numUnique φ = 0 := by simp [numUnique]; intro c; have := h2 c; omega
    omega
  · norm_num [Int.ceil_eq_iff]

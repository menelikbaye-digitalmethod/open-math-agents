import OMAStatements.S_mo_460211
import Mathlib

theorem OMA.mo460211_pick (f : Fin 10 → ℕ) (a b c : Fin 10) :
    ∃ j, (j = a ∨ j = b ∨ j = c) ∧ f a + f b + f c ≤ 3 * f j := by
  by_cases h1 : f b ≤ f a ∧ f c ≤ f a
  · exact ⟨a, Or.inl rfl, by omega⟩
  by_cases h2 : f c ≤ f b
  · exact ⟨b, Or.inr (Or.inl rfl), by omega⟩
  · exact ⟨c, Or.inr (Or.inr rfl), by omega⟩

theorem OMA.mo460211_sum10 (f : Fin 10 → ℕ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_460211.main := by
  intro red blue
  have hm := Tuple.monotone_sort red
  set σ := Tuple.sort red with hσ
  have m : ∀ a b : Fin 10, a ≤ b → red (σ a) ≤ red (σ b) := fun a b h => hm h
  have m01 := m 0 1 (by decide)
  have m12 := m 1 2 (by decide)
  have m23 := m 2 3 (by decide)
  have m34 := m 3 4 (by decide)
  have m45 := m 4 5 (by decide)
  have m56 := m 5 6 (by decide)
  have m67 := m 6 7 (by decide)
  have m78 := m 7 8 (by decide)
  have m89 := m 8 9 (by decide)
  have hr : ∑ i, red i = red (σ 0) + red (σ 1) + red (σ 2) + red (σ 3) + red (σ 4) + red (σ 5) +
      red (σ 6) + red (σ 7) + red (σ 8) + red (σ 9) := by
    rw [← Equiv.sum_comp σ red]
    exact OMA.mo460211_sum10 (fun i => red (σ i))
  have hb : ∑ i, blue i = blue (σ 0) + blue (σ 1) + blue (σ 2) + blue (σ 3) + blue (σ 4) +
      blue (σ 5) + blue (σ 6) + blue (σ 7) + blue (σ 8) + blue (σ 9) := by
    rw [← Equiv.sum_comp σ blue]
    exact OMA.mo460211_sum10 (fun i => blue (σ i))
  obtain ⟨j1, hj1, hb1⟩ := OMA.mo460211_pick (fun k => blue (σ k)) 6 7 8
  obtain ⟨j2, hj2, hb2⟩ := OMA.mo460211_pick (fun k => blue (σ k)) 3 4 5
  obtain ⟨j3, hj3, hb3⟩ := OMA.mo460211_pick (fun k => blue (σ k)) 0 1 2
  beta_reduce at hb1 hb2 hb3
  refine ⟨({9, j1, j2, j3} : Finset (Fin 10)).map σ.toEmbedding, ?_⟩
  rw [Finset.card_map, Finset.sum_map, Finset.sum_map, hr, hb]
  simp only [Equiv.toEmbedding_apply]
  rcases hj1 with rfl | rfl | rfl <;> rcases hj2 with rfl | rfl | rfl <;>
    rcases hj3 with rfl | rfl | rfl <;>
    refine ⟨by decide, ?_, ?_⟩ <;> simp [Finset.sum_insert] <;> omega

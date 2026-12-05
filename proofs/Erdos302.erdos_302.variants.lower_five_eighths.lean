import FormalConjectures.ErdosProblems.«302»

/-! Use the first `⌊N / 8⌋` positive odd numbers and the upper half of `[1, N]`,
following Cambie’s construction. -/

open Filter Finset

theorem OMA.solution : type_of% @Erdos302.erdos_302.variants.lower_five_eighths := by
  intro f hf ε hε
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop 1] with N h
  have hA (a) : a ∈ (range (N / 8)).image (2 * · + 1) ∪ Ioc (N / 2) N →
      a % 2 = 1 ∧ 4 * a ≤ N ∨ N < 2 * a ∧ a ≤ N := by grind
  have := (hf N).2 ⟨_, fun a ha => by
    have := hA a ha
    grind, fun a ha b hb c hc _ _ _ h => ?_, rfl⟩
  · rw [card_union_of_disjoint (by grind [disjoint_left]),
      card_image_of_injective _ (fun _ _ h => by omega), card_range, Nat.card_Ioc] at this
    have : 5 * N ≤ 8 * f N + 8 := by omega
    rify at this
    linarith
  have := hA _ ha
  have := hA _ hb
  have := hA _ hc
  obtain ⟨_, _, _⟩ : 0 < a ∧ 0 < b ∧ 0 < c := by omega
  field_simp at h
  norm_cast at h
  have := h ▸ @Nat.even_mul b c
  simp_rw [Nat.even_mul, Nat.even_add, Nat.even_iff] at this
  -- Either a is in the upper half, or a is small and parity forces b and c into the upper half.
  rcases (by omega : N < 2 * a ∧ b ≤ N ∧ c ≤ N ∨
      4 * a ≤ N ∧ N < 2 * b ∧ N < 2 * c) with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> nlinarith

import OMAStatements.S_oeis_a348263

open OMA.S_oeis_a348263

private theorem char_two_parker (K : Type) [Field K] [CharP K 2] :
    ¬ ∃ a : Fin 3 → Fin 3 → K, magicSquares a := by
  rintro ⟨a, hinj, _, s, hr, _, hd, ha⟩
  have hr0 := hr 0
  have hr2 := hr 2
  simp only [Fin.sum_univ_three] at hr0 hr2 hd ha
  change a 0 2 + a 1 1 + a 2 0 = s at ha
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have he : a 0 1 = a 2 1 := by
    linear_combination hr0 + hr2 - hd - ha + (a 1 1 - a 2 1) * htwo
  have hab := hinj (a₁ := (0, 1)) (a₂ := (2, 1)) he
  exact (by decide : ((0, 1) : Fin 3 × Fin 3) ≠ (2, 1)) hab

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348263.main) := by
  rintro ⟨orders, hc, ho⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f (n : ℕ) : ℕ := 2 ^ (n + 1)
  have hf : Function.Injective f := by
    apply StrictMono.injective
    intro a b hab
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  let e : ℕ ↪ ℕ := ⟨f, hf⟩
  have hs : (Finset.range 18).map e ⊆ orders := by
    intro q hq
    obtain ⟨n, _, rfl⟩ := Finset.mem_map.mp hq
    exact (ho _).2 ⟨GaloisField 2 (n+1), inferInstance, inferInstance,
      GaloisField.card 2 (n+1) (by omega), char_two_parker _⟩
  have hb := Finset.card_le_card hs
  simp [hc] at hb

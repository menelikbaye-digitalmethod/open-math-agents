import FormalConjectures.GreensOpenProblems.«24»

/-! Uses the median encoding from jacklarmer’s proof. The direction of a progression and the side of its middle point determine which pair to retain. -/

open Green24 Green24.variants Filter Finset

theorem OMA.solution : type_of% @Green24.variants.upper_HL := by
  unfold gamma
  refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hmax : max013AffineTranslates n ≤ 3 * n ^ 2 / 4 := by
    refine csSup_le ⟨_, (range n).image Int.ofNat,
      by simp [card_image_of_injective _ Int.ofNat_injective], rfl⟩ ?_
    rintro _ ⟨A, ha, rfl⟩
    refine (Nat.le_div_iff_mul_le (by decide)).2 ?_
    let i : Fin n := ⟨n / 2, by omega⟩
    let e := A.orderEmbOfFin ha
    let c := e i
    let L := (Iio i).map e.toEmbedding
    let U := (Ici i).map e.toEmbedding
    let P := (A ×ˢ A).filter fun p => p.1 ≠ p.2 ∧ p.1 + 3 * (p.2 - p.1) ∈ A
    let enc (p : ℤ × ℤ) : ℤ × ℤ :=
      if (p.2 < c ↔ p.1 < p.2) then p else (p.2, p.1 + 3 * (p.2 - p.1))
    have sides {z} (hz : z ∈ A) : (z < c → z ∈ L) ∧ (c ≤ z → z ∈ U) := by
      obtain ⟨j, rfl⟩ := (A.range_orderEmbOfFin ha ▸ hz : z ∈ Set.range e)
      exact ⟨fun h => mem_map.2 ⟨j, mem_Iio.2 (e.lt_iff_lt.1 h), rfl⟩,
        fun h => mem_map.2 ⟨j, mem_Ici.2 (e.le_iff_le.1 h), rfl⟩⟩
    have bound := (card_le_card_of_injOn enc (s := P) (t := L ×ˢ L ∪ U ×ˢ U) (by
      rintro ⟨x, y⟩ hp
      obtain ⟨hp, hxy, hz⟩ := mem_filter.mp hp
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      have x_side := sides hx
      have y_side := sides hy
      have z_side := sides hz
      dsimp only [enc]
      split <;> grind) (by
      rintro ⟨x, y⟩ hx ⟨u, v⟩ hu he
      have h1 := (mem_filter.mp hx).2.1; have h2 := (mem_filter.mp hu).2.1
      dsimp only [enc] at he; split_ifs at he <;> simp only [Prod.mk.injEq] at * <;> omega)).trans (card_union_le _ _)
    simp only [card_product, L, U, card_map, Fin.card_Iio, Fin.card_Ici, i] at bound
    have : n = n / 2 + (n - n / 2) ∧ n - n / 2 ≤ n / 2 + 1 ∧ 1 ≤ n / 2 ∧ n / 2 ≤ n - n / 2 := by omega
    generalize n - n / 2 = b at *
    generalize n / 2 = a at *
    show #P * 4 ≤ _
    rw [this.1]
    nlinarith
  have hr : 4 * (max013AffineTranslates n : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by
    exact_mod_cast (show 4 * max013AffineTranslates n ≤ 3 * n ^ 2 by omega)
  rw [div_le_iff₀ (by positivity)]; linarith

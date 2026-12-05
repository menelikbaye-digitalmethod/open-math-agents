import OMAStatements.S_mo_504001

-- Specializes Ilya Bogdanov's two-progression construction to X = 2.
-- Subtracting the negative odd progression from the even one gives
-- a full interval of d² odd differences, indexed by quotient and remainder.

open Finset
open scoped Pointwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504001.main) := by
  intro h
  obtain ⟨c, hc, N, h⟩ := h 2
  obtain ⟨d, hd⟩ := exists_nat_gt (max (N : ℝ) (4 / c))
  have hn : N < d := by
    exact_mod_cast (le_max_left (N : ℝ) _).trans_lt hd
  have hd0 : 0 < d := by omega
  let P (n : ℕ) (b : ℤ) := (range n).image fun i : ℕ => 2 * (i : ℤ) + b
  have hp (n b) : (P n b).card = n := by
    rw [card_image_of_injective, card_range]
    intro i j e
    dsimp at e
    omega
  let Q := (range d).image fun j : ℕ => -2 * ((d : ℤ) * j) - 1
  let S := P d 0 ∪ Q
  obtain ⟨A, hA, hP, hC⟩ := h S (hn.le.trans (by
    rw [← hp d 0]
    exact card_le_card subset_union_left))
  have hD : d * d ≤ (S - S).card := by
    rw [← hp (d * d) 1]
    apply card_le_card
    intro _ hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have hj := (Nat.div_lt_iff_lt_mul hd0).2 (mem_range.mp ht)
    refine mem_sub.mpr
      ⟨_, mem_union_left _ (mem_image.mpr ⟨t % d, mem_range.mpr (Nat.mod_lt _ hd0), rfl⟩),
        _, mem_union_right _ (mem_image.mpr ⟨t / d, mem_range.mpr hj, rfl⟩), ?_⟩
    have := Int.mul_ediv_add_emod (t : ℤ) d
    dsimp
    omega
  let I := Ico (-(d : ℤ)) d
  let T := (I.image fun z => 2 * z) ∪ (I.image fun z => 2 * (d : ℤ) * z)
  have hsub : A ⊆ T := by
    intro x hx
    have he := hP x hx 2 Nat.prime_two le_rfl
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp (hA hx)
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb <;>
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha <;> obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    all_goals simp only [mem_range] at hi hj
    · exact mem_union_left _ (mem_image.mpr ⟨(i : ℤ) - j, mem_Ico.mpr (by omega), by ring⟩)
    · omega
    · omega
    · exact mem_union_right _ (mem_image.mpr ⟨(j : ℤ) - i, mem_Ico.mpr (by omega), by ring⟩)
  have ha : (A.card : ℝ) ≤ 4 * d := by
    suffices A.card ≤ 4 * d by exact_mod_cast this
    have hT : T.card ≤ I.card + I.card :=
      (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    have := (card_le_card hsub).trans hT
    simp [I] at this
    omega
  have hd' : (d : ℝ) * d ≤ (S - S).card := by exact_mod_cast hD
  have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp ((le_max_right (N : ℝ) _).trans_lt hd))
    (show (0 : ℝ) < d by exact_mod_cast hd0)
  nlinarith [mul_le_mul_of_nonneg_left hd' hc.le]

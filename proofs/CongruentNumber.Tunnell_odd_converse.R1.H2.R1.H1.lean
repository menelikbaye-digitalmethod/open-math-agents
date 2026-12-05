import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `CongruentNumber.Tunnell_odd_converse.R1.H2.R1.H1`

We prove:
1. Mod-8 quadratic-form obstruction: for any `x, y, z : ℤ`, `(2 * x^2 + y^2 + 8 * z^2) % 8`
   cannot equal `5` or `7`, so both `CongruentNumber.A n` and `CongruentNumber.B n` are empty
   when `n % 8 ∈ {5, 7}`.
2. Every triple in `A n` or `B n` lies inside `I ×ˢ I ×ˢ I` for `I = Icc (-√n) (√n)`, so
   `(A n).ncard` and `(B n).ncard` equal the cardinalities of the corresponding `Finset` filters.
3. Splitting the `B n` box into `z % 2 = 0` and `z % 2 = 1`, the map `(x, y, w) ↦ (x, y, 2 * w)`
   gives an exact bijection between the `A n` box and the even-`z` `B n` box, so
   `2 * |A n| = |B n|` reduces to `|A_box n| = |B_odd_box n|`.
-/

private lemma int_sq_le_mem_Icc_sqrt {n : ℕ} {t : ℤ} (ht : t ^ 2 ≤ (n : ℤ)) :
    t ∈ Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ) := by
  have habs_sq : t.natAbs ^ 2 ≤ n := by
    have h1 : ((t.natAbs ^ 2 : ℕ) : ℤ) = t ^ 2 := by
      rw [Nat.cast_pow, Int.natAbs_sq]
    exact_mod_cast h1.le.trans ht
  have habs_le : t.natAbs ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rwa [← sq])
  have hle : -(Nat.sqrt n : ℤ) ≤ t ∧ t ≤ (Nat.sqrt n : ℤ) := by
    have hcast : (t.natAbs : ℤ) ≤ (Nat.sqrt n : ℤ) := by exact_mod_cast habs_le
    omega
  exact Finset.mem_Icc.mpr hle

private lemma mod_eight_ne_five_seven (x y z : ℤ) :
    (2 * x ^ 2 + y ^ 2 + 8 * z ^ 2) % 8 ≠ 5 ∧ (2 * x ^ 2 + y ^ 2 + 8 * z ^ 2) % 8 ≠ 7 := by
  have hx : (x % 8) ^ 2 % 8 = 0 ∨ (x % 8) ^ 2 % 8 = 1 ∨ (x % 8) ^ 2 % 8 = 4 := by
    have hlt : 0 ≤ x % 8 ∧ x % 8 < 8 := ⟨Int.emod_nonneg x (by decide), Int.emod_lt_of_pos x (by decide)⟩
    have hc : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
        x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases hc with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hy : (y % 8) ^ 2 % 8 = 0 ∨ (y % 8) ^ 2 % 8 = 1 ∨ (y % 8) ^ 2 % 8 = 4 := by
    have hlt : 0 ≤ y % 8 ∧ y % 8 < 8 := ⟨Int.emod_nonneg y (by decide), Int.emod_lt_of_pos y (by decide)⟩
    have hc : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨
        y % 8 = 4 ∨ y % 8 = 5 ∨ y % 8 = 6 ∨ y % 8 = 7 := by omega
    rcases hc with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hx2 : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
    rw [sq, sq, Int.mul_emod]
  have hy2 : y ^ 2 % 8 = (y % 8) ^ 2 % 8 := by
    rw [sq, sq, Int.mul_emod]
  have hsum : (2 * x ^ 2 + y ^ 2 + 8 * z ^ 2) % 8 =
      (2 * (x ^ 2 % 8) + y ^ 2 % 8) % 8 := by omega
  rw [hsum, hx2, hy2]
  rcases hx with hx' | hx' | hx' <;> rcases hy with hy' | hy' | hy' <;>
    rw [hx', hy'] <;> decide

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro n hn
    have hmod_ne : (n : ℤ) % 8 = 5 ∨ (n : ℤ) % 8 = 7 := by omega
    constructor
    · ext ⟨x, y, z⟩
      simp only [CongruentNumber.A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro heq
      have heq' : (n : ℤ) = 2 * x ^ 2 + y ^ 2 + 8 * (2 * z) ^ 2 := by linarith
      have hbad := mod_eight_ne_five_seven x y (2 * z)
      rw [← heq'] at hbad
      rcases hmod_ne with h5 | h7
      · exact hbad.1 h5
      · exact hbad.2 h7
    · ext ⟨x, y, z⟩
      simp only [CongruentNumber.B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro heq
      have hbad := mod_eight_ne_five_seven x y z
      rw [← heq] at hbad
      rcases hmod_ne with h5 | h7
      · exact hbad.1 h5
      · exact hbad.2 h7
  · intro n hcard
    dsimp only
    let I : Finset ℤ := Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ)
    let box : Finset (ℤ × ℤ × ℤ) := I ×ˢ I ×ˢ I
    let FA : Finset (ℤ × ℤ × ℤ) :=
      box.filter (fun p => (n : ℤ) = 2 * p.1 ^ 2 + p.2.1 ^ 2 + 32 * p.2.2 ^ 2)
    let FB : Finset (ℤ × ℤ × ℤ) :=
      box.filter (fun p => (n : ℤ) = 2 * p.1 ^ 2 + p.2.1 ^ 2 + 8 * p.2.2 ^ 2)
    let FBeven : Finset (ℤ × ℤ × ℤ) :=
      box.filter (fun p => (n : ℤ) = 2 * p.1 ^ 2 + p.2.1 ^ 2 + 8 * p.2.2 ^ 2 ∧ p.2.2 % 2 = 0)
    let FBodd : Finset (ℤ × ℤ × ℤ) :=
      box.filter (fun p => (n : ℤ) = 2 * p.1 ^ 2 + p.2.1 ^ 2 + 8 * p.2.2 ^ 2 ∧ p.2.2 % 2 = 1)
    have hA_coe : (FA : Set (ℤ × ℤ × ℤ)) = CongruentNumber.A n := by
      ext ⟨x, y, z⟩
      simp only [FA, box, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        CongruentNumber.A, Set.mem_ofPred_eq]
      constructor
      · intro h; exact h.2
      · intro h
        refine ⟨⟨int_sq_le_mem_Icc_sqrt (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]),
          int_sq_le_mem_Icc_sqrt (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]),
          int_sq_le_mem_Icc_sqrt (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])⟩, h⟩
    have hB_coe : (FB : Set (ℤ × ℤ × ℤ)) = CongruentNumber.B n := by
      ext ⟨x, y, z⟩
      simp only [FB, box, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        CongruentNumber.B, Set.mem_ofPred_eq]
      constructor
      · intro h; exact h.2
      · intro h
        refine ⟨⟨int_sq_le_mem_Icc_sqrt (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]),
          int_sq_le_mem_Icc_sqrt (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]),
          int_sq_le_mem_Icc_sqrt (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])⟩, h⟩
    have hA_card : (CongruentNumber.A n).ncard = FA.card := by
      rw [← hA_coe, Set.ncard_coe_finset]
    have hB_card : (CongruentNumber.B n).ncard = FB.card := by
      rw [← hB_coe, Set.ncard_coe_finset]
    have hB_union : FB = FBeven ∪ FBodd := by
      ext ⟨x, y, z⟩
      simp only [FB, FBeven, FBodd, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ⟨hbox, heq⟩
        have hpar : z % 2 = 0 ∨ z % 2 = 1 := by omega
        rcases hpar with h0 | h1
        · exact Or.inl ⟨hbox, heq, h0⟩
        · exact Or.inr ⟨hbox, heq, h1⟩
      · rintro (⟨hbox, heq, _⟩ | ⟨hbox, heq, _⟩) <;> exact ⟨hbox, heq⟩
    have hB_disj : Disjoint FBeven FBodd := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have hm1 := (Finset.mem_filter.mp h1).2.2
      have hm2 := (Finset.mem_filter.mp h2).2.2
      omega
    have hBeven_eq_img : FBeven = FA.image (fun p : ℤ × ℤ × ℤ => (p.1, p.2.1, 2 * p.2.2)) := by
      ext ⟨x, y, z⟩
      simp only [FBeven, FA, box, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨hx, hy, _⟩, heq, hz0⟩
        refine ⟨(x, y, z / 2), ⟨⟨hx, hy, ?_⟩, ?_⟩, ?_⟩
        · have hz2 : z = 2 * (z / 2) := by omega
          have hsq : (z / 2) ^ 2 ≤ (n : ℤ) := by
            have h1 : 8 * (2 * (z / 2)) ^ 2 ≤ (n : ℤ) := by
              rw [← hz2]
              nlinarith [sq_nonneg x, sq_nonneg y]
            nlinarith [sq_nonneg (z / 2)]
          exact int_sq_le_mem_Icc_sqrt hsq
        · have hz2 : z = 2 * (z / 2) := by omega
          rw [hz2] at heq
          linarith
        · exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
      · rintro ⟨⟨x', y', w⟩, ⟨⟨hx', hy', _⟩, heq⟩, hpair⟩
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨rfl, rfl, rfl⟩ := hpair
        refine ⟨⟨hx', hy', ?_⟩, ?_, by omega⟩
        · exact int_sq_le_mem_Icc_sqrt (by nlinarith [sq_nonneg x', sq_nonneg y', sq_nonneg w])
        · linarith
    have hinj : Function.Injective (fun p : ℤ × ℤ × ℤ => (p.1, p.2.1, 2 * p.2.2)) := by
      rintro ⟨x₁, y₁, w₁⟩ ⟨x₂, y₂, w₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, hw⟩ := h
      have : w₁ = w₂ := by omega
      rw [this]
    have hBeven_card : FBeven.card = FA.card := by
      rw [hBeven_eq_img, Finset.card_image_of_injective _ hinj]
    have hB_split : FB.card = FA.card + FBodd.card := by
      rw [hB_union, Finset.card_union_of_disjoint hB_disj, hBeven_card]
    rw [hA_card, hB_card, hB_split] at hcard
    change FA.card = FBodd.card
    omega

import OMAStatements.S_oeis_a067576

-- Original accepted proof: @sntntHb. Shorter formalization: @a847778751-sys.

open OMA.S_oeis_a067576

private abbrev row (i a : ℕ) : Prop := a.bitIndices.length = i

private def bound (i : ℕ) : ℕ := 2 ^ (i + 1) - 1

private def bitsValue (s : Finset ℕ) : ℕ := ∑ k ∈ s, 2 ^ k

private lemma bitsValue_range (i : ℕ) : bitsValue (Finset.range (i + 1)) = bound i := by
  simpa [bitsValue, bound] using Nat.geomSum_eq (m := 2) (by decide) (i + 1)

private lemma bits_subset {i a : ℕ} (ha : a < bound i) :
    a.bitIndices.toFinset ⊆ Finset.range (i + 1) := by
  intro k hk
  have hpow := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hk)
  rw [Finset.mem_range]
  by_contra! h
  have := Nat.pow_le_pow_right (by decide : 0 < 2) h
  unfold bound at ha
  omega

private lemma card_bits (a : ℕ) : a.bitIndices.toFinset.card = a.bitIndices.length :=
  List.toFinset_card_of_nodup Nat.bitIndices_nodup

private lemma value_bits (a : ℕ) : bitsValue a.bitIndices.toFinset = a :=
  Finset.sum_toFinset_bitIndices_two_pow a

private lemma no_even {i a : ℕ} (ha : a < bound i) : ¬row (i + 1) (2 * a) := by
  simp only [row, Nat.bitIndices_two_mul, List.length_map]
  intro hrow
  have heq : a.bitIndices.toFinset = Finset.range (i + 1) :=
    Finset.eq_of_subset_of_card_le (bits_subset ha) (by rw [Finset.card_range, card_bits, hrow])
  have : a = bound i := by rw [← value_bits a, heq, bitsValue_range]
  omega

/-- Exactly `i + 1` integers below the all-ones bound have `i` set bits. -/
private lemma count_below_bound (i : ℕ) : Nat.count (row i) (bound i) = i + 1 := by
  have hset : (Finset.range (bound i)).filter (row i) =
      ((Finset.range (i + 1)).powersetCard i).image bitsValue := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha, hrow⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_image.mpr ⟨a.bitIndices.toFinset, Finset.mem_powersetCard.mpr
        ⟨bits_subset (Finset.mem_range.mp ha), (card_bits a).trans hrow⟩, value_bits a⟩
    · intro ha
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
      obtain ⟨k, hk, hks⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show s.card < (Finset.range (i + 1)).card by simp [hcard])
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · rw [← bitsValue_range]
        exact Finset.sum_lt_sum_of_subset hsub hk hks (by positivity) (by intros; positivity)
      · rw [row, ← card_bits, bitsValue, Finset.toFinset_bitIndices_sum_two_pow, hcard]
  rw [Nat.count_eq_card_filter_range, hset, Finset.card_image_of_injective,
    Finset.card_powersetCard, Finset.card_range, Nat.choose_succ_self_right]
  exact Finset.geomSum_injective (by decide : 2 ≤ 2)

/-- Below twice the bound, the odd entries account for all of the next row. -/
private lemma count_double (i a : ℕ) (ha : a ≤ bound i) :
    Nat.count (row (i + 1)) (2 * a) = Nat.count (row i) a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hlt : a < bound i := by omega
    have hodd : row (i + 1) (2 * a + 1) ↔ row i a := by simp [row]
    rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega, Nat.count_succ, Nat.count_succ,
      ih hlt.le, if_neg (no_even hlt), Nat.add_zero, Nat.count_succ]
    simp only [hodd]

theorem OMA.solution : type_of% @OMA.S_oeis_a067576.main := by
  intro j
  constructor
  · refine ⟨by omega, ?_⟩
    intro i hi
    have hji : j ≤ i := (Nat.le_max_right 1 j).trans hi
    have hcount : j < Nat.count (row i) (bound i) := by rw [count_below_bound]; omega
    let a := Nat.nth (row i) j
    have ha : a < bound i := Nat.nth_lt_of_lt_count hcount
    have hcard (hf : (Set.ofPred (row i)).Finite) : j < hf.toFinset.card :=
      hcount.trans_le (Nat.count_le_card hf (bound i))
    have hrow : row i a := Nat.nth_mem j hcard
    have hrank : Nat.count (row i) a = j := Nat.count_nth hcard
    have hodd : row (i + 1) (2 * a + 1) := by simpa [row] using hrow
    have hrank' : Nat.count (row (i + 1)) (2 * a + 1) = j := by
      rw [Nat.count_succ, if_neg (no_even ha), Nat.add_zero, count_double i a ha.le, hrank]
    have hnth : Nat.nth (row (i + 1)) j = 2 * a + 1 := by
      rw [← hrank', Nat.nth_count hodd]
    simp only [entry, Nat.add_sub_cancel, hnth]
    change 2 * a + 1 + 1 = 2 * (a + 1)
    omega
  · rintro m ⟨hm, h⟩
    by_contra! hlt
    let i := j - 1
    have hij : i + 1 = j := by dsimp [i]; omega
    have hmi : m ≤ i := by dsimp [i]; omega
    have hrow : row (i + 1) (2 * bound i) := by
      simp only [row, Nat.bitIndices_two_mul, List.length_map]
      rw [← card_bits, ← bitsValue_range, bitsValue, Finset.toFinset_bitIndices_sum_two_pow,
        Finset.card_range]
    have hrank : Nat.count (row (i + 1)) (2 * bound i) = j := by
      rw [count_double i _ le_rfl, count_below_bound, hij]
    have hnth : Nat.nth (row (i + 1)) j = 2 * bound i := by
      rw [← hrank, Nat.nth_count hrow]
    have hstep := h i hmi
    simp only [entry, Nat.add_sub_cancel, hnth] at hstep
    omega

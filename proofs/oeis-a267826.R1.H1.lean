import OMAReductions.R_oeis_a267826_R1

open OMA.S_oeis_a267826

private def maskCap : ℕ := (1 <<< 41406) - 1

private def missingList : List ℕ :=
  [18, 22, 39, 60, 63, 74, 76, 77, 100, 103, 106, 107, 117, 126, 178, 180, 201, 215, 228, 230, 245, 271, 289, 291, 295, 315, 341, 356, 357, 393, 413, 419, 420, 480, 481, 523, 559, 606, 616, 671, 673, 705, 854, 855, 963, 980, 981, 998, 1103, 1121, 1130, 1298, 1484, 1510, 1643, 1729, 1849, 1916, 1934, 1946, 1950, 1951, 1975, 1991, 2070, 2168, 2506, 2621, 2799, 2836, 2848, 2850, 2965, 3092, 3171, 3182, 3323, 3339, 3393, 3414, 3667, 3788, 3846, 3938, 4094, 4184, 4606, 4981, 4988, 4990, 5310, 5338, 5822, 6130, 6398, 6502, 7419, 7420, 7522, 8119, 9297, 9411, 10185, 10305, 10580, 11267, 11722, 11871, 13465, 13860, 14844, 15928, 15951, 21015, 21053, 22149, 22688, 23884, 27093, 29137, 34974, 41405]

private def listMask : List ℕ → ℕ
  | [] => 0
  | e :: es => (1 <<< e) ||| listMask es

private def conv1 (w : ℕ → ℕ) (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => conv1 w b ks ||| ((b <<< w k) &&& maskCap)

private def b0 : ℕ := 1
private def b1 : ℕ := conv1 (fun z => 4 * z ^ 3) b0 (List.range 22)
private def b2 : ℕ := conv1 (fun y => 3 * y ^ 3) b1 (List.range 24)
private def b3 : ℕ := conv1 (fun x => 2 * x ^ 3) b2 (List.range 28)
private def b4 : ℕ := conv1 (fun w => w ^ 3) b3 (List.range 35)

private def missingMask : ℕ := listMask missingList

private theorem exact_union : ((b4 &&& maskCap) ||| missingMask) = maskCap := by decide +kernel
private theorem exact_disj : (b4 &&& missingMask) = 0 := by decide +kernel
private theorem missing_nodup : missingList.Nodup := by decide +kernel
private theorem missing_len : missingList.length = 122 := by decide +kernel
private theorem missing_le : missingList.all (fun n => decide (n ≤ 41405)) = true := by decide +kernel
private theorem mem_41405 : 41405 ∈ missingList := by decide +kernel

private theorem maskCap_bit {n : ℕ} (hn : n ≤ 41405) : maskCap.testBit n = true := by
  unfold maskCap
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

private theorem testBit_shift_and_iff {a k n : ℕ} (hn : n ≤ 41405) :
    (((a <<< k) &&& maskCap).testBit n = true) ↔ k ≤ n ∧ a.testBit (n - k) = true := by
  rw [Nat.testBit_land, maskCap_bit hn, Bool.and_true, Nat.testBit_shiftLeft]
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]

private theorem conv1_iff {P : ℕ → Prop} {b : ℕ}
    (hb : ∀ n ≤ 41405, b.testBit n = true ↔ P n) (w : ℕ → ℕ) (ks : List ℕ) :
    ∀ n ≤ 41405, (conv1 w b ks).testBit n = true ↔ ∃ k ∈ ks, w k ≤ n ∧ P (n - w k) := by
  induction ks with
  | nil =>
    intro n _
    simp [conv1]
  | cons k ks ih =>
    intro n hn
    simp only [conv1, Nat.testBit_lor, Bool.or_eq_true, List.mem_cons]
    rw [ih n hn, testBit_shift_and_iff hn]
    constructor
    · rintro (⟨k', hk', hle, hp⟩ | ⟨hle, hbt⟩)
      · exact ⟨k', Or.inr hk', hle, hp⟩
      · exact ⟨k, Or.inl rfl, hle, (hb (n - w k) (by omega)).mp hbt⟩
    · rintro ⟨k', rfl | hk', hle, hp⟩
      · exact Or.inr ⟨hle, (hb (n - w k') (by omega)).mpr hp⟩
      · exact Or.inl ⟨k', hk', hle, hp⟩

private theorem b0_iff : ∀ n ≤ 41405, b0.testBit n = true ↔ n = 0 := by
  intro n _
  cases n with
  | zero => simp [b0]
  | succ m => simp [b0, Nat.testBit_one_eq_true_iff_self_eq_zero]

private theorem b4_iff {n : ℕ} (hn : n ≤ 41405) : b4.testBit n = true ↔ Rep n := by
  have s1 := conv1_iff b0_iff (fun z => 4 * z ^ 3) (List.range 22)
  have s2 := conv1_iff s1 (fun y => 3 * y ^ 3) (List.range 24)
  have s3 := conv1_iff s2 (fun x => 2 * x ^ 3) (List.range 28)
  have s4 := conv1_iff s3 (fun w => w ^ 3) (List.range 35)
  unfold b4 b3 b2 b1
  rw [s4 n hn]
  constructor
  · rintro ⟨w, _, h1, x, _, h2, y, _, h3, z, _, h4, h0⟩
    exact ⟨w, x, y, z, by omega⟩
  · rintro ⟨w, x, y, z, heq⟩
    have hw : w < 35 := by
      by_contra h
      have hge : 35 ≤ w := by omega
      have hp : 35 ^ 3 ≤ w ^ 3 := Nat.pow_le_pow_left hge 3
      omega
    have hx : x < 28 := by
      by_contra h
      have hge : 28 ≤ x := by omega
      have hp : 28 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hge 3
      omega
    have hy : y < 24 := by
      by_contra h
      have hge : 24 ≤ y := by omega
      have hp : 24 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hge 3
      omega
    have hz : z < 22 := by
      by_contra h
      have hge : 22 ≤ z := by omega
      have hp : 22 ^ 3 ≤ z ^ 3 := Nat.pow_le_pow_left hge 3
      omega
    refine ⟨w, List.mem_range.mpr hw, by omega,
            x, List.mem_range.mpr hx, by omega,
            y, List.mem_range.mpr hy, by omega,
            z, List.mem_range.mpr hz, by omega, by omega⟩

private theorem listMask_bit_iff {l : List ℕ} {n : ℕ} :
    (listMask l).testBit n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [listMask]
  | cons e es ih =>
    simp only [listMask, Nat.testBit_lor, Bool.or_eq_true, List.mem_cons, ih]
    rw [Nat.testBit_shiftLeft]
    constructor
    · rintro (h | h)
      · simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h
        have h0 : n - e = 0 := by
          cases hne : n - e with
          | zero => rfl
          | succ m =>
            rw [hne] at h
            simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        exact Or.inl (by omega)
      · exact Or.inr h
    · rintro (rfl | h)
      · left
        simp
      · exact Or.inr h

private theorem mem_missing_iff {n : ℕ} : (n ≤ 41405 ∧ ¬ Rep n) ↔ n ∈ missingList := by
  constructor
  · rintro ⟨hn, hnr⟩
    have hbit : b4.testBit n = false := by
      cases hb : b4.testBit n with
      | false => rfl
      | true => exact False.elim (hnr ((b4_iff hn).mp hb))
    have hu := congrArg (fun x => x.testBit n) exact_union
    simp only [Nat.testBit_lor, Nat.testBit_land, hbit, Bool.false_and, Bool.false_or,
      maskCap_bit hn] at hu
    exact listMask_bit_iff.mp hu
  · intro hm
    have hn : n ≤ 41405 := of_decide_eq_true (List.all_eq_true.mp missing_le n hm)
    refine ⟨hn, ?_⟩
    intro hr
    have hb : b4.testBit n = true := (b4_iff hn).mpr hr
    have hmm : missingMask.testBit n = true := listMask_bit_iff.mpr hm
    have hd := congrArg (fun x => x.testBit n) exact_disj
    simp only [Nat.testBit_land, hb, hmm, Bool.and_true, Nat.zero_testBit] at hd
    exact Bool.noConfusion hd

theorem OMA.solution : OMA.R_oeis_a267826_R1.H1 := by
  refine ⟨?_, (mem_missing_iff.mpr mem_41405).2⟩
  have hset : {n : ℕ | n ≤ 41405 ∧ ¬ Rep n} = (missingList.toFinset : Set ℕ) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset]
    exact mem_missing_iff
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup missing_nodup, missing_len]

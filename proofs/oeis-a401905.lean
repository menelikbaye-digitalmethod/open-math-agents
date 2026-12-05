import OMAStatements.S_oeis_a401905

open OMA.S_oeis_a401905

namespace OMA.S_oeis_a401905

private inductive TreeValue : ℚ → Prop
  | zero : TreeValue 0
  | fuse {a b : ℚ} : TreeValue a → TreeValue b → |a - b| < 1 →
      TreeValue ((a + b + 1) / 2)

private theorem tree_iff (x : ℚ) : TreeValue x ↔ Fusible x := by
  constructor
  · intro h S h₀ h₁
    induction h with
    | zero => exact h₀
    | fuse _ _ hab ha hb => exact h₁ _ ha _ hb hab
  · intro h
    exact h {x | TreeValue x} TreeValue.zero (fun _ ha _ hb hab => TreeValue.fuse ha hb hab)

private theorem TreeValue.nonneg {x : ℚ} (h : TreeValue x) : 0 ≤ x := by
  induction h with
  | zero => rfl
  | fuse _ _ _ ha hb => linarith

private theorem TreeValue.fuse_le {a b : ℚ} (ha : TreeValue a) (hb : TreeValue b)
    (h : |a - b| ≤ 1) : TreeValue ((a + b + 1) / 2) := by
  rcases h.lt_or_eq with h | h
  · exact .fuse ha hb h
  · rw [abs_eq (by norm_num : (0 : ℚ) ≤ 1)] at h
    rcases h with h | h
    · convert ha using 1 <;> linarith
    · convert hb using 1 <;> linarith

private theorem TreeValue.add_half {x : ℚ} (h : TreeValue x) : TreeValue (x + 1 / 2) := by
  convert TreeValue.fuse h h (by simp) using 1 <;> ring

private theorem tree_nat (k : ℕ) : TreeValue (k : ℚ) := by
  induction k with
  | zero => exact .zero
  | succ k ih =>
    convert ih.add_half.add_half using 1 <;> push_cast <;> ring

private def tick (n : ℕ) (k : ℤ) : ℚ := (k : ℚ) / 2 ^ n

private theorem tick_fuse (n : ℕ) (i j : ℤ) :
    (tick n i + tick n j + 1) / 2 = tick (n + 1) (i + j + 2 ^ n) := by
  simp only [tick, Int.cast_add, Int.cast_pow, Int.cast_ofNat, pow_succ]
  field_simp
  <;> ring

private theorem tick_order (n : ℕ) {i j : ℤ} : tick n i ≤ tick n j ↔ i ≤ j := by
  rw [tick, tick, div_le_div_iff_of_pos_right (by positivity)]
  exact Int.cast_le

/-- Rounding both parents on the coarser grid supplies every intervening grid index. -/
private theorem rounded_parents (n : ℕ) {a b : ℚ} (hab : a ≤ b) (hd : b - a < 1)
    (m : ℤ) (hm₁ : ⌊a * 2 ^ n⌋ + ⌊b * 2 ^ n⌋ ≤ m)
    (hm₂ : m ≤ ⌈a * 2 ^ n⌉ + ⌈b * 2 ^ n⌉) :
    ∃ i j : ℤ, i + j = m ∧ |i - j| ≤ 2 ^ n ∧
      (i = ⌊a * 2 ^ n⌋ ∨ i = ⌈a * 2 ^ n⌉) ∧
      (j = ⌊b * 2 ^ n⌋ ∨ j = ⌈b * 2 ^ n⌉) := by
  let A := a * (2 : ℚ) ^ n
  let B := b * (2 : ℚ) ^ n
  let D := (2 : ℤ) ^ n
  have hD : (1 : ℤ) ≤ D := by
    have : 0 < D := by positivity
    omega
  have hcD : (D : ℚ) = 2 ^ n := by simp [D]
  have hAB : A ≤ B := mul_le_mul_of_nonneg_right hab (by positivity)
  have hBA : B < A + D := by
    rw [hcD]
    dsimp [A, B]
    nlinarith [mul_pos (sub_pos.mpr hd) (pow_pos (by norm_num : (0 : ℚ) < 2) n)]
  change ⌊A⌋ + ⌊B⌋ ≤ m at hm₁
  change m ≤ ⌈A⌉ + ⌈B⌉ at hm₂
  change ∃ i j : ℤ, i + j = m ∧ |i - j| ≤ D ∧
    (i = ⌊A⌋ ∨ i = ⌈A⌉) ∧ (j = ⌊B⌋ ∨ j = ⌈B⌉)
  have fA := Int.floor_le A
  have fA' := Int.lt_floor_add_one A
  have fB := Int.floor_le B
  have cA := Int.le_ceil A
  have cB' := Int.ceil_lt_add_one B
  have hfA : ⌊A⌋ ≤ ⌈A⌉ := Int.floor_le_ceil A
  have hfB : ⌊B⌋ ≤ ⌈B⌉ := Int.floor_le_ceil B
  have huA : ⌈A⌉ ≤ ⌊A⌋ + 1 := Int.ceil_le.mpr (by push_cast; linarith)
  have huB : ⌈B⌉ ≤ ⌊B⌋ + 1 := Int.ceil_le.mpr (by push_cast; linarith [Int.lt_floor_add_one B])
  have hff : ⌊A⌋ ≤ ⌊B⌋ := Int.floor_mono hAB
  have hd₁ : ⌊B⌋ ≤ ⌊A⌋ + D := by
    have h : ((⌊B⌋ : ℤ) : ℚ) < (↑(⌊A⌋ + D + 1) : ℚ) := by push_cast; linarith
    exact Int.lt_add_one_iff.mp (by exact_mod_cast h)
  have hd₂ : ⌈B⌉ ≤ ⌈A⌉ + D := by
    have h : ((⌈B⌉ : ℤ) : ℚ) < (↑(⌈A⌉ + D + 1) : ℚ) := by push_cast; linarith
    exact Int.lt_add_one_iff.mp (by exact_mod_cast h)
  let i := min ⌈A⌉ (m - ⌊B⌋)
  let j := m - i
  have hi : ⌊A⌋ ≤ i ∧ i ≤ ⌈A⌉ := by dsimp [i]; omega
  have hj : ⌊B⌋ ≤ j ∧ j ≤ ⌈B⌉ := by dsimp [j, i]; omega
  have hij : j ≤ i + D := by
    rcases le_total ⌈A⌉ (m - ⌊B⌋) with h | h
    · have : i = ⌈A⌉ := min_eq_left h
      omega
    · have : i = m - ⌊B⌋ := min_eq_right h
      dsimp [j] at *
      omega
  exact ⟨i, j, by dsimp [j]; omega, abs_le.mpr ⟨by omega, by omega⟩,
    by omega, by omega⟩

private theorem tick_fuse_le (n : ℕ) {i j : ℤ} (hi : TreeValue (tick n i))
    (hj : TreeValue (tick n j)) (hij : |i - j| ≤ 2 ^ n) :
    TreeValue (tick (n + 1) (i + j + 2 ^ n)) := by
  rw [← tick_fuse]
  apply TreeValue.fuse_le hi hj
  rw [tick, tick, ← sub_div, abs_div, div_le_iff₀ (by positivity)]
  rw [one_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℚ) < 2) n)]
  exact_mod_cast hij

/-- Rounding a fusible number up or down to a dyadic grid preserves fusibility. -/
private theorem tree_round (n : ℕ) (x : ℚ) (hx : TreeValue x) :
    TreeValue (tick n ⌊x * 2 ^ n⌋) ∧ TreeValue (tick n ⌈x * 2 ^ n⌉) := by
  induction n generalizing x with
  | zero =>
    constructor
    · have h : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx.nonneg
      rw [pow_zero, mul_one, tick, pow_zero, div_one, ← Int.toNat_of_nonneg h, Int.cast_natCast]
      exact tree_nat _
    · have h : 0 ≤ ⌈x⌉ := Int.ceil_nonneg hx.nonneg
      rw [pow_zero, mul_one, tick, pow_zero, div_one, ← Int.toNat_of_nonneg h, Int.cast_natCast]
      exact tree_nat _
  | succ n ih =>
    cases hx with
    | zero => simpa [tick] using (And.intro TreeValue.zero TreeValue.zero)
    | @fuse a b ha hb hd =>
      have step (a b : ℚ) (ha : TreeValue a) (hb : TreeValue b) (hab : a ≤ b)
          (hd : b - a < 1) :
          let z := (a + b + 1) / 2
          TreeValue (tick (n + 1) ⌊z * 2 ^ (n + 1)⌋) ∧
            TreeValue (tick (n + 1) ⌈z * 2 ^ (n + 1)⌉) := by
        let A := a * (2 : ℚ) ^ n
        let B := b * (2 : ℚ) ^ n
        let D := (2 : ℤ) ^ n
        let z := (a + b + 1) / 2
        have hz : z * 2 ^ (n + 1) = A + B + (D : ℚ) := by
          simp only [z, A, B, D, Int.cast_pow, Int.cast_ofNat, pow_succ]
          ring
        change TreeValue (tick (n + 1) ⌊z * 2 ^ (n + 1)⌋) ∧
          TreeValue (tick (n + 1) ⌈z * 2 ^ (n + 1)⌉)
        rw [hz, Int.floor_add_intCast, Int.ceil_add_intCast]
        have hl : ⌊A⌋ + ⌊B⌋ ≤ ⌊A + B⌋ := by
          apply Int.le_floor.mpr
          push_cast
          linarith [Int.floor_le A, Int.floor_le B]
        have hu : ⌈A + B⌉ ≤ ⌈A⌉ + ⌈B⌉ := by
          apply Int.ceil_le.mpr
          push_cast
          linarith [Int.le_ceil A, Int.le_ceil B]
        have H (m : ℤ) (hm₁ : ⌊A⌋ + ⌊B⌋ ≤ m) (hm₂ : m ≤ ⌈A⌉ + ⌈B⌉) :
            TreeValue (tick (n + 1) (m + D)) := by
          obtain ⟨i, j, hs, hdist, hi, hj⟩ := rounded_parents n hab hd m hm₁ hm₂
          rw [← hs]
          apply tick_fuse_le n _ _ hdist
          · rcases hi with rfl | rfl
            · exact (ih a ha).1
            · exact (ih a ha).2
          · rcases hj with rfl | rfl
            · exact (ih b hb).1
            · exact (ih b hb).2
        have hc := Int.floor_le_ceil (A + B)
        exact ⟨H _ hl (hc.trans hu), H _ (hl.trans hc) hu⟩
      rcases le_total a b with hab | hba
      · exact step a b ha hb hab (by linarith [(abs_lt.mp hd).1])
      · simpa only [add_comm a b] using step b a hb ha hba (abs_lt.mp hd).2

/-- A nonzero grid value has parents on the preceding grid. -/
private theorem grid_parents (n k : ℕ) (hn : 0 < n) (hnz : k ≠ 0)
    (hk : TreeValue (tick (n + 1) k)) :
    ∃ i j : ℕ, i ≤ j ∧ j < i + 2 ^ n ∧ k = i + j + 2 ^ n ∧
      TreeValue (tick n i) ∧ TreeValue (tick n j) := by
  have h (a b : ℚ) (ha : TreeValue a) (hb : TreeValue b) (hab : a ≤ b)
      (hd : b - a < 1) (hk : (a + b + 1) / 2 = tick (n + 1) k) :
      ∃ i j : ℕ, i ≤ j ∧ j < i + 2 ^ n ∧ k = i + j + 2 ^ n ∧
        TreeValue (tick n i) ∧ TreeValue (tick n j) := by
    let m : ℤ := (k : ℤ) - 2 ^ n
    have hm : (m : ℚ) = a * 2 ^ n + b * 2 ^ n := by
      dsimp [m]
      simp only [tick, Int.cast_natCast, pow_succ] at hk
      have hpos : (0 : ℚ) < 2 ^ n * 2 := by positivity
      have hEq := (eq_div_iff (ne_of_gt hpos)).mp hk
      push_cast
      nlinarith only [hEq]
    let i := ⌈a * 2 ^ n⌉
    let j := ⌊b * 2 ^ n⌋
    have hia : TreeValue (tick n i) := (tree_round n a ha).2
    have hjb : TreeValue (tick n j) := (tree_round n b hb).1
    have hij : i + j = m := by
      have hl := Int.floor_le (b * (2 : ℚ) ^ n)
      have hu := Int.lt_floor_add_one (b * (2 : ℚ) ^ n)
      have e : i = m - j := by
        apply (Int.ceil_eq_iff).mpr
        push_cast
        constructor <;> linarith
      omega
    have hD : (1 : ℤ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
    have hq : (0 : ℚ) < 2 ^ n := by positivity
    have hc : (a * (2 : ℚ) ^ n) ≤ b * 2 ^ n := mul_le_mul_of_nonneg_right hab hq.le
    have hbA : b * (2 : ℚ) ^ n < a * 2 ^ n + 2 ^ n := by
      have := mul_lt_mul_of_pos_right (show b < a + 1 by linarith) hq
      linarith
    have hd₁ : j - i < (2 : ℤ) ^ n := by
      exact_mod_cast (show (j : ℚ) - (i : ℚ) < 2 ^ n by
        dsimp [i, j]
        linarith [Int.floor_le (b * (2 : ℚ) ^ n), Int.le_ceil (a * (2 : ℚ) ^ n)])
    have hd₂ : i - j < (2 : ℤ) ^ n := by
      have h : i ≤ j + 1 := by
        apply Int.ceil_le.mpr
        push_cast
        exact hc.trans (Int.lt_floor_add_one _).le
      omega
    have hi₀ : 0 ≤ i := (tick_order n).mp (by simpa [tick] using hia.nonneg :
      tick n 0 ≤ tick n i)
    have hj₀ : 0 ≤ j := (tick_order n).mp (by simpa [tick] using hjb.nonneg :
      tick n 0 ≤ tick n j)
    have hi' : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi₀
    have hj' : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj₀
    have hsum : k = i.toNat + j.toNat + 2 ^ n := by
      dsimp [m] at hij
      exact_mod_cast (show (k : ℤ) = (i.toNat : ℤ) + (j.toNat : ℤ) + 2 ^ n by omega)
    rw [← hi'] at hia
    rw [← hj'] at hjb
    have hp : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
    rcases le_total i.toNat j.toNat with h | h
    · exact ⟨_, _, h, by omega, hsum, hia, hjb⟩
    · exact ⟨_, _, h, by omega, by omega, hjb, hia⟩
  have hv (z : ℚ) (hz : TreeValue z) :
      z = 0 ∨ ∃ a b, TreeValue a ∧ TreeValue b ∧ |a - b| < 1 ∧ z = (a+b+1)/2 := by
    cases hz with
    | zero => exact Or.inl rfl
    | fuse ha hb hd => exact Or.inr ⟨_, _, ha, hb, hd, rfl⟩
  rcases hv _ hk with hz | ⟨a, b, ha, hb, hd, hz⟩
  · have : k = 0 := by simpa [tick] using hz
    exact (hnz this).elim
  · rcases le_total a b with hab | hba
    · exact h a b ha hb hab (by linarith [(abs_lt.mp hd).1]) hz.symm
    · exact h b a hb ha hba (abs_lt.mp hd).2 (by rw [hz]; ring)

/-- Any fusible number in the proposed gap rounds to its midpoint on at least one side. -/
private theorem midpoint_excludes (hm : ¬ TreeValue (tick 52 11258999068426241))
    (x : ℚ) (hx : TreeValue x) (hl : 5 / 2 < x) : 5 / 2 + 1 / 2 ^ 51 ≤ x := by
  by_contra! hu
  have hl' : (11258999068426240 : ℚ) < x * 2 ^ 52 := by
    norm_num at *
    linarith
  have hu' : x * 2 ^ 52 < (11258999068426242 : ℚ) := by
    norm_num at *
    linarith
  have hr := tree_round 52 x hx
  apply hm
  by_cases h : x * 2 ^ 52 < (11258999068426241 : ℚ)
  · have he : ⌈x * 2 ^ 52⌉ = (11258999068426241 : ℤ) := by
      refine le_antisymm (Int.ceil_le.mpr (by exact_mod_cast h.le)) ?_
      have h' : (11258999068426240 : ℤ) < ⌈x * 2 ^ 52⌉ :=
        Int.lt_ceil.mpr (by exact_mod_cast hl')
      omega
    simpa only [he] using hr.2
  · have he : ⌊x * 2 ^ 52⌋ = (11258999068426241 : ℤ) := by
      refine le_antisymm ?_ (Int.le_floor.mpr (by push_cast; exact le_of_not_gt h))
      have h' : ⌊x * 2 ^ 52⌋ < (11258999068426242 : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hu')
      omega
    exact he ▸ hr.1

private theorem fuse_eq {a b c : ℚ} (ha : TreeValue a) (hb : TreeValue b)
    (hd : |a - b| < 1) (he : (a + b + 1) / 2 = c) : TreeValue c :=
  he ▸ TreeValue.fuse ha hb hd

private theorem v0_0 : TreeValue (0 : ℚ) := tree_nat 0
private theorem v1_1 : TreeValue (1 / 2 ^ 1 : ℚ) :=
    fuse_eq v0_0 v0_0 (by norm_num) (by norm_num)

private theorem v2_3 : TreeValue (3 / 2 ^ 2 : ℚ) :=
    fuse_eq v0_0 v1_1 (by norm_num) (by norm_num)

private theorem v3_9 : TreeValue (9 / 2 ^ 3 : ℚ) :=
    fuse_eq v1_1 v2_3 (by norm_num) (by norm_num)

private theorem v4_21 : TreeValue (21 / 2 ^ 4 : ℚ) :=
    fuse_eq v1_1 v3_9 (by norm_num) (by norm_num)

private theorem v5_49 : TreeValue (49 / 2 ^ 5 : ℚ) :=
    fuse_eq v2_3 v4_21 (by norm_num) (by norm_num)

private theorem v3_7 : TreeValue (7 / 2 ^ 3 : ℚ) :=
    fuse_eq v0_0 v2_3 (by norm_num) (by norm_num)

private theorem v4_15 : TreeValue (15 / 2 ^ 4 : ℚ) :=
    fuse_eq v0_0 v3_7 (by norm_num) (by norm_num)

private theorem v5_31 : TreeValue (31 / 2 ^ 5 : ℚ) :=
    fuse_eq v0_0 v4_15 (by norm_num) (by norm_num)

private theorem v6_63 : TreeValue (63 / 2 ^ 6 : ℚ) :=
    fuse_eq v0_0 v5_31 (by norm_num) (by norm_num)

private theorem v7_189 : TreeValue (189 / 2 ^ 7 : ℚ) :=
    fuse_eq v5_31 v6_63 (by norm_num) (by norm_num)

private theorem v7_127 : TreeValue (127 / 2 ^ 7 : ℚ) :=
    fuse_eq v0_0 v6_63 (by norm_num) (by norm_num)

private theorem v8_255 : TreeValue (255 / 2 ^ 8 : ℚ) :=
    fuse_eq v7_127 v0_0 (by norm_num) (by norm_num)

private theorem v9_511 : TreeValue (511 / 2 ^ 9 : ℚ) :=
    fuse_eq v8_255 v0_0 (by norm_num) (by norm_num)

private theorem v10_1503 : TreeValue (1503 / 2 ^ 10 : ℚ) :=
    fuse_eq v4_15 v9_511 (by norm_num) (by norm_num)

private theorem v8_375 : TreeValue (375 / 2 ^ 8 : ℚ) :=
    fuse_eq v4_15 v7_127 (by norm_num) (by norm_num)

private theorem v5_45 : TreeValue (45 / 2 ^ 5 : ℚ) :=
    fuse_eq v1_1 v4_21 (by norm_num) (by norm_num)

private theorem v6_93 : TreeValue (93 / 2 ^ 6 : ℚ) :=
    fuse_eq v1_1 v5_45 (by norm_num) (by norm_num)

private theorem v10_1023 : TreeValue (1023 / 2 ^ 10 : ℚ) :=
    fuse_eq v9_511 v0_0 (by norm_num) (by norm_num)

private theorem v11_2047 : TreeValue (2047 / 2 ^ 11 : ℚ) :=
    fuse_eq v10_1023 v0_0 (by norm_num) (by norm_num)

private theorem v12_4095 : TreeValue (4095 / 2 ^ 12 : ℚ) :=
    fuse_eq v11_2047 v0_0 (by norm_num) (by norm_num)

private theorem v13_11775 : TreeValue (11775 / 2 ^ 13 : ℚ) :=
    fuse_eq v12_4095 v3_7 (by norm_num) (by norm_num)

private theorem v11_2943 : TreeValue (2943 / 2 ^ 11 : ℚ) :=
    fuse_eq v10_1023 v3_7 (by norm_num) (by norm_num)

private theorem v9_735 : TreeValue (735 / 2 ^ 9 : ℚ) :=
    fuse_eq v3_7 v8_255 (by norm_num) (by norm_num)

private theorem v7_183 : TreeValue (183 / 2 ^ 7 : ℚ) :=
    fuse_eq v3_7 v6_63 (by norm_num) (by norm_num)

private theorem v13_8191 : TreeValue (8191 / 2 ^ 13 : ℚ) :=
    fuse_eq v12_4095 v0_0 (by norm_num) (by norm_num)

private theorem v14_16383 : TreeValue (16383 / 2 ^ 14 : ℚ) :=
    fuse_eq v13_8191 v0_0 (by norm_num) (by norm_num)

private theorem v15_32767 : TreeValue (32767 / 2 ^ 15 : ℚ) :=
    fuse_eq v14_16383 v0_0 (by norm_num) (by norm_num)

private theorem v16_90111 : TreeValue (90111 / 2 ^ 16 : ℚ) :=
    fuse_eq v15_32767 v2_3 (by norm_num) (by norm_num)

private theorem v14_22527 : TreeValue (22527 / 2 ^ 14 : ℚ) :=
    fuse_eq v13_8191 v2_3 (by norm_num) (by norm_num)

private theorem v12_5631 : TreeValue (5631 / 2 ^ 12 : ℚ) :=
    fuse_eq v11_2047 v2_3 (by norm_num) (by norm_num)

private theorem v10_1407 : TreeValue (1407 / 2 ^ 10 : ℚ) :=
    fuse_eq v9_511 v2_3 (by norm_num) (by norm_num)

private theorem v8_351 : TreeValue (351 / 2 ^ 8 : ℚ) :=
    fuse_eq v2_3 v7_127 (by norm_num) (by norm_num)

private theorem v5_39 : TreeValue (39 / 2 ^ 5 : ℚ) :=
    fuse_eq v1_1 v4_15 (by norm_num) (by norm_num)

private theorem v6_87 : TreeValue (87 / 2 ^ 6 : ℚ) :=
    fuse_eq v1_1 v5_39 (by norm_num) (by norm_num)

private theorem v16_65535 : TreeValue (65535 / 2 ^ 16 : ℚ) :=
    fuse_eq v15_32767 v0_0 (by norm_num) (by norm_num)

private theorem v17_131071 : TreeValue (131071 / 2 ^ 17 : ℚ) :=
    fuse_eq v16_65535 v0_0 (by norm_num) (by norm_num)

private theorem v18_262143 : TreeValue (262143 / 2 ^ 18 : ℚ) :=
    fuse_eq v17_131071 v0_0 (by norm_num) (by norm_num)

private theorem v19_655359 : TreeValue (655359 / 2 ^ 19 : ℚ) :=
    fuse_eq v18_262143 v1_1 (by norm_num) (by norm_num)

private theorem v17_163839 : TreeValue (163839 / 2 ^ 17 : ℚ) :=
    fuse_eq v16_65535 v1_1 (by norm_num) (by norm_num)

private theorem v15_40959 : TreeValue (40959 / 2 ^ 15 : ℚ) :=
    fuse_eq v14_16383 v1_1 (by norm_num) (by norm_num)

private theorem v13_10239 : TreeValue (10239 / 2 ^ 13 : ℚ) :=
    fuse_eq v12_4095 v1_1 (by norm_num) (by norm_num)

private theorem v11_2559 : TreeValue (2559 / 2 ^ 11 : ℚ) :=
    fuse_eq v10_1023 v1_1 (by norm_num) (by norm_num)

private theorem v9_639 : TreeValue (639 / 2 ^ 9 : ℚ) :=
    fuse_eq v8_255 v1_1 (by norm_num) (by norm_num)

private theorem v7_159 : TreeValue (159 / 2 ^ 7 : ℚ) :=
    fuse_eq v1_1 v6_63 (by norm_num) (by norm_num)

private theorem v19_524287 : TreeValue (524287 / 2 ^ 19 : ℚ) :=
    fuse_eq v18_262143 v0_0 (by norm_num) (by norm_num)

private theorem v8_441 : TreeValue (441 / 2 ^ 8 : ℚ) :=
    fuse_eq v5_31 v7_189 (by norm_num) (by norm_num)

private theorem v9_945 : TreeValue (945 / 2 ^ 9 : ℚ) :=
    fuse_eq v5_31 v8_441 (by norm_num) (by norm_num)

private theorem v10_1953 : TreeValue (1953 / 2 ^ 10 : ℚ) :=
    fuse_eq v5_31 v9_945 (by norm_num) (by norm_num)

private theorem v11_3969 : TreeValue (3969 / 2 ^ 11 : ℚ) :=
    fuse_eq v5_31 v10_1953 (by norm_num) (by norm_num)

private theorem v19_1032319 : TreeValue (1032319 / 2 ^ 19 : ℚ) :=
    fuse_eq v18_262143 v11_3969 (by norm_num) (by norm_num)

private theorem v20_2080831 : TreeValue (2080831 / 2 ^ 20 : ℚ) :=
    fuse_eq v13_8191 v19_1032319 (by norm_num) (by norm_num)

private theorem v21_4177981 : TreeValue (4177981 / 2 ^ 21 : ℚ) :=
    fuse_eq v19_524287 v20_2080831 (by norm_num) (by norm_num)

private theorem v22_8372281 : TreeValue (8372281 / 2 ^ 22 : ℚ) :=
    fuse_eq v19_524287 v21_4177981 (by norm_num) (by norm_num)

private theorem v23_16760881 : TreeValue (16760881 / 2 ^ 23 : ℚ) :=
    fuse_eq v19_524287 v22_8372281 (by norm_num) (by norm_num)

private theorem v24_33538081 : TreeValue (33538081 / 2 ^ 24 : ℚ) :=
    fuse_eq v19_524287 v23_16760881 (by norm_num) (by norm_num)

private theorem v25_67092481 : TreeValue (67092481 / 2 ^ 25 : ℚ) :=
    fuse_eq v19_524287 v24_33538081 (by norm_num) (by norm_num)

private theorem v26_138395649 : TreeValue (138395649 / 2 ^ 26 : ℚ) :=
    fuse_eq v25_67092481 v3_9 (by norm_num) (by norm_num)

private theorem v27_287293441 : TreeValue (287293441 / 2 ^ 27 : ℚ) :=
    fuse_eq v5_39 v26_138395649 (by norm_num) (by norm_num)

private theorem v28_588234753 : TreeValue (588234753 / 2 ^ 28 : ℚ) :=
    fuse_eq v7_159 v27_287293441 (by norm_num) (by norm_num)

private theorem v29_1191690241 : TreeValue (1191690241 / 2 ^ 29 : ℚ) :=
    fuse_eq v9_639 v28_588234753 (by norm_num) (by norm_num)

private theorem v30_2399387649 : TreeValue (2399387649 / 2 ^ 30 : ℚ) :=
    fuse_eq v11_2559 v29_1191690241 (by norm_num) (by norm_num)

private theorem v31_4815175681 : TreeValue (4815175681 / 2 ^ 31 : ℚ) :=
    fuse_eq v13_10239 v30_2399387649 (by norm_num) (by norm_num)

private theorem v32_9646948353 : TreeValue (9646948353 / 2 ^ 32 : ℚ) :=
    fuse_eq v15_40959 v31_4815175681 (by norm_num) (by norm_num)

private theorem v33_19310592001 : TreeValue (19310592001 / 2 ^ 33 : ℚ) :=
    fuse_eq v17_163839 v32_9646948353 (by norm_num) (by norm_num)

private theorem v34_38637928449 : TreeValue (38637928449 / 2 ^ 34 : ℚ) :=
    fuse_eq v19_655359 v33_19310592001 (by norm_num) (by norm_num)

private theorem v35_78366375937 : TreeValue (78366375937 / 2 ^ 35 : ℚ) :=
    fuse_eq v4_21 v34_38637928449 (by norm_num) (by norm_num)

private theorem v36_159433883649 : TreeValue (159433883649 / 2 ^ 36 : ℚ) :=
    fuse_eq v6_87 v35_78366375937 (by norm_num) (by norm_num)

private theorem v37_322374205441 : TreeValue (322374205441 / 2 ^ 37 : ℚ) :=
    fuse_eq v8_351 v36_159433883649 (by norm_num) (by norm_num)

private theorem v38_648657502209 : TreeValue (648657502209 / 2 ^ 38 : ℚ) :=
    fuse_eq v10_1407 v37_322374205441 (by norm_num) (by norm_num)

private theorem v39_1301425422337 : TreeValue (1301425422337 / 2 ^ 39 : ℚ) :=
    fuse_eq v12_5631 v38_648657502209 (by norm_num) (by norm_num)

private theorem v40_2607061925889 : TreeValue (2607061925889 / 2 ^ 40 : ℚ) :=
    fuse_eq v14_22527 v39_1301425422337 (by norm_num) (by norm_num)

private theorem v41_5218385264641 : TreeValue (5218385264641 / 2 ^ 41 : ℚ) :=
    fuse_eq v16_90111 v40_2607061925889 (by norm_num) (by norm_num)

private theorem v42_10509784973313 : TreeValue (10509784973313 / 2 ^ 42 : ℚ) :=
    fuse_eq v5_45 v41_5218385264641 (by norm_num) (by norm_num)

private theorem v43_21195663605761 : TreeValue (21195663605761 / 2 ^ 43 : ℚ) :=
    fuse_eq v7_183 v42_10509784973313 (by norm_num) (by norm_num)

private theorem v44_42618960478209 : TreeValue (42618960478209 / 2 ^ 44 : ℚ) :=
    fuse_eq v9_735 v43_21195663605761 (by norm_num) (by norm_num)

private theorem v45_85491324026881 : TreeValue (85491324026881 / 2 ^ 45 : ℚ) :=
    fuse_eq v11_2943 v44_42618960478209 (by norm_num) (by norm_num)

private theorem v46_171248936026113 : TreeValue (171248936026113 / 2 ^ 46 : ℚ) :=
    fuse_eq v13_11775 v45_85491324026881 (by norm_num) (by norm_num)

private theorem v47_343872261586945 : TreeValue (343872261586945 / 2 ^ 47 : ℚ) :=
    fuse_eq v6_93 v46_171248936026113 (by norm_num) (by norm_num)

private theorem v48_690768180150273 : TreeValue (690768180150273 / 2 ^ 48 : ℚ) :=
    fuse_eq v8_375 v47_343872261586945 (by norm_num) (by norm_num)

private theorem v49_1385384650997761 : TreeValue (1385384650997761 / 2 ^ 49 : ℚ) :=
    fuse_eq v10_1503 v48_690768180150273 (by norm_num) (by norm_num)

private theorem v50_2779565395017729 : TreeValue (2779565395017729 / 2 ^ 50 : ℚ) :=
    fuse_eq v7_189 v49_1385384650997761 (by norm_num) (by norm_num)

private theorem v51_5629499534213121 : TreeValue (5629499534213121 / 2 ^ 51 : ℚ) :=
    fuse_eq v5_49 v50_2779565395017729 (by norm_num) (by norm_num)

/-- The right endpoint is obtained by finitely many fusions. -/
private theorem endpoint_fusible : TreeValue (5 / 2 + 1 / 2 ^ 51) := by
  convert v51_5629499534213121 using 1 <;> norm_num

/-- Each row encodes subsets of a dyadic block by binary subdivision.
The first four indices denote the empty block, the full block, the singleton at zero,
and the full block with index one removed. -/
private def packedRows : List ℕ := [
  0xfffffffdfffdfdd1fffdfdd1fdd1d101fffffffffffdfdd1fdd1d101d101000100000001fffffffffffffffdfdd1d101d1010001000000010000000000000000000000000000000000000000000000000000000000000000,
  0x30a0a09010a0907030907040201080704020000000000000000,
  0x30c0c0b010c0b09030b09070a0907040201080704020000000000000000,
  0x30e0e0d010e0d0b010c030d0b090c0b09070a0907040201080704020000000000000000,
  0x31111100111100e010f03100e0b030c0f0e0b09010d0c0b09070a0907040201080704020000000000000000,
  0x31515140115141201130314120f0111031013120f0c110d100f0c09010e0d0c0907010b0a0907040203080704020000000000000000,
  0x31a1a19011a19170118031917140116031518171410031216111514100d0113120e11100d0a030f0e0d0a07010c0b0a07040209080704020000000000000000,
  0x31f1f1e011f1e1c011d031e1c19011b031a1d1c1915011803171b161a191511181317121615110d0114130e12110d0a100f0e0d0a07010c0b0a07040209080704020000000000000000,
  0x32424230124232101220323211e0120031f22211e1a011d031c201b1f1e1a1503181d171c161b1a15110119181317121615110d0314130e12110d0a100f0e0d0a07010c0b0a07040209080704020000000000000000,
  0x32a2a29012a292701280329272401260325282724200123032226212524201b011f031e231d221c21201b161f191e181d171c1b16110115011a191318121716110d1514130e12110d0a100f0e0d0a07010c0b0a07040209080704020000000000000000,
  0x33131300131302e012f03302e2b012d032c2f2e2b27012a03292d282c2b2722012603252a2429232827221c0320261f251e241d23221c170121201a1f191e181d1c17110115031b1a1319121817110d01161514130e12110d0a100f0e0d0a07010c0b0a07040209080704020000000000000000,
  0x339393801393836013703383633013503343736332f01320331353034332f2a012e032d322c312b302f2a24012903282e272d262c252b2a241e292228212720261f25241e18011d0123221b211a20191f1e181203161d1c1b141a131918120d01171615140e13120d0a0111100f0e0d0a07030c0b0a07040209080704020000000000000000,
  0x34242410142413f014003413f3c013e033d403f3c38013b033a3e393d3c3833013703363b353a343938332d013203313730362f352e34332d26032b322a312930282f272e2d2620012c2b242a232922282127262019011f011e0325241c231b221a212019131f171e1d1c151b141a19130e01181716150f14130e0a011211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x34b4b4a014b4a480149034a484501470346494845410144034347424645413c0140033f443e433d42413c36013b033a40393f383e373d3c362f013503343b333a323931383037362f28352d342c332b322a3129302f28210127012e2d252c242b232a2229282119011f031e2726251c241b231a2221191301201f171e1d1c151b141a19130e03181716150f14130e0a011211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x35555540155545201530354524f0151035053524f4b014e034d514c504f4b46014a03494e484d474c4b4640014503444a434942484147464039013f033e453d443c433b423a4140393103373f363e353d343c333b323a39312a0138372f362e352d342c332b32312a220129012803302f262e252d242c232b2a221a0320291f2827261d251c241b23221a13012120171f1e1d151c141b1a130e19181716150f14130e0a011211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x35f5f5e015f5e5c015d035e5c59015b035a5d5c5955015803575b565a59555001540353585257515655504a014f034e544d534c524b51504a43014903484f474e464d454c444b4a433b014203414940483f473e463d453c44433b334239413840373f363e353d343c3b332b0132013a3930382f372e362d352c34332b22012a01290328323130262f252e242d232c2b221a2a20291f2827261d251c241b23221a13012120171f1e1d151c141b1a130e19181716150f14130e0a011211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x36a6a69016a696701680369676401660365686764600163036266616564605b015f035e635d625c61605b55015a03595f585e575d565c5b554e015403535a5259515850574f56554e46014d034c544b534a5249514850474f4e463d03444d434c424b414a40493f483e47463d350145443b433a4239413840373f363e3d352c01340133033c3b313a30392f382e372d36352c22012a032934283332312630252f242e232d2c221a012b2a20291f2827261d251c241b23221a13032120171f1e1d151c141b1a130e19181716150f14130e0a011211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x376767501767573017403757370017203717473706c016f036e726d71706c67016b036a6f696e686d6c6761016603656b646a6369626867615a0160035f665e655d645c635b62615a520159035860575f565e555d545c535b5a524901510350594f584e574d564c554b544a53524940514750464f454e444d434c424b414a494037013f0148473d463c453b443a433942384140372d0136013503343f3e3d323c313b303a2f392e38372d23032b362a352934333227312630252f242e2d231a0122012c2b202a1f2928271d261c251b24231a13222120171f1e1d151c141b1a130e19181716150f14130e0a011211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x38383820183828001810382807d017f037e81807d79017c037b7f7a7e7d7974017803777c767b757a79746e0173037278717770766f75746e67016d036c736b726a716970686f6e675f016603656d646c636b626a61696068675f56015e035d665c655b645a635962586157605f564c03545e535d525c515b505a4f594e584d57564c430155544a53495248514750464f454e444d4c433901420141034b4a3f493e483d473c463b453a4443392e013801370336423541403f333e323d313c303b2f3a392e24382c372b362a353433283227312630252f2e241a0122012d2c202b1f2a29281d271c261b25241a130123222120171f1e1d151c141b1a130e19181716150f14130e0a011211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x39191900191908e018f03908e8b018d038c8f8e8b87018a03898d888c8b8782018603858a8489838887827c01810380867f857e847d83827c75017b037a817980787f777e767d7c756d017403737b727a717970786f776e76756d64016c036b746a73697268716770666f656e6d645a016303626c616b606a5f695e685d675c665b65645a5063586257615660555f545e535d525c515b5a5046014f0159584d574c564b554a5449534852475150463b0145014403434f4e4d414c404b3f4a3e493d483c47463b2f01390338453744364342413440333f323e313d303c3b2f25013a392d382c372b36353429332832273126302f251b0123032e2d212c202b2a291e281d271c26251b13012423222117201f1e151d141c1b130e011a19181716150f14130e0a031211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x3a0a09f01a09f9d019e039f9d9a019c039b9e9d9a96019903989c979b9a969101950394999398929796918b0190038f958e948d938c92918b84018a038990888f878e868d858c8b847c018303828a818980887f877e867d85847c73017b037a83798278817780767f757e747d7c7369017203717b707a6f796e786d776c766b756a7473695e03677266716570646f636e626d616c606b5f6a695e540168675c665b655a645963586257615660555f5e544901530152035d5c505b4f5a4e594d584c574b564a5554493d0148014703465345525150434f424e414d404c3f4b3e4a493d31033b483a47394638454443364235413440333f323e3d31260130013c3b2e3a2d392c3837362a3529342833273231261c0324302f2e222d212c2b2a1f291e281d27261c1401252423221821201f161e151d1c140e011b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x3afafae01afaeac01ad03aeaca901ab03aaadaca9a501a803a7aba6aaa9a5a001a403a3a8a2a7a1a6a5a09a019f039ea49da39ca29ba1a09a93019903989f979e969d959c949b9a938b019203919990988f978e968d958c94938b82018a03899288918790868f858e848d838c8b8278018103808a7f897e887d877c867b857a84798382786d01770376817580747f737e727d717c707b6f7a6e79786d62776b766a7569746873677266716570646f636e6d62570161016c6b5f6a5e695d685c675b665a655964586362574b01560155035461605f525e515d505c4f5b4e5a4d594c58574b3e014a014903485647554654535244514350424f414e404d3f4c4b3e324a3c493b483a47394645443743364235413440333f3e322601310130013d3c2e3b2d3a2c3938372a3629352834273332261c3124302f2e222d212c2b2a1f291e281d27261c1401252423221821201f161e151d1c140e011b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x1bfbebc01bd03bebcb901bb03babdbcb9b501b803b7bbb6bab9b5b001b403b3b8b2b7b1b6b5b0aa01af03aeb4adb3acb2abb1b0aaa301a903a8afa7aea6ada5aca4abaaa39b01a203a1a9a0a89fa79ea69da59ca4a39b92019a0399a298a197a0969f959e949d939c9b9288019103909a8f998e988d978c968b958a94899392887d01870386918590848f838e828d818c808b7f8a7e89887d71037b877a86798578847783768275817480737f727e7d7166017c7b6f7a6e796d786c776b766a7569746873677271665a0165016403706f626e616d606c5f6b5e6a5d695c685b67665a4d015901580357655664636254615360525f515e505d4f5c4e5b5a4d3f014b034a5949584857475655544553445243514250414f404e4d3f33014c4b3d4a3c493b483a474645384437433642354134403f332601310130033e3d2e3c2d3b2c3a39382a3729362835273433261c01323124302f2e222d212c2b2a1f291e281d27261c1403252423221821201f161e151d1c140e011b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x1cc03cbcecdcac601c903c8ccc7cbcac6c101c503c4c9c3c8c2c7c6c1bb01c003bfc5bec4bdc3bcc2c1bbb401ba03b9c0b8bfb7beb6bdb5bcbbb4ac01b303b2bab1b9b0b8afb7aeb6adb5b4aca301ab03aab3a9b2a8b1a7b0a6afa5aea4adaca39901a203a1aba0aa9fa99ea89da79ca69ba59aa4a3998e01980397a296a195a0949f939e929d919c909b8f9a998e82018d038c988b978a96899588948793869285918490838f8e82768d808c7f8b7e8a7d897c887b877a8679857884778382766a0175018180737f727e717d707c6f7b6e7a6d796c786b77766a5d016901680367757473657264716370626f616e606d5f6c5e6b6a5d4f015c015b035a6959685867666556645563546253615260515f505e5d4f41034d5c4c5b4b5a4a59495857564755465445534452435142504f41340140014e4d3e4c3d4b3c4a3b4948473946384537443643354241342701320331403f3e2f3d2e3c2d3b3a392b382a372936283534271c0133322431302f222e212d2c2b1f2a1e291d28271c1426252423221821201f161e151d1c140e011b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x1d603d5dad4d9d3d8d7d2cc01d103d0d6cfd5ced4cdd3d2ccc501cb03cad1c9d0c8cfc7cec6cdccc5bd01c403c3cbc2cac1c9c0c8bfc7bec6c5bdb401bc03bbc4bac3b9c2b8c1b7c0b6bfb5bebdb4aa01b303b2bcb1bbb0baafb9aeb8adb7acb6abb5b4aa9f01a903a8b3a7b2a6b1a5b0a4afa3aea2ada1aca0abaa9f93019e039da99ca89ba79aa699a598a497a396a295a194a09f938603919e909d8f9c8e9b8d9a8c998b988a9789968895879493867a0192918490838f828e818d808c7f8b7e8a7d897c887b87867a6d017901780385847683758274817380727f717e707d6f7c6e7b7a6d5f016c016b036a7969787776677566746573647263716270616f606e6d5f50015e015d035c6c5b6b5a6a5969686757665665556454635362526151605f50425e4e5d4d5c4c5b4b5a4a59585748564755465445534452435150423401410140014f4e3e4d3d4c3c4b3b4a49483947384637453644354342342703324131403f3e2f3d2e3c2d3b3a392b382a372936283534271c0133322431302f222e212d2c2b1f2a1e291d28271c1426252423221821201f161e151d1c140e011b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x1dd03dce3dbe2dae1d9e0d8dfded7cf01d603d5ddd4dcd3dbd2dad1d9d0d8d7cfc601ce03cdd6ccd5cbd4cad3c9d2c8d1c7d0cfc6bc01c503c4cec3cdc2ccc1cbc0cabfc9bec8bdc7c6bcb101bb03bac5b9c4b8c3b7c2b6c1b5c0b4bfb3beb2bdbcb1a501b003afbbaebaadb9acb8abb7aab6a9b5a8b4a7b3a6b2b1a59801a403a3b0a2afa1aea0ad9fac9eab9daa9ca99ba89aa799a6a5988ba496a395a294a193a0929f919e909d8f9c8e9b8d9a8c99988b7e018a019796889587948693859284918390828f818e808d7f8c8b7e70017d017c037b8a898879877886778576847583748273817280717f7e7061016f016e036d7d6c7c6b7b7a7969786877677666756574647363726271706151015f035e6f5d6e5c6d5b6c5a6b6a69586857675666556554645363526261514301605f4f5e4e5d4d5c4c5b4b5a595849574856475546544553445251433401420141014003504f3e4e3d4d3c4c3b4b4a493948384737463645354443342742324131403f3e2f3d2e3c2d3b3a392b382a372936283534271c0133322431302f222e212d2c2b1f2a1e291d28271c1426252423221821201f161e151d1c140e011b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x1e103e0e9dfe8dee7dde6dce5dbe4dae3e2d9cf01d803d7e1d6e0d5dfd4ded3ddd2dcd1dbd0dad9cfc401ce03cdd8ccd7cbd6cad5c9d4c8d3c7d2c6d1c5d0cfc4b801c303c2cec1cdc0ccbfcbbecabdc9bcc8bbc7bac6b9c5c4b8ab01b703b6c3b5c2b4c1b3c0b2bfb1beb0bdafbcaebbadbaacb9b8ab9d03a9b7a8b6a7b5a6b4a5b3a4b2a3b1a2b0a1afa0ae9fad9eacab9d9001aaa99ba89aa799a698a597a496a395a294a193a0929f919e9d9082018f018e039c9b8c9a8b998a98899788968795869485938492839190827301810180037f8f7e8e8d8c7c8b7b8a7a89798878877786768575847483827363017201710370816f806e7f6d7e7d7c6b7b6a7a69796878677766766575647473635303617260715f705e6f5d6e5c6d6c6b5a6a596958685767566655655464635344015201626150604f5f4e5e4d5d4c5c5b5a4a59495848574756465545545344340142014103405251503e4f3d4e3c4d3b4c4b4a39493848374736463545443427014342324131403f3e2f3d2e3c2d3b3a392b382a372936283534271c0333322431302f222e212d2c2b1f2a1e291d28271c1426252423221821201f161e151d1c140e011b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x1e203e1ece0ebdfeadee9dde8dce7dbe6dae5d9e4e3d8cc01d703d6e2d5e1d4e0d3dfd2ded1ddd0dccfdbcedacdd9d8ccbf01cb03cad7c9d6c8d5c7d4c6d3c5d2c4d1c3d0c2cfc1cec0cdccbfb101be03bdcbbccabbc9bac8b9c7b8c6b7c5b6c4b5c3b4c2b3c1b2c0bfb1a3beafbdaebcadbbacbaabb9aab8a9b7a8b6a7b5a6b4a5b3a4b2b1a39501a201b0afa0ae9fad9eac9dab9caa9ba99aa899a798a697a596a4a39586019401930392a2a1a0909f8f9e8e9d8d9c8c9b8b9a8a99899888978796958676018501840383948293819291907f8f7e8e7d8d7c8c7b8b7a8a798978887787867665017501740373857284718370826f81807f6d7e6c7d6b7c6a7b697a6879677866777665557563746273617260715f705e6f6e6d5c6c5b6b5a6a596958685767566665554501540153016463516250614f604e5f4d5e5d5c4b5b4a5a49594858475746565545350143034254415352513f503e4f3d4e3c4d4c4b3a4a3949384837473646453527013401444332423141403f2f3e2e3d2d3c3b3a2b392a382937283635271c3433322431302f222e212d2c2b1f2a1e291d28271c1426252423221821201f161e151d1c140e011b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x1e003dfecdeebddeadce9dbe8dae7d9e6d8e5d7e4d6e3d5e2e1d4c601d303d2e0d1dfd0decfddcedccddbccdacbd9cad8c9d7c8d6c7d5d4c6b703c4d3c3d2c2d1c1d0c0cfbfcebecdbdccbccbbbcabac9b9c8b8c7c6b7a901c5c4b5c3b4c2b3c1b2c0b1bfb0beafbdaebcadbbacbaabb9aab8b7a99a01a801a703b6b5a5b4a4b3a3b2a2b1a1b0a0af9fae9ead9dac9cab9baaa99a8a019901980397a896a7a6a594a493a392a291a190a08f9f8e9e8d9d8c9c8b9b9a8a790189018803879986988597849695948293819280917f907e8f7d8e7c8d7b8c7a8b8a796701770376897588748773867285718483826f816e806d7f6c7e6b7d6a7c697b687a796757017877657664756374627361726071706f5e6e5d6d5c6c5b6b5a6a596958686757460156015501540366655264516350624f614e605f5e4c5d4b5c4a5b495a4859475857463603445643554254535240513f503e4f3d4e4d4c3b4b3a4a39493848374746362701340145443243314241402f3f2e3e2d3d3c3b2b3a2a392938283736271c01353433322431302f222e212d2c2b1f2a1e291d28271c1426252423221821201f161e151d1c140e011b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x1db03dae9d9e8d8e7d7e6d6e5d5e4d4e3d3e2d2e1d1e0d0dfcfdecedddccdbedbcbdacad9c9d8c8d7c7d6c6d5c5d4c4d3c3d2c2d1c1d0c0cfbfcecdbeaf01bd01cccbbbcabac9b9c8b8c7b7c6b6c5b5c4b4c3b3c2b2c1b1c0b0bfbeaf9f01ae01ad03acbdbcbbaabaa9b9a8b8a7b7a6b6a5b5a4b4a3b3a2b2a1b1a0b0af9f8e019e019d039cae9bad9aacabaa98a997a896a795a694a593a492a391a290a18fa09f8e7c018d018c038b9e8a9d899c889b879a99988597849683958294819380927f917e907d8f8e7c6a037a8d798c788b778a76897588748786857284718370826f816e806d7f6c7e6b7d7c6a590169017b7a677966786577647663756274737260715f705e6f5d6e5c6d5b6c5a6b6a5947015801570156035569686753665265516450634f6261604d5f4c5e4b5d4a5c495b485a594737584557445643555453415240513f503e4f4e4d3c4c3b4b3a4a39493848473728013501464533443243424130402f3f2e3e3d3c2c3b2b3a2a39293837281c013635343324323130222f212e2d2c1f2b1e2a1d29281c14012726252423221821201f161e151d1c140e031b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x1e3e2d2e1d1e0d0dfcfdeceddcddcccdbcbdacad9c9d8c8d7c7d6c6d5d4c5b501c401c303d3d2c1d1c0d0bfcfbecebdcdbcccbbcbbacab9c9b8c8b7c7b6c6c5b5a401b401b303b2c4b1c3c2c1afc0aebfadbeacbdabbcaabba9baa8b9a7b8a6b7a5b6b5a49201a301a203a1b4a0b39fb29eb1b0af9cae9bad9aac99ab98aa97a996a895a794a693a5a4927f01910190038fa38ea28da18ca08b9f8a9e9d9c889b879a8699859884978396829581948093927f6d917d907c8f7b8e7a8d798c788b778a89887587748673857284718370826f816e807f6d5b016c016b017e7d697c687b677a66796578647776756274617360725f715e705d6f5c6e6d5b480159015803576c566b6a695468536752665165506463624e614d604c5f4b5e4a5d495c5b4838015a5946584557445655544253415240513f504f4e3d4d3c4c3b4b3a4a39494838290136034746344533444342314130402f3f3e3d2d3c2c3b2b3a2a3938291d0137363534253332312330222f2e2d202c1f2b1e2a291d140128272625242318222120161f151e1d140e1c1b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x1ca01c903c8dad9d8c6d7c5d6c4d5c3d4c2d3c1d2c0d1bfd0becfbdcebccdbbcccbbaa801b901b803b7cab6c9b5c8c7c6b3c5b2c4b1c3b0c2afc1aec0adbfacbeabbdaabca9bbbaa89501a701a603a5b9a4b8a3b7a2b6a1b5b4b39fb29eb19db09caf9bae9aad99ac98ab97aa96a9a8958101930392a791a690a58fa48ea38da28ca1a09f8a9e899d889c879b869a859984988397829695816f0194937f927e917d907c8f7b8e7a8d798c8b8a77897688758774867385728471837082816f5c016e016d016c03807f6a7e697d687c677b667a6579787763766275617460735f725e715d706f5c49015a03596e586d576c6b6a5569546853675266516564634f624e614d604c5f4b5e4a5d5c49380148015b5a46594558445756554254415340523f51504f3d4e3c4d3b4c3a4b394a4938290336484746344533444342314130402f3f3e3d2d3c2c3b2b3a2a3938291d0137363534253332312330222f2e2d202c1f2b1e2a291d140128272625242318222120161f151e1d140e1c1b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x1be01bd03bcd0bbcfbaceb9cdcccbb7cab6c9b5c8b4c7b3c6b2c5b1c4b0c3afc2aec1adc0bfac9801ab01aa03a9bea8bda7bca6bba5baa4b9b8b7a2b6a1b5a0b49fb39eb29db19cb09baf9aae99adac98840396ab95aa94a993a892a791a690a58fa4a3a28da18ca08b9f8a9e899d889c879b869a85999884710183019796819580947f937e927d917c907b8f8e8d798c788b778a7689758874877386728584715d0170016f016e036d8382816b806a7f697e687d677c667b7a79647863776276617560745f735e72715d4a035b705a6f596e586d6c6b566a5569546853675266656450634f624e614d604c5f4b5e5d4a3801490148015c5b465a4559445857564255415440533f5251503d4f3c4e3b4d3a4c394b4a38294936484746344533444342314130402f3f3e3d2d3c2c3b2b3a2a3938291d0137363534253332312330222f2e2d202c1f2b1e2a291d140128272625242318222120161f151e1d140e1c1b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x1af01ae03adc3acc2abc1aac0a9bfa8bea7bdbcbba5baa4b9a3b8a2b7a1b6a0b59fb49eb39db29cb1b09b87af99ae98ad97ac96ab95aa94a993a892a7a6a590a48fa38ea28da18ca08b9f8a9e899d889c9b877301860185019a9983988297819680957f947e937d9291907b8f7a8e798d788c778b768a7589748887735e017201710170036f866e8584836c826b816a80697f687e677d7c7b657a647963786277617660755f74735e4b725c715b705a6f596e6d6c576b566a5569546853676665516450634f624e614d604c5f5e4b3801490148015d5c465b455a445958574256415540543f5352513d503c4f3b4e3a4d394c4b3829014a4936484746344533444342314130402f3f3e3d2d3c2c3b2b3a2a3938291d0337363534253332312330222f2e2d202c1f2b1e2a291d140128272625242318222120161f151e1d140e1c1b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x1b3b29cb19bb09aaf99ae98ad97ac96ab95aaa9a893a792a691a590a48fa38ea28da18ca08b9f9e8a75018901880187039d9c859b849a83998298819780967f9594937d927c917b907a8f798e788d778c768b8a755f0173017203718970886f8786856d846c836b826a816980687f7e7d667c657b647a6379627861776076755f4c0174735d725c715b705a6f6e6d586c576b566a5569546867665265516450634f624e614d605f4c39014a0149035e5d475c465b455a5958435742564155405453523e513d503c4f3b4e3a4d4c3929014b4a36494847344633454443314230412f403f3e2d3d2c3c2b3b2a3a39291d3837363534253332312330222f2e2d202c1f2b1e2a291d140128272625242318222120161f151e1d140e1c1b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x18b018a01890388a09f9e869d859c849b839a82998198809796957e947d937c927b917a90798f788e778d8c7660017403738b728a7189708887866e856d846c836b826a8169807f7e677d667c657b647a63796278617776604c015f0175745d735c725b715a706f6e586d576c566b556a546968675266516550644f634e624d61604c39014a03495f5e5d475c465b455a5958435742564155405453523e513d503c4f3b4e3a4d4c3929014b4a36494847344633454443314230412f403f3e2d3d2c3c2b3b2a3a39291d3837363534253332312330222f2e2d202c1f2b1e2a291d140128272625242318222120161f151e1d140e1c1b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x3758d748c738b728a718988876f866e856d846c836b826a81807f687e677d667c657b647a6379627877614c0160015f0176755d745c735b725a71706f586e576d566c556b546a69685267516650654f644e634d62614c39034a60495f5e5d475c465b455a5958435742564155405453523e513d503c4f3b4e3a4d4c3929014b4a36494847344633454443314230412f403f3e2d3d2c3c2b3b2a3a39291d3837363534253332312330222f2e2d202c1f2b1e2a291d140128272625242318222120161f151e1d140e1c1b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x1610160015f0177765d755c745b735a727170586f576e566d556c546b6a695268516750664f654e644d63624c39614a60495f5e5d475c465b455a5958435742564155405453523e513d503c4f3b4e3a4d4c3929014b4a36494847344633454443314230412f403f3e2d3d2c3c2b3b2a3a39291d3837363534253332312330222f2e2d202c1f2b1e2a291d140128272625242318222120161f151e1d140e1c1b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x162614a60495f5e5d475c465b455a5958435742564155405453523e513d503c4f3b4e3a4d4c3929034b4a36494847344633454443314230412f403f3e2d3d2c3c2b3b2a3a39291d3837363534253332312330222f2e2d202c1f2b1e2a291d140128272625242318222120161f151e1d140e1c1b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x4c4b4a36494847344633454443314230412f403f3e2d3d2c3c2b3b2a3a39291d3837363534253332312330222f2e2d202c1f2b1e2a291d140128272625242318222120161f151e1d140e1c1b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x3837363534253332312330222f2e2d202c1f2b1e2a291d140128272625242318222120161f151e1d140e1c1b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x328272625242318222120161f151e1d140e1c1b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x1c1b1a191817160f15140e0a131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0x131211100f0e0a070d0c0b0a07040209080704020000000000000000,
  0xd0c0b0a07040209080704020000000000000000,
  0x209080704020000000000000000
]

private def blockRoots : List ℕ := [
  394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500, 394500
]

private def width (h : ℕ) : ℕ := 64 * 2 ^ h

private def digit (code atIndex : ℕ) : ℕ := code / 256 ^ atIndex % 256

private def roots (h : ℕ) : ℕ × ℕ × ℕ :=
  let r := blockRoots[h]?.getD 0
  (digit r 0, digit r 1, digit r 2)

private def word (a : ℕ) : ℕ :=
  if a == 0 then 0 else if a == 1 then 2 ^ 64 - 1
  else if a == 2 then 1 else if a == 3 then 2 ^ 64 - 3
  else ((packedRows[0]?.getD 0) >>> (64 * a)) &&& (2 ^ 64 - 1)

private def side (h a : ℕ) (high : Bool) : ℕ :=
  if a ≤ 1 then a
  else if a == 2 then if high then 0 else 2
  else if a == 3 then if high then 1 else 3
  else digit ((packedRows[h+1]?.getD 0) >>> (16 * a)) (if high then 1 else 0)

private def inBlock : ℕ → ℕ → ℕ → Bool
  | 0, a, x => (word a).testBit x
  | h + 1, a, x =>
    if x < width h then inBlock h (side h a false) x
    else inBlock h (side h a true) (x - width h)

private def wordCover (a b c : ℕ) (strict high : Bool) : Bool :=
  (List.range 64).all fun i =>
    if a.testBit i then
      let choices := if strict then b % 2 ^ i else b
      let shifted := ((choices <<< i) >>> (if high then 64 else 0)) % 2 ^ 64
      (shifted &&& c) == shifted
    else true

private def rawKey (a b c : ℕ) (strict high : Bool) : ℕ :=
  a + 256 * b + 65536 * c + (if strict then 16777216 else 0) +
    (if high then 33554432 else 0)

private def key (a b c : ℕ) (strict high : Bool) : ℕ :=
  if !strict && a > b then rawKey b a c strict high else rawKey a b c strict high

private def strictFlag (k : ℕ) : Bool := k / 16777216 % 2 == 1

private def carryFlag (k : ℕ) : Bool := k / 33554432 % 2 == 1

private def shortCircuit (a b c : ℕ) (strict high : Bool) : Bool :=
  a == 0 || b == 0 || c == 1 || (high && (a == 2 || b == 2)) ||
    (strict && a == 2) ||
    (!high && !strict && ((a == 2 && b == c) || (b == 2 && a == c)))

private def atKey (f : ℕ → Bool) (k : ℕ) : Bool :=
  match k with
  | 0 => f 0 && true
  | k + 1 => f (k + 1) && true

/-- Subdivision of the sum of two binary blocks, retaining the indicated carry. -/
private def verifyBase (k : ℕ) : Bool :=
  let a := digit k 0
  let b := digit k 1
  let c := digit k 2
  let strict := strictFlag k
  let high := carryFlag k
  wordCover (word a) (word b) (word c) strict high

private def verifyNext (h : ℕ) (ih : ℕ → Bool) (k : ℕ) : Bool :=
  let a := digit k 0
  let b := digit k 1
  let c := digit k 2
  let strict := strictFlag k
  let high := carryFlag k
  if shortCircuit a b c strict high then true
  else
    let a₀ := side h a false
    let a₁ := side h a true
    let b₀ := side h b false
    let b₁ := side h b true
    let c₀ := side h c false
    let c₁ := side h c true
    let check a b c s t := atKey ih (key a b c s t)
    if high then
      check a₁ b₁ c₀ strict false && check a₁ b₀ c₀ false true &&
        (strict || check a₀ b₁ c₀ false true) && check a₁ b₁ c₁ strict true
    else
      check a₀ b₀ c₀ strict false && check a₀ b₀ c₁ strict true &&
        check a₁ b₀ c₁ false false && (strict || check a₀ b₁ c₁ false false)

private def nextKeys (h k : ℕ) : List ℕ :=
  let a := digit k 0
  let b := digit k 1
  let c := digit k 2
  let strict := strictFlag k
  let high := carryFlag k
  if shortCircuit a b c strict high then []
  else
    let a₀ := side h a false
    let a₁ := side h a true
    let b₀ := side h b false
    let b₁ := side h b true
    let c₀ := side h c false
    let c₁ := side h c true
    if high then
      [key a₁ b₁ c₀ strict false, key a₁ b₀ c₀ false true] ++
        (if strict then [] else [key a₀ b₁ c₀ false true]) ++ [key a₁ b₁ c₁ strict true]
    else
      [key a₀ b₀ c₀ strict false, key a₀ b₀ c₁ strict true, key a₁ b₀ c₁ false false] ++
        (if strict then [] else [key a₀ b₁ c₁ false false])

private def checkStep (h : ℕ) (f : ℕ → Bool) : Bool :=
  let a := (roots h).1
  let b := (roots h).2.1
  let c := (roots h).2.2
  let a' := (roots (h+1)).1
  let b' := (roots (h+1)).2.1
  let c' := (roots (h+1)).2.2
  let p := side h a' true
  let q := side h b' false
  let r := side h b' true
  let s := side h c' false
  side h a' false == 2 && side h c' true == 2 &&
    atKey f (key a a p false false) &&
    atKey f (key a a q false true) &&
    atKey f (key a b q true false) &&
    atKey f (key b b r false false) &&
    atKey f (key a b r true true) &&
    atKey f (key b b s false true) &&
    atKey f (key b c s true false)

private def checkFinal (h : ℕ) (f : ℕ → Bool) : Bool :=
  let b := (roots h).2.1
  let c := (roots h).2.2
  atKey f (key c c 3 false false) &&
    atKey f (key b c 3 true true)

private theorem width_succ (h : ℕ) : width (h+1) = 2 * width h := by
  simp only [width, pow_succ]
  omega

private theorem width_pos (h : ℕ) : 0 < width h := by unfold width; positivity

private theorem digit_lt (k d : ℕ) : digit k d < 256 :=
  Nat.mod_lt _ (by decide)

private theorem side_lt (h a : ℕ) (hi : Bool) : side h a hi < 256 := by
  unfold side
  split
  · omega
  · split
    · split <;> decide
    · split
      · split <;> decide
      · exact digit_lt _ _

private theorem block_empty (h x : ℕ) : inBlock h 0 x = false := by
  induction h generalizing x with
  | zero => simp [inBlock, word]
  | succ h ih => by_cases H : x < width h <;> simp [inBlock, side, H, ih]

private theorem block_full (h x : ℕ) (hx : x < width h) : inBlock h 1 x = true := by
  induction h generalizing x with
  | zero =>
    change (2 ^ 64 - 1 : ℕ).testBit x = true
    simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using (show x < 64 from hx)
  | succ h ih =>
    rw [width_succ] at hx
    by_cases H : x < width h
    · simpa [inBlock, side, H] using ih x H
    · simpa [inBlock, side, H] using ih (x-width h) (by omega)

private theorem block_point (h x : ℕ) : inBlock h 2 x = true ↔ x = 0 := by
  induction h generalizing x with
  | zero =>
    change (2 ^ 0 : ℕ).testBit x = true ↔ x = 0
    rw [Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
  | succ h ih =>
    by_cases H : x < width h
    · simpa [inBlock, side, H] using ih x
    · have hn : x ≠ 0 := by have := width_pos h; omega
      simp [inBlock, side, H, block_empty, hn]

private theorem block_missing (h : ℕ) : inBlock h 3 1 = false := by
  induction h with
  | zero => decide
  | succ h ih =>
    have H : 1 < width h := by
      unfold width
      have : 0 < (2 : ℕ) ^ h := by positivity
      omega
    simpa [inBlock, side, H] using ih

private def Covers (h a b c : ℕ) (strict high : Bool) : Prop :=
  ∀ x y z : ℕ, x < width h → y < width h → z < width h →
    inBlock h a x = true → inBlock h b y = true →
    (strict = true → y < x) → x + y = z + (if high then width h else 0) →
    inBlock h c z = true

private theorem wordCover_sound {a b c : ℕ} {strict high : Bool}
    (h : wordCover (word a) (word b) (word c) strict high = true) :
    Covers 0 a b c strict high := by
  intro x y z hx hy hz ha hb hlt hsum
  have hx' : x < 64 := hx
  have hz' : z < 64 := hz
  have he := List.all_eq_true.mp h x (List.mem_range.mpr hx')
  change (word a).testBit x = true at ha
  change (word b).testBit y = true at hb
  let d := if high then 64 else 0
  let choices := if strict then word b % 2 ^ x else word b
  let shifted := ((choices <<< x) >>> d) % 2 ^ 64
  have he' : shifted &&& word c = shifted := by
    exact beq_iff_eq.mp (by simpa only [if_pos ha] using he)
  have hsum' : x + y = z + d := hsum
  have ht : shifted.testBit z = true := by
    simp only [shifted, Nat.testBit_mod_two_pow, hz', decide_true, Bool.true_and,
      Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    have hh : x ≤ d + z := by omega
    have heq : d + z - x = y := by omega
    simp only [hh, decide_true, Bool.true_and, heq]
    cases H : strict
    · simpa only [choices, H, if_false, Bool.false_eq_true] using hb
    · simp [choices, H, hlt H, hb]
  have H := congrArg (fun k : ℕ => k.testBit z) he'
  change (word c).testBit z = true
  simpa only [Nat.testBit_and, ht, Bool.true_and] using H

private theorem atKey_eq (f : ℕ → Bool) (k : ℕ) : atKey f k = f k := by
  cases k <;> simp [atKey]

private theorem verifyNext_eq_all (h k : ℕ) (f : ℕ → Bool) :
    verifyNext h f k = (nextKeys h k).all f := by
  by_cases hs : shortCircuit (digit k 0) (digit k 1) (digit k 2) (strictFlag k) (carryFlag k) = true
  · simp [verifyNext, nextKeys, hs]
  · cases ht : carryFlag k <;> cases hp : strictFlag k <;>
      simp only [ht, hp] at hs <;>
      simp [verifyNext, nextKeys, ht, hp, hs, atKey_eq, Bool.and_assoc]

private theorem rawKey_unpack {a b c : ℕ} (ha : a < 256) (hb : b < 256) (hc : c < 256)
    (s t : Bool) :
    let k := rawKey a b c s t
    digit k 0 = a ∧ digit k 1 = b ∧ digit k 2 = c ∧ strictFlag k = s ∧
      carryFlag k = t := by
  cases s <;> cases t <;>
    simp [rawKey, digit, strictFlag, carryFlag, pow_succ, Bool.false_eq_true, Bool.true_eq_false] <;>
    omega

private def DecodedCover (h k : ℕ) : Prop :=
  Covers h (digit k 0) (digit k 1) (digit k 2) (strictFlag k) (carryFlag k)

private theorem unpack_cover {h a b c : ℕ} {s t : Bool} {f : ℕ → Bool}
    (ih : ∀ k, f k = true → DecodedCover h k)
    (ha : a < 256) (hb : b < 256) (hc : c < 256)
    (H : atKey f (key a b c s t) = true) : Covers h a b c s t := by
  rw [atKey_eq] at H
  unfold key at H
  split at H
  · case isTrue hh =>
    have hh' : s = false := by
      simp only [Bool.and_eq_true] at hh
      simpa using hh.1
    obtain ⟨e₀,e₁,e₂,e₃,e₄⟩ := rawKey_unpack hb ha hc s t
    have C := ih _ H
    simp only [DecodedCover, e₀,e₁,e₂,e₃,e₄] at C
    intro x y z hx hy hz hax hby _ hsum
    apply C y x z hy hx hz hby hax
    · simp [hh']
    · rwa [Nat.add_comm]
  · have C := ih _ H
    obtain ⟨e₀,e₁,e₂,e₃,e₄⟩ := rawKey_unpack ha hb hc s t
    simpa only [DecodedCover, e₀,e₁,e₂,e₃,e₄] using C

private theorem shortcut_sound {h a b c : ℕ} {s t : Bool}
    (H : shortCircuit a b c s t = true) : Covers h a b c s t := by
  intro x y z hx hy hz hax hby hcmp hsum
  simp only [shortCircuit, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at H
  rcases H with (((((rfl | rfl) | rfl) | ⟨rfl, rfl | rfl⟩) | ⟨hs,rfl⟩) |
    ⟨⟨ht, _⟩, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
  · simp [block_empty] at hax
  · simp [block_empty] at hby
  · exact block_full h z hz
  · have := (block_point h x).mp hax
    simp at hsum
    omega
  · have := (block_point h y).mp hby
    simp at hsum
    omega
  · have := (block_point h x).mp hax
    have := hcmp hs
    omega
  · have := (block_point h x).mp hax
    have ht' : t = false := by simpa using ht
    have : y = z := by simpa [*] using hsum
    simpa [← this] using hby
  · have := (block_point h y).mp hby
    have ht' : t = false := by simpa using ht
    have : x = z := by simpa [*] using hsum
    simpa [← this] using hax

private theorem split_low {h a b c : ℕ} {s : Bool}
    (c₀ : Covers h (side h a false) (side h b false) (side h c false) s false)
    (c₁ : Covers h (side h a false) (side h b false) (side h c true) s true)
    (c₂ : Covers h (side h a true) (side h b false) (side h c true) false false)
    (c₃ : s = false → Covers h (side h a false) (side h b true) (side h c true) false false) :
    Covers (h+1) a b c s false := by
  intro x y z hx hy hz hax hby hcmp hsum
  simp only [Bool.false_eq_true, if_false, Nat.add_zero] at hsum
  rw [width_succ] at hx hy hz
  by_cases X : x < width h <;> by_cases Y : y < width h <;>
    by_cases Z : z < width h <;>
    simp only [inBlock, X, Y, Z, if_true, if_false] at hax hby ⊢
  · exact c₀ x y z X Y Z hax hby hcmp (by simpa using hsum)
  · exact c₁ x y (z-width h) X Y (by omega) hax hby hcmp (by simp; omega)
  · omega
  · have hs : s = false := by cases s <;> simp_all <;> omega
    exact c₃ hs x (y-width h) (z-width h) X (by omega) (by omega) hax hby
      (by simp) (by simp; omega)
  · omega
  · exact c₂ (x-width h) y (z-width h) (by omega) Y (by omega) hax hby
      (by simp) (by simp; omega)
  · omega
  · omega

private theorem split_high {h a b c : ℕ} {s : Bool}
    (c₀ : Covers h (side h a true) (side h b true) (side h c false) s false)
    (c₁ : Covers h (side h a true) (side h b false) (side h c false) false true)
    (c₂ : s = false → Covers h (side h a false) (side h b true) (side h c false) false true)
    (c₃ : Covers h (side h a true) (side h b true) (side h c true) s true) :
    Covers (h+1) a b c s true := by
  intro x y z hx hy hz hax hby hcmp hsum
  simp only [if_true, width_succ] at hsum
  rw [width_succ] at hx hy hz
  by_cases X : x < width h <;> by_cases Y : y < width h <;>
    by_cases Z : z < width h <;>
    simp only [inBlock, X, Y, Z, if_true, if_false] at hax hby ⊢
  · omega
  · omega
  · have hs : s = false := by cases s <;> simp_all <;> omega
    exact c₂ hs x (y-width h) z X (by omega) Z hax hby (by simp) (by simp; omega)
  · omega
  · exact c₁ (x-width h) y z (by omega) Y Z hax hby (by simp) (by simp; omega)
  · omega
  · exact c₀ (x-width h) (y-width h) z (by omega) (by omega) Z hax hby
      (fun hs => by have := hcmp hs; omega) (by simp; omega)
  · exact c₃ (x-width h) (y-width h) (z-width h) (by omega) (by omega) (by omega)
      hax hby (fun hs => by have := hcmp hs; omega) (by simp; omega)

private theorem verifyBase_sound {k : ℕ} (H : verifyBase k = true) :
    DecodedCover 0 k := wordCover_sound H

private theorem verifyNext_sound (h k : ℕ) {f : ℕ → Bool}
    (ih : ∀ k, f k = true → DecodedCover h k)
    (H : verifyNext h f k = true) : DecodedCover (h+1) k := by
  let a := digit k 0
  let b := digit k 1
  let c := digit k 2
  let s := strictFlag k
  let t := carryFlag k
  change Covers (h+1) a b c s t
  have step {a b c : ℕ} {s t : Bool} {A B C : Bool}
      (H : atKey f (key (side h a A) (side h b B) (side h c C) s t) = true) :
      Covers h (side h a A) (side h b B) (side h c C) s t :=
    unpack_cover ih (side_lt ..) (side_lt ..) (side_lt ..) H
  by_cases S : shortCircuit a b c s t = true
  · exact shortcut_sound S
  · cases T : t
    · have HH := H
      have S' := S
      rw [T] at S'
      simp only [verifyNext, ← show a = digit k 0 from rfl, ← show b = digit k 1 from rfl,
        ← show c = digit k 2 from rfl, ← show s = strictFlag k from rfl,
        ← show t = carryFlag k from rfl, T, S', if_false, Bool.false_eq_true,
        Bool.and_eq_true, Bool.or_eq_true, Bool.true_eq_false, Bool.false_eq_true] at HH
      rcases HH with ⟨⟨⟨p,q⟩,r⟩,u⟩
      exact split_low (step p) (step q) (step r)
        (fun hs => step (u.resolve_left (by simp [hs])))
    · have HH := H
      have S' := S
      rw [T] at S'
      simp only [verifyNext, ← show a = digit k 0 from rfl, ← show b = digit k 1 from rfl,
        ← show c = digit k 2 from rfl, ← show s = strictFlag k from rfl,
        ← show t = carryFlag k from rfl, T, S', if_false, if_true,
        Bool.and_eq_true, Bool.or_eq_true, Bool.true_eq_false, Bool.false_eq_true] at HH
      rcases HH with ⟨⟨⟨p,q⟩,r⟩,u⟩
      exact split_high (step p) (step q)
        (fun hs => step (r.resolve_left (by simp [hs]))) (step u)

private def smallMask (n : ℕ) : ℕ :=
  ([0x0, 0x3f, 0x7fd, 0x1fffd1, 0x1fffffdd101, 0x1fffffffffdd1d1010001, 0x1fffffffffffffffdfdd1d101d101000100000001][n]?).getD 0

private def smallStep (n : ℕ) : Bool :=
  let D := 2 ^ n
  let A := smallMask n
  let B := smallMask (n+1)
  B.testBit 0 && (List.range (5 * D / 2 + 1)).all (fun i =>
    if A.testBit i then
      let sums := ((((A % 2 ^ (i+D)) >>> i) <<< (2*i+D)) % 2 ^ (5*D+1))
      (sums &&& B) == sums
    else true)

private theorem smallSteps (n : ℕ) (hn : 1 ≤ n) (hn' : n < 6) : smallStep n = true := by
  interval_cases n <;> decide +kernel

private theorem smallGrid (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 6) :
    ∀ k : ℕ, 2*k ≤ 5*2^n → TreeValue (tick n k) → (smallMask n).testBit k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro k hk ht
    by_cases hn₁ : n = 0
    · subst n
      have hk' : k ≤ 5 := by norm_num at hk; omega
      interval_cases k <;> decide
    have hcheck := smallSteps n (by omega) (by omega)
    simp only [smallStep, Bool.and_eq_true] at hcheck
    by_cases hz : k = 0
    · simpa [hz] using hcheck.1
    obtain ⟨i,j,hij,hj,hk',hi,hj'⟩ := grid_parents n k (by omega) hz ht
    let D := (2 : ℕ)^n
    have hk₁ : k ≤ 5*D := by simp only [pow_succ] at hk; dsimp [D]; omega
    have hk₂ : k = i+j+D := hk'
    have hiD : i < 5*D/2+1 := by omega
    have hi₁ := ih (by omega) (by omega) i (by omega) hi
    have hj₁ := ih (by omega) (by omega) j (by omega) hj'
    have HH := List.all_eq_true.mp hcheck.2 i (List.mem_range.mpr hiD)
    let B := smallMask (n+1)
    let sums := ((((smallMask n % 2 ^ (i+D)) >>> i) <<< (2*i+D)) % 2 ^ (5*D+1))
    have HH' : sums &&& B = sums := beq_iff_eq.mp (by simpa only [if_pos hi₁] using HH)
    have hs : sums.testBit k = true := by
      have hy : i + (k - (2*i+D)) = j := by omega
      have hg₁ : k < 5*D+1 := by omega
      have hg₂ : 2*i+D ≤ k := by omega
      have hg₃ : j < i+D := hj
      simp only [sums, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
        hg₁, hg₂, hy, hg₃, decide_true, Bool.true_and, hj₁]
    have E := congrArg (fun m : ℕ => m.testBit k) HH'
    simpa only [Nat.testBit_and, hs, Bool.true_and] using E

private def gridBits (h k : ℕ) : Bool :=
  let D := width h
  let r := roots h
  if k < D then inBlock h r.1 k
  else if k < 2*D then inBlock h r.2.1 (k-D)
  else inBlock h r.2.2 (k-2*D)

private theorem base_bridge :
    ∀ k : Fin 161, (smallMask 6).testBit k = true → gridBits 0 k = true := by
  decide +kernel

private theorem width_pow (h : ℕ) : width h = (2 : ℕ)^(h+6) := by
  rw [width, pow_add]
  norm_num
  omega

private theorem root_zero (h : ℕ) {f : ℕ → Bool} (hc : checkStep h f = true) :
    side h (roots (h+1)).1 false = 2 := by
  simp only [checkStep, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.1.1.1.1.1.1.1.1

private theorem root_end (h : ℕ) {f : ℕ → Bool} (hc : checkStep h f = true) :
    side h (roots (h+1)).2.2 true = 2 := by
  simp only [checkStep, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.1.1.1.1.1.1.1.2

private def StepValid (h : ℕ) : Prop :=
  ∃ f : ℕ → Bool, (∀ k, f k = true → DecodedCover h k) ∧ checkStep h f = true

private def FinalValid (h : ℕ) : Prop :=
  ∃ f : ℕ → Bool, (∀ k, f k = true → DecodedCover h k) ∧ checkFinal h f = true

private theorem step_grid (h : ℕ) (valid : StepValid h)
    (ih : ∀ k, 2*k ≤ 5*width h → TreeValue (tick (h+6) k) → gridBits h k = true) :
    ∀ k, k ≤ 5*width h → TreeValue (tick (h+7) k) → gridBits (h+1) k = true := by
  obtain ⟨f, V, hc⟩ := valid
  let D := width h
  let a := (roots h).1
  let b := (roots h).2.1
  let c := (roots h).2.2
  let a' := (roots (h+1)).1
  let b' := (roots (h+1)).2.1
  let c' := (roots (h+1)).2.2
  have hD : 0 < D := width_pos h
  have dz : side h a' false = 2 := root_zero h hc
  have de : side h c' true = 2 := root_end h hc
  have hh := hc
  simp only [checkStep, Bool.and_eq_true] at hh
  have bounds : (roots h).1 < 256 ∧ (roots h).2.1 < 256 ∧ (roots h).2.2 < 256 :=
    ⟨digit_lt .., digit_lt .., digit_lt ..⟩
  obtain ⟨ab,bb,cb⟩ := bounds
  obtain ⟨⟨⟨⟨⟨⟨⟨_,H1⟩,H2⟩,H3⟩,H4⟩,H5⟩,H6⟩,H7⟩ := hh
  have C1 := unpack_cover V ab ab (side_lt h a' true) H1
  have C2 := unpack_cover V ab ab (side_lt h b' false) H2
  have C3 := unpack_cover V ab bb (side_lt h b' false) H3
  have C4 := unpack_cover V bb bb (side_lt h b' true) H4
  have C5 := unpack_cover V ab bb (side_lt h b' true) H5
  have C6 := unpack_cover V bb bb (side_lt h c' false) H6
  have C7 := unpack_cover V bb cb (side_lt h c' false) H7
  intro k hk ht
  change k ≤ 5*D at hk
  have out1 (z : ℕ) (hz : z < D) (e : k = D+z)
      (H : inBlock h (side h a' true) z = true) : gridBits (h+1) k = true := by
    unfold gridBits
    rw [width_succ]
    simp [← show D = width h from rfl, show k < 2*D by omega, inBlock,
      show ¬ k < D by omega, show k-D=z by omega, H, a']
  have out2 (z : ℕ) (hz : z < D) (e : k = 2*D+z)
      (H : inBlock h (side h b' false) z = true) : gridBits (h+1) k = true := by
    unfold gridBits
    rw [width_succ]
    simp [← show D = width h from rfl, show ¬ k < 2*D by omega, show k < 2*(2*D) by omega,
      inBlock, show k-2*D=z by omega, hz, H, b']
  have out3 (z : ℕ) (hz : z < D) (e : k = 3*D+z)
      (H : inBlock h (side h b' true) z = true) : gridBits (h+1) k = true := by
    unfold gridBits
    rw [width_succ]
    simp [← show D = width h from rfl, show ¬ k < 2*D by omega, show k < 2*(2*D) by omega,
      inBlock, show ¬ k-2*D<D by omega, show k-2*D-D=z by omega, H, b']
  have out4 (z : ℕ) (hz : z < D) (e : k = 4*D+z)
      (H : inBlock h (side h c' false) z = true) : gridBits (h+1) k = true := by
    unfold gridBits
    rw [width_succ]
    simp [← show D = width h from rfl, show ¬ k < 2*D by omega, show ¬ k < 2*(2*D) by omega,
      inBlock, show k-2*(2*D)=z by omega, hz, H, c']
  by_cases hz : k = 0
  · unfold gridBits
    rw [width_succ]
    simp only [hz, width_pos, show 0 < 2 * width h by have := width_pos h; omega,
      if_true, inBlock]
    change inBlock h (side h a' false) 0 = true
    rw [dz]
    exact (block_point h 0).mpr rfl
  by_cases he : k = 5*D
  · unfold gridBits
    rw [width_succ]
    simp [← show D = width h from rfl, show ¬ k < 2*D by omega, show ¬ k < 2*(2*D) by omega,
      inBlock, show ¬ k-2*(2*D)<D by omega, show k-2*(2*D)-D=0 by omega]
    change inBlock h (side h c' true) 0 = true
    rw [de]
    exact (block_point h 0).mpr rfl
  obtain ⟨i,j,hij,hj,hk',hi,hj'⟩ := grid_parents (h+6) k (by omega) hz ht
  rw [← width_pow h] at hj hk'
  change j < i+D at hj
  change k = i+j+D at hk'
  have I := ih i (by omega) hi
  have J := ih j (by omega) hj'
  unfold gridBits at I J
  change (if i < D then inBlock h a i
    else if i < 2*D then inBlock h b (i-D) else inBlock h c (i-2*D)) = true at I
  change (if j < D then inBlock h a j
    else if j < 2*D then inBlock h b (j-D) else inBlock h c (j-2*D)) = true at J
  by_cases i₀ : i < D
  · rw [if_pos i₀] at I
    by_cases j₀ : j < D
    · rw [if_pos j₀] at J
      by_cases hz₁ : i+j < D
      · exact out1 (i+j) hz₁ (by omega) (C1 i j (i+j) i₀ j₀ hz₁ I J (by simp) (by simp))
      · exact out2 (i+j-D) (by omega) (by omega)
          (C2 i j (i+j-D) i₀ j₀ (by omega) I J (by simp) (by simp; omega))
    · rw [if_neg j₀, if_pos (show j < 2*D by omega)] at J
      by_cases hz₁ : i+(j-D) < D
      · exact out2 (i+(j-D)) hz₁ (by omega)
          (C3 i (j-D) (i+(j-D)) i₀ (by omega) hz₁ I J (by intro; omega) (by simp))
      · exact out3 (i+(j-D)-D) (by omega) (by omega)
          (C5 i (j-D) (i+(j-D)-D) i₀ (by omega) (by omega) I J (by intro; omega)
            (by simp; omega))
  · rw [if_neg i₀] at I
    rw [if_neg (show ¬ j < D by omega)] at J
    by_cases i₁ : i < 2*D
    · rw [if_pos i₁] at I
      by_cases j₁ : j < 2*D
      · rw [if_pos j₁] at J
        by_cases hz₁ : (i-D)+(j-D) < D
        · exact out3 ((i-D)+(j-D)) hz₁ (by omega)
            (C4 (i-D) (j-D) ((i-D)+(j-D)) (by omega) (by omega) hz₁ I J (by simp)
              (by simp))
        · exact out4 ((i-D)+(j-D)-D) (by omega) (by omega)
            (C6 (i-D) (j-D) ((i-D)+(j-D)-D) (by omega) (by omega) (by omega) I J
              (by simp) (by simp; omega))
      · rw [if_neg j₁] at J
        exact out4 ((i-D)+(j-2*D)) (by omega) (by omega)
          (C7 (i-D) (j-2*D) ((i-D)+(j-2*D)) (by omega) (by omega) (by omega) I J
            (by intro; omega) (by simp))
    · omega

private theorem grid_upper (h : ℕ)
    (checks : ∀ i < h, StepValid i) :
    ∀ k, 2*k ≤ 5*width h → TreeValue (tick (h+6) k) → gridBits h k = true := by
  induction h with
  | zero =>
    intro k hk H
    have hb : k < 161 := by change 2*k ≤ 320 at hk; omega
    apply base_bridge ⟨k,hb⟩
    exact smallGrid 6 (by decide) (by decide) k hk H
  | succ h ih =>
    intro k hk ht
    rw [width_succ] at hk
    exact step_grid h (checks h (by omega)) (ih (fun i hi => checks i (by omega))) k (by omega) ht

/-- The first tick after five halves has no pair of parents on the preceding grid. -/
private theorem first_tick_absent (h : ℕ) (checks : ∀ i < h, StepValid i)
    (valid : FinalValid h) : ¬ TreeValue (tick (h+7) (↑(5*width h+1 : ℕ))) := by
  intro H
  let D := width h
  have hn : 0 < (h+6 : ℕ) := by omega
  have hk : (5*D+1 : ℕ) ≠ 0 := by omega
  obtain ⟨i,j,hij,hj,hs,hi,hj'⟩ := grid_parents (h+6) (5*D+1) hn hk H
  rw [← width_pow h] at hj hs
  have hjD : j < i+D := hj
  have hsD : i+j = 4*D+1 := by change 5*D+1 = i+j+D at hs; omega
  have hD : 1 < D := by
    dsimp [D, width]
    have : 0 < (2 : ℕ)^h := by positivity
    omega
  have I := grid_upper h checks i (by omega) hi
  have J := grid_upper h checks j (by omega) hj'
  let b := (roots h).2.1
  let c := (roots h).2.2
  have bb : b < 256 := digit_lt .. 
  have cb : c < 256 := digit_lt ..
  obtain ⟨f, V, final⟩ := valid
  simp only [checkFinal, Bool.and_eq_true] at final
  have C₀ := unpack_cover V cb cb (by decide : 3 < 256) final.1
  have C₁ := unpack_cover V bb cb (by decide : 3 < 256) final.2
  have J' : inBlock h c (j-2*D) = true := by
    simpa only [gridBits, ← show D = width h from rfl, if_neg (show ¬ j<D by omega),
      if_neg (show ¬ j<2*D by omega)] using J
  have bad : inBlock h 3 1 = true := by
    by_cases hsplit : i < 2*D
    · have I' : inBlock h b (i-D) = true := by
        simpa only [gridBits, ← show D = width h from rfl, if_neg (show ¬ i<D by omega),
          if_pos hsplit] using I
      exact C₁ (i-D) (j-2*D) 1 (by omega) (by omega) hD I' J' (by intro; omega)
        (by simp; omega)
    · have I' : inBlock h c (i-2*D) = true := by
        simpa only [gridBits, ← show D = width h from rfl, if_neg (show ¬ i<D by omega),
          if_neg hsplit] using I
      exact C₀ (i-2*D) (j-2*D) 1 (by omega) (by omega) hD I' J' (by simp) (by simp; omega)
  rw [block_missing] at bad
  contradiction


private def packedDigit (bits code i : ℕ) : ℕ :=
  (code >>> (bits * i)) % (2 ^ bits)

/-- Each row records inclusions between blocks of the same width. -/
private def inclusionMask (row : List (List ℕ)) (a : ℕ) : ℕ :=
  ((((row[a / 8]?).getD [])[a % 8]?).getD 0)

private def blockSubset (rows : ℕ → List (List ℕ)) : ℕ → ℕ → ℕ → Bool
  | 0, a, b =>
    a == b || a == 0 || b == 1 || (word a &&& word b) == word a
  | h+1, a, b =>
    a == b || a == 0 || b == 1 ||
      if (rows (h+1)).isEmpty then
        blockSubset rows h (side h a false) (side h b false) &&
          blockSubset rows h (side h a true) (side h b true)
      else a / 8 < (rows (h+1)).length && (inclusionMask (rows (h+1)) a).testBit b

private def checkInclusion (rows : ℕ → List (List ℕ)) (h j : ℕ) : Bool :=
  let ms := ((rows (h+1))[j]?).getD []
  (List.range 8).all fun i =>
    let a := 8*j+i
    ((ms[i]?).getD 0).bitIndices.all fun b =>
      blockSubset rows h (side h a false) (side h b false) &&
        blockSubset rows h (side h a true) (side h b true)

private theorem inclusion_sound (rows : ℕ → List (List ℕ))
    (checked : ∀ h j, j < (rows (h+1)).length → checkInclusion rows h j = true)
    (h a b : ℕ) (H : blockSubset rows h a b = true)
    (x : ℕ) (hx : x < width h) (ha : inBlock h a x = true) : inBlock h b x = true := by
  induction h generalizing a b x with
  | zero =>
    simp only [blockSubset, Bool.or_eq_true, beq_iff_eq] at H
    rcases H with ((rfl | rfl) | rfl) | e
    · exact ha
    · rw [block_empty] at ha
      contradiction
    · exact block_full _ _ hx
    · have he := congrArg (fun w : ℕ => w.testBit x) e
      change (word a).testBit x = true at ha
      change (word b).testBit x = true
      simpa only [Nat.testBit_and, ha, Bool.true_and] using he
  | succ h ih =>
    simp only [blockSubset, Bool.or_eq_true, beq_iff_eq] at H
    rcases H with ((rfl | rfl) | rfl) | inc
    · exact ha
    · rw [block_empty] at ha
      contradiction
    · exact block_full _ _ hx
    · have hh : (blockSubset rows h (side h a false) (side h b false) &&
          blockSubset rows h (side h a true) (side h b true)) = true := by
        split at inc
        · exact inc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at inc
          obtain ⟨bound, incl⟩ := inc
          have H := List.all_eq_true.mp (checked h (a / 8) bound) (a % 8)
              (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
          change ((inclusionMask (rows (h+1)) a).bitIndices.all _) = true at H
          have E : 8 * (a / 8) + a % 8 = a := by omega
          have hh := List.all_eq_true.mp H b (Nat.mem_bitIndices.mpr incl)
          simpa only [E] using hh
      rw [Bool.and_eq_true] at hh
      by_cases hl : x < width h
      · simp only [inBlock, if_pos hl] at ha ⊢
        exact ih _ _ hh.1 _ hl ha
      · simp only [inBlock, if_neg hl] at ha ⊢
        apply ih _ _ hh.2 _ _ ha
        rw [width_succ] at hx
        omega

private def shortcutKey (k : ℕ) : Bool :=
  shortCircuit (digit k 0) (digit k 1) (digit k 2) (strictFlag k) (carryFlag k)

private def weakens (subRows : ℕ → List (List ℕ)) (h k w : ℕ) (flip : Bool) : Bool :=
  (carryFlag k == carryFlag w) &&
    (!strictFlag w || (!flip && strictFlag k)) &&
    blockSubset subRows h (digit k 0) (digit w (if flip then 1 else 0)) &&
    blockSubset subRows h (digit k 1) (digit w (if flip then 0 else 1)) &&
    blockSubset subRows h (digit w 2) (digit k 2)

private theorem weakens_sound {subRows : ℕ → List (List ℕ)} {h k w : ℕ} {flip : Bool}
    (subChecked : ∀ h j, j < (subRows (h+1)).length → checkInclusion subRows h j = true)
    (H : weakens subRows h k w flip = true) (hw : DecodedCover h w) : DecodedCover h k := by
  simp only [weakens, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at H
  obtain ⟨⟨⟨⟨ht, hs⟩, ha⟩, hb⟩, hc⟩ := H
  intro x y z hx hy hz hax hby hcmp hsum
  apply inclusion_sound subRows subChecked _ _ _ hc _ hz
  have hax' := inclusion_sound subRows subChecked _ _ _ ha _ hx hax
  have hby' := inclusion_sound subRows subChecked _ _ _ hb _ hy hby
  rw [ht] at hsum
  cases flip with
  | false =>
    exact hw x y z hx hy hz hax' hby'
      (fun h => hcmp (hs.resolve_left (by rw [h]; decide)).2) hsum
  | true =>
    exact hw y x z hy hx hz hby' hax'
      (fun h => (Bool.noConfusion (hs.resolve_left (by rw [h]; decide)).1))
      (by rwa [Nat.add_comm])

/-- The first word of each chunk lists its keys and the second lists the corresponding witnesses. -/
private def rowKey (row : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  packedDigit 26 ((row[i / 16]?).getD (0, 0)).1 (i % 16)

private def testWitness (subRows : ℕ → List (List ℕ)) (h : ℕ)
    (row : List (ℕ × ℕ)) (k w : ℕ) : Bool :=
  let i := w % 1024
  i / 16 < row.length && weakens subRows h k (rowKey row i) (w.testBit 10)

private def testReference (subRows : ℕ → List (List ℕ)) (h : ℕ)
    (row : List (ℕ × ℕ)) (k edge : ℕ) : Bool :=
  k == edge % (2 ^ 26) && testWitness subRows h row k (edge >>> 26)

private theorem testWitness_sound {subRows : ℕ → List (List ℕ)} {h k w : ℕ}
    {row : List (ℕ × ℕ)}
    (subChecked : ∀ h j, j < (subRows (h+1)).length → checkInclusion subRows h j = true)
    (done : ∀ i, i / 16 < row.length → DecodedCover h (rowKey row i))
    (hw : testWitness subRows h row k w = true) : DecodedCover h k := by
  simp only [testWitness, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact weakens_sound subChecked hw.2 (done _ hw.1)

private def testReferences (subRows : ℕ → List (List ℕ)) (h : ℕ) (row : List (ℕ × ℕ)) (n refs k : ℕ) : Bool :=
  shortcutKey k ||
    (List.range n).any (fun j => testReference subRows h row k (packedDigit 37 refs j))

private theorem testReferences_sound {subRows : ℕ → List (List ℕ)} {h : ℕ}
    {row : List (ℕ × ℕ)} {n refs : ℕ}
    (subChecked : ∀ h j, j < (subRows (h+1)).length → checkInclusion subRows h j = true)
    (done : ∀ i, i / 16 < row.length → DecodedCover h (rowKey row i))
    (k : ℕ) (H : testReferences subRows h row n refs k = true) : DecodedCover h k := by
  simp only [testReferences, Bool.or_eq_true] at H
  rcases H with H | H
  · exact shortcut_sound H
  · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp H
    simp only [testReference, Bool.and_eq_true, decide_eq_true_eq] at hj
    exact testWitness_sound subChecked done hj.2

private def checkEdges (subRows : ℕ → List (List ℕ)) (h : ℕ)
    (row : List (ℕ × ℕ)) : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: ks, refs =>
    (shortcutKey k || testWitness subRows h row k (refs % 2048)) &&
      checkEdges subRows h row ks (refs >>> 11)

private theorem checkEdges_sound {subRows : ℕ → List (List ℕ)} {h : ℕ}
    {row : List (ℕ × ℕ)}
    (subChecked : ∀ h j, j < (subRows (h+1)).length → checkInclusion subRows h j = true)
    (done : ∀ i, i / 16 < row.length → DecodedCover h (rowKey row i))
    {keys : List ℕ} {refs : ℕ} (checked : checkEdges subRows h row keys refs = true) :
    ∀ k ∈ keys, DecodedCover h k := by
  induction keys generalizing refs with
  | nil => simp
  | cons k ks ih =>
    simp only [checkEdges, Bool.and_eq_true, Bool.or_eq_true] at checked
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hm
    · rcases checked.1 with hs | hw
      · exact shortcut_sound hs
      · exact testWitness_sound subChecked done hw
    · exact ih checked.2 j hm

private def checkChunk (subRows : ℕ → List (List ℕ)) (rows : ℕ → List (ℕ × ℕ)) (h b : ℕ) : Bool :=
  let rs := ((rows h)[b]?).getD (0, 0)
  (List.range 16).all fun j =>
    let k := packedDigit 26 rs.1 j
    match h with
    | 0 => verifyBase k
    | h + 1 =>
      let refs := packedDigit 44 rs.2 j
      checkEdges subRows h (rows h) (nextKeys h k) refs

private theorem coveredRows (subRows : ℕ → List (List ℕ)) (rows : ℕ → List (ℕ × ℕ))
    (subChecked : ∀ h j, j < (subRows (h+1)).length → checkInclusion subRows h j = true)
    (checked : ∀ h b, b < (rows h).length → checkChunk subRows rows h b = true) :
    ∀ h i, i / 16 < (rows h).length → DecodedCover h (rowKey (rows h) i) := by
  intro h
  induction h with
  | zero =>
    intro i hi
    have H := List.all_eq_true.mp (checked 0 (i / 16) hi) (i % 16)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    exact verifyBase_sound H
  | succ h ih =>
    intro i hi
    have H := List.all_eq_true.mp (checked (h+1) (i / 16) hi) (i % 16)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    let k := rowKey (rows (h+1)) i
    let f := (nextKeys h k).contains
    have done : ∀ j, f j = true → DecodedCover h j :=
      fun j hj => checkEdges_sound subChecked ih H j (List.contains_iff_mem.mp hj)
    apply verifyNext_sound h k done
    rw [verifyNext_eq_all]
    exact List.all_eq_true.mpr (fun _ hj => List.contains_iff_mem.mpr hj)

private def inclusionRow2 : List (List ℕ) := [
  [0, 0, 0x6a98, 0, 0x6a88, 0, 0, 0x7f28],
  [0x1008, 0x7d28, 0x5008, 0x7408, 0x8, 0x5008, 0x1008]
]

private def inclusionRow4 : List (List ℕ) := [
  [0, 0, 0x3c9298, 0, 0x349288, 0, 0, 0x3db728],
  [0x6000, 0x3db528, 0x32008, 0x8, 0x3fa508, 0xb0008, 0x220000, 0x3f2008],
  [0x2a0008, 0x8, 0x3b0008, 0x8, 0x2b0008, 0xa0008]
]

private def inclusionRow6 : List (List ℕ) := [
  [0, 0, 0xfe622498, 0, 0xfee22488, 0, 0, 0xffe66d28],
  [0xc000, 0x10000, 0xfeee6928, 0x11c4000, 0x1100008, 0xfeee4908, 0x1cc8008, 0x1880008],
  [0x8, 0xffec4808, 0x4dd89008, 0x89910008, 0x89000008, 0xffccc008, 0xad990008, 0xa9010008],
  [0x8, 0xfddc0008, 0xa9800008, 0x8, 0xedc00008, 0x8000008, 0xac800008, 0x29000008]
]

private def inclusionRow8 : List (List ℕ) := [
  [0, 0, 0x7ff38422498, 0, 0x7ff79c22488, 0, 0, 0x7fffbc66d28],
  [0x10c000, 0x200000, 0x7ffffce6928, 0x21c4000, 0x6200008, 0x7ffffee4908, 0x478c8000, 0x6381000],
  [0x40084200008, 0x7fffbcc4808, 0x8f3989008, 0xe7111008, 0x200c6200008, 0x8, 0x7fffb8c4008, 0x2ef7180008],
  [0x20ce6210008, 0x408c4200008, 0x40880200008, 0x7fff39c0008, 0x76ee7200008, 0x54cc6200008, 0x44880000008, 0x8],
  [0x7fef7800008, 0x56ce0000008, 0x548c0000008, 0x80000008, 0x7eef4000008, 0x54c00000008, 0x800000008, 0x76e00000008],
  [0x4000000008, 0x56cc4000008, 0x14880200008]
]

private def inclusionRow10 : List (List ℕ) := [
  [0, 0, 0x3fffff1c1042498, 0, 0x3fffff3c3042488, 0, 0, 0x3fffff7c70c6d28],
  [0x20c000, 0, 0x3ffffffdf1c6928, 0x8384000, 0xc00000, 0x3ffffffff7cc908, 0x21e188000, 0x18701000],
  [0x420c00008, 0x8, 0x3fffff7efd94808, 0x21cf8e309000, 0x20e3c211000, 0xc38410008, 0x200020820800008, 0x20000020000008],
  [0x3ffffffde1ac008, 0x77be79c310008, 0x6338f18610008, 0x238e30410008, 0x100010c20400008, 0x8, 0x3ffffffbe388008, 0x777bef1c410008],
  [0x3673ce38400008, 0x336638c20400008, 0x224430820400008, 0x200420020000008, 0x3ffffe7be200008, 0x3b77bcf20400008, 0x3b6738e20000008, 0x224630c20000008],
  [0x204420820000008, 0x20000008, 0x3fffbef90000008, 0x3b773c020000008, 0x2a6638000000008, 0x2a4430000000008, 0x20000000008, 0x3ff7bef00000008],
  [0x2b6738000000008, 0x2a4600000000008, 0x400000000008, 0x3f77bc000000008, 0x2a6600000000008, 0x4000000000008, 0x3b7708000000008, 0x24000000000008],
  [0x2b6430820000008, 0xa4420020000008]
]

private def inclusionRow12 : List (List ℕ) := [
  [0, 0, 0xfffffffff0e02084498, 0, 0xfffffffff1e06084488, 0, 0, 0xfffffffffbe0e18cd28],
  [0x418000, 0, 0xffffffffffe1e38c928, 0x10708000, 0x1800000, 0x8, 0xffffffffffe7e798908, 0x103c310200],
  [0x30e01000, 0xc0c1800000, 0x2000000008180000008, 0xffffffffffeffb29808, 0x45cfc1c613000, 0x828f078421000, 0x10506070820000, 0x102081c1000008],
  [0x80000400180000008, 0xffffffffffffc758008, 0x73e7efc38621008, 0xf3c78f830c20008, 0xe2c70f060820008, 0xc0860e0c0800008, 0x8010820408080000008, 0x800020008100000008],
  [0x8, 0xffffffffffc7cf30008, 0x1def3f7e7838820008, 0x11cf3c7cf070800008, 0x1018e3878e060800008, 0x18c3870c0c0800008, 0xc018c306080c0000008, 0x8],
  [0xfffffffbefc7ce20008, 0x1ddefbf7cf870800008, 0x1ddce3e78f040000008, 0xd98e3c70e040000008, 0xc918c3860c040000008, 0x80108304080c0000008, 0x8000820008180000008, 0xfffffff7e7c38000008],
  [0xfddefbe7cf040000008, 0xed9cf3c788040000008, 0x6d98e38708000000008, 0xa910c30608000000008, 0xa110820408000000008, 0x8000000008, 0xfffffbf7e7800000008, 0xeddef3e788000000008],
  [0xed9ce3c108000000008, 0xa918c38000000000008, 0x8910830000000000008, 0x20000000000008, 0xfffefbf7c8000000008, 0xeddcf3c000000000008, 0xa998e00000000000008, 0xa910c30000000000008],
  [0x800000000000008, 0xffdefbe400000000008, 0xad9ce00000000000008, 0xa918c00000180000008, 0x10000000000000008, 0xfddef00000000000008, 0xa998000000000000008, 0x110000000000000008],
  [0xeddc000200000000008, 0x900000000000000008, 0xad98820408000000008, 0x2910820008100000008]
]

private def inclusionRow14 : List (List ℕ) := [
  [0, 0, 0xfffffffffffffb7c0c084498, 0, 0xfffffffffffff91c0c084488, 0, 0, 0xfffffffffffff97c1c18cd28],
  [0x418000, 0, 0xfffffffffffffbfc3c38c928, 0x20708000, 0x1800000, 0x2000000, 0xfffffffffffffffcfc388908, 0x20f8310200],
  [0x160e01000, 0x201050181800000, 0x10202000008, 0xfffffffffffffffdfcf19808, 0x42c1f838613000, 0x8103e0f0421000, 0x10282c1e0820000, 0x30106070381000008],
  [0x20200050302000008, 0x40000000008, 0xfffffffffffffffff9f38008, 0x40e7c7f1f872e21008, 0x81c7c7c3f060c20008, 0x3878787e0c0820008, 0x5870707c180800008, 0x3060604070300040008],
  [0x808003060404060202000008, 0x800002000004060000000008, 0xfffffffffffffffbfaf71008, 0x3ae7e7f7f0f0f0c20008, 0x71e7c7c7e1e0e0820008, 0xe3c78787c1c0c0800008, 0x83878707838180800008, 0x4001070607070181000008],
  [0x880002040404060002000008, 0x80000040004040000000008, 0x8, 0xfffffffffffff7fbf8e21008, 0x5efbe7f7f3e1f0e0800008, 0x1ef3c7c7e7c1e080800008, 0x1ce3c787c781c080000008, 0x1ce3870787038080000008],
  [0x18c3070706070180000008, 0xc01083060604070300000008, 0x8, 0xfffffffffff7f0f870000008, 0x1fdef3f7f7e7e1e080000008, 0x1ddcf3c7e7c7c30080000008, 0xddce387c787810000000008, 0xd98c3878707010000000008],
  [0x4198c3070606030000000008, 0x811082060404070000000008, 0x810082040004020000000008, 0xfffffffff7f7f0f040000008, 0xfddefbf7e7e7c30080000008, 0xfddce3e7c7c7870000000008, 0xed98e3c78784000000000008, 0xed98c3870706000000000008],
  [0xa91083060604000000000008, 0x881082040404000000000008, 0x4000000000008, 0xfffffff7f7f7e18000000008, 0xfddefbe7e7c4010000000008, 0xed9cf3c7c784000000000008, 0xe998e3878004000000000008, 0xa910c3070000000000000008],
  [0xa11082060004000000000008, 0x40000000000000008, 0xfffffbf7f7e6000000000008, 0xeddef3e7c004000000000008, 0xed9ce3c78000000000000008, 0xa918c3810000000000000008, 0x811083000000000000000008, 0x2000000000000000008],
  [0xfffefbf7e7c4000000000008, 0xcddcf3c78000000000000008, 0x8998e3800000000000000008, 0x8910c3000000000000000008, 0x82000000000000000008, 0xffdefbe7c000000000000008, 0xad9ce3800000010000000008, 0xa918c2000000060000000008],
  [0x1080000000000000000008, 0xfddef3c00000000000000008, 0xa998c0000000000000000008, 0x11080040000000000000008, 0xeddce0000000000000000008, 0x91080040000000000000008, 0xad9800040004000000000008, 0x291082040004040000000008]
]

private def inclusionRow16 : List (List ℕ) := [
  [0, 0, 0x7fffffffffffffffffe6f81c084498, 0, 0x7fffffffffffffffffebf82c084488, 0, 0, 0x7ffffffffffffffffff7f89c18cd28],
  [0x418000, 0, 0x7fffffffffffffffffeef83c38c928, 0x20708000, 0x201800000, 0x400000008, 0x7fffffffffffffffffeff8fc388908, 0x40f8311000],
  [0x160e01000, 0x20000a0381800000, 0x800000180602000008, 0x7ffffffffffffffffffff9fcf18808, 0x40b03f038671200, 0x80407c0f0423000, 0x10080581e0820000, 0x14060701e0781000000],
  [0x40c0701e0702040008, 0x400020000100008060100400000008, 0x7ffffffffffffffffffffff9f39008, 0x11987c3fc3f072e23000, 0x2138587f07e060c20000, 0x4070707e0fc0c0820008, 0x80a0703c1f8180800008, 0x20281c0c0701e0300040008],
  [0x100000008080701c0602000008, 0x1000070180400000008, 0x8, 0x7ffffffffffffffffffff7faf50008, 0x233f9f8ff3fc1e4f0c20008, 0x63f1f0fc7f83c0e0820008, 0xe2e1f0f87f0380c0800008, 0x1c1e0e0f07e070180800008],
  [0x18341c0e07c0e0181000008, 0x18103018080701c0002000008, 0x404001020301008060180400000008, 0x400800000200008060100400000008, 0x800000000008040000400000008, 0x7fffffffffffffffbfdff7f9e21008, 0x3dfbf3f1feff0f9fe0e0820008, 0x19f3e3f1f8fe1f03c0c0800008],
  [0x11e3e3e1f0fc3e038180000008, 0x1e3c3c1e0f83c070080000008, 0x1c383c1c0f0780e0180000008, 0x1c3838180e0700e0300000008, 0x400041020201008060180400000008, 0x40040020200008040000000000008, 0x8, 0x7fffffffffffffff7fcff4f2440008],
  [0xbbf7df3f3fdfefe7f83c080800008, 0xb2f79f3e3f1fcfc1f078180000008, 0x82f79e3c3e1f8f81e0e0380000008, 0xe71c3c3c1f0f03c1e0000000008, 0xc71c38381e0e078060000000008, 0xc61830381c0c0700e0000000008, 0x2000618303018080701c0000000008, 0x40000000000008],
  [0x7ffffffffffffeff7fc3e0c0000008, 0x3fef7df3fbfdfcfe3f020080000008, 0x3fef79e3e3f9f8fc7e0e0000000008, 0x3eee71e3c3f1f0f8701e0000000008, 0x1eee71c383e1e0f0701c0400000008, 0x16cc618383c1c0e030000000000008, 0x14cc6183038180c070040000000008, 0x508841020301008070000000000008],
  [0x400801020200008060000000000008, 0x7ffffffffffdfeff1f83c080000008, 0x1fef79fbfbf9fcfc3e0e0000000008, 0x1eee79e3f3f1f8f870000000000008, 0x16ce71c3e3e1f0f070000000000008, 0x16cc61c3c3c1e08060000000000008, 0x16c861838381c08000000000000008, 0x548841030301808000000000000008],
  [0x548041020201008040000000000008, 0x8000000000000008, 0x7ffffffffbfdfefe3f060000000008, 0x3eec7dfbf3f9f8f870000000000008, 0x36ec71f3e3f1f08070000000000008, 0x16cc71e3c3e1e08000000000000008, 0x148c61c383c0008000000000000008, 0x8841830380800000000000000008],
  [0x400041020300000000000000000008, 0x200000000000000000008, 0x7ffffffbfbfdfcfc70000000000008, 0x148f7df3f3f1f08000000000000008, 0x140e79e3e3e0208000000000000008, 0x140c71c3c3c0000000000000000008, 0x40861838280000000000000000008, 0x400841030000000000000000000008],
  [0x20200000000000000000008, 0x7ffffdfbfbf9f88000000000000008, 0xef79f3e3e0000000000000000008, 0xce71e3c000000000000000000008, 0x8c61c38380000000080000000008, 0x408841820200000000000400000008, 0x1020000000000000000000008, 0x7fff7dfbf3f1008000000000000008],
  [0x6ee79e3c000000000000000000008, 0x4cc71c38000000000000000000008, 0x448861800000000000000000000008, 0x41020000008000000000000008, 0x7fef7df3e000000000000000000008, 0x16ce71c00000000000000000000008, 0x448c61800000000040000000000008, 0x841020000008000000000000008],
  [0x7eef79e00000000000000000000008, 0x54cc60800000000000000000000008, 0x8840000200000000000000000008, 0x76ee71c00000000000000000000008, 0x48840000000000000000000000008, 0x56cc60800000008000000000000008, 0x148801020200008040000400000008]
]

private def inclusionRow18 : List (List ℕ) := [
  [0, 0, 0x3fffffffffffffffffffffbff9be038084498, 0, 0x3ffffffffffffffffffffffffafe058084488, 0, 0, 0x3ffffffffffffffffffffffffdfe1b818cd28],
  [0x418000, 0, 0x3ffffffffffffffffffffffffbbeb78b8c928, 0x40708000, 0x401800000, 0x400001804000000, 0x3fffffffffffffffffffffffffff6f8388908, 0x101f0311000],
  [0x2c0e01200, 0x20000280701800000, 0x200601802000000, 0x3ffffffffffffffffffffffffffe9f8f18808, 0x6c0fc070671200, 0x80101f01e0423000, 0x100201603c0820000, 0x80500405c0780f01000008],
  [0x100200c01c0701e02040008, 0x40000000000080300401804000008, 0x8, 0x3ffffffffffffffffffffffffffeff1f39008, 0x108642fc0ff0fc0e7e23008, 0x210481f01fc1f80c0c20008, 0x20181f03f83f0180820000, 0x40281607b07e0300800000],
  [0x30340602807c0780600040008, 0x60080c03807c0700c02000008, 0x10040200580601800000008, 0x800000000000000080200600001000000008, 0x200400000000000008, 0x3ffffffffffffffffffffffffffdff3f70008, 0x8cf3f8fe3ff0ff079fe0c20208, 0x10de3f0fc3fc1fe0f01c6820008],
  [0x8c3f0f83f83fc0e0180800008, 0x183e0f03f07f81c0301800008, 0x181c0f03c07f0380301000008, 0xc0e0380c03807c0700402000008, 0x1c06030080380780600802000008, 0x1804020080380700400800000008, 0x2000100001000000080300600000800000008, 0x3ffffffffffffffffffffffff7fdbf7e61008],
  [0x62c79fcfe3f8ffbff07e7f81c0822008, 0x8f9f8fe3f0fe3fe0fc0f0980800008, 0xf1f8fc3e0fc3fc0f80e0301800008, 0x61f0f83e0f83f80f01c0701040008, 0x4160f83c0e03f01e0380302000008, 0x60f0380e03e03c0380600000008, 0xc18180c030080380780600800000008, 0x2000018180c020080300700000800000008],
  [0x2000000101008000080300600000000000008, 0x4000100008000080200400000000000008, 0x8, 0x3fffffffffffffffffffff7ff3fc1e6c60008, 0x39e7df9fcfe3feff9fe7fe0f0180800008, 0x3bef9f9f8fc3f8ff3fc07c1e0100000008, 0x32ef9f1f0fc3f0fe3f80783c0700000008, 0x30cf1e1f0f83e0fc3f00f0780602000008],
  [0x108f1e1e0f03c0f83e01e0180802000008, 0xe1c1c0f0380f03c01c0380000000008, 0xc1c1c0e0300e03803c0700000000008, 0x2040208101008020080300700000000000008, 0x200008001008000080200600000000000008, 0x8, 0x3ffffffffffffffffffbff3ff0f81c4820008, 0x673efdf9f8ffbfeff3fe07c0e0300000008],
  [0x673ef9f1f8fe3fcfe0fc1f8180700000008, 0x673cf1f1f0fc3f8fc0f83f0380000000008, 0x673cf1e1e0f83f0f81f07c0780800000008, 0x6738e1c1e0f03e0f03e00c0000800000008, 0x4738e1c1c0e03c0e03c01c0000000000008, 0x4630c18180e0380c03803c0000000000008, 0x4430c18180c030080380780400000000008, 0x200000000000000008],
  [0x3fffffffffffffffeffbff07e0f0100000008, 0x47bef9f1feffbfcff0fc078380000000008, 0x47bcf9e1f8ff3f8fe0f81c0780000000008, 0x473cf1e1f0fe3f0fc3f03c0700800000008, 0x4738e1e1e0fc3e0f83807c0000000000008, 0x4630e1c1c0f83c0f0380380000000000008, 0x4630c181c0f0380e0380000000000000008, 0x4630818180e0300c0380000000000000008],
  [0x204420810100c020080380000000000000008, 0x2044200101008000080300000000000000008, 0x3fffffffffffffbfeff9fe0fc180000000008, 0x6738f1fdfeff3fcfe0f81c0000000000008, 0x6738c1f1fcfe3f8fc1807c0000000000008, 0x6738c1e1f8fc3f0f8380780000000000008, 0x6638c1c1f0f83e0e0380000000000000008, 0x4630c1c1e0f03c080380000000000000008],
  [0x4420c181c0e038080200000000000000008, 0x20810180c030080080000000000000008, 0x2000000101008020080000000000000000008, 0x80000000000000000008, 0x3ffffffffffeffbfeff3fc1e0380000000008, 0x4418fdfdfcff3f8fc3807c0000000000008, 0x4420f1f9f8fe3f0f8380000000000000008, 0x4400e1f1f0fc3e080300000000000000008],
  [0x4400e1e1e0f83c0a0000000000000000008, 0x4400c1c1c0f000080000000000000000008, 0x400818180e010000000000000000000008, 0x200000810100c000000000000000000000008, 0x8000000000000000000000008, 0x3ffffffffdfeffbfcfe3c03c0000000000008, 0x63efdf9fcfe3f080380000000000000008, 0x38f9f1f8fc3e080300000000000000008],
  [0x38f1e1f0f800080000000000000000008, 0x30e1c1e0f000000000000000000000008, 0x20c181c0e030080000000000800000008, 0x2000208101800000080000000000000000008, 0x1008000000000000000000000008, 0x3ffffffdfdfeff3f8c0380000000000000008, 0x47bef9f9f8fc00080000000000000000008, 0x63cf1f1f0f800000000000000000000008],
  [0x438e1e1e00000000000000000000000008, 0x430c1c1c02000000000000000000000008, 0x2004208181800000000000000000000000008, 0x101000000000200000000000000008, 0x3ffffefdfdfcfe3f080000000000000000008, 0x77bcf9f1f0f800000000000000000000008, 0x4738f1e1e00000000000000000000000008, 0x630e1c1c00000000000000000000000008],
  [0x200420c180800000000000400000000000008, 0x8101008000000200000000000000008, 0x3fffbefdf9f8fc00080000000000000000008, 0x3773cf1e1e00000000000000000000000008, 0x6638e1c0000000000000000000000000008, 0x204430c180800000000000000000000000008, 0x208100000000080000000000000000008, 0x3ff7bef9f1f00000000000000000000000008],
  [0xb6738e1c0000000000000000000000000008, 0x224630c080800000000200000000000000008, 0x4208000000000000000000000000000008, 0x3f77bcf1e0000000000000000000000000008, 0x2a6630c080800000000000000000000000008, 0x44200000000000000000000000000000008, 0x3b7738e000000000000000000000000000008, 0x244200000000000000000000000000000008],
  [0x2b66304080800000000000000000000000008, 0xa44000001008000000200400000000000008]
]

private def inclusionRow20 : List (List ℕ) := [
  [0, 0, 0xffffffffffffffffffffffffffffcffc13c070104498, 0, 0xd2638fffffffffffffffffffffffdffc7fc0f0104488, 0, 0, 0xfee7fffffffffffffffffffffffffffdffc3f030cd28],
  [0x818000, 0, 0xffffffffffffffffffffffffffffffff7fd6f170c928, 0x80e08000, 0x803000000, 0x2000002008000008, 0xffffffffffffffffffffffffffffffffffedf2f18908, 0x203e0611000],
  [0x581c01200, 0x100000500e03000000, 0x1002c03004000008, 0x4000002000000000000, 0xffffffffffffffffffffffffffffffffffd3fd678808, 0x3601f80e0c71200, 0x4803e03c0823000, 0x9002c0781020000],
  [0x400803203e01f01e02000000, 0x800402402603e03c04040000, 0x800000000801803003008000008, 0x4000001000000000008, 0xffffffffffffffffffffffffffffffffffd7e3eb9008, 0x841c83fe0ff81f81cfc23208, 0x1080906f80fe03f01818e0000, 0x101205f01fc07e0301022008],
  [0x202401a03f80fc0601000008, 0x201c07807c03e03f00c00040008, 0x601805807c03c03e01804000008, 0x400800005c02801c03004000008, 0x400000006007002003002000000008, 0x80000002000000000000004006000003000000000008, 0xffffffffffffffffffffffffffffffffffbfe3e71008, 0x80518e3f87fc3ff87f80f3fc18a2208],
  [0xa19c3f87f07fe0ff01e038d020008, 0x413c3f07e07fc1fe01c0301080008, 0x81783e07e07f83fc0380603000008, 0x103e07c07e03f81700602040008, 0x80b01e03807007c03e00e00804000008, 0x301c03007007c03c01c01004000008, 0x201803007007803803801000000008, 0x201000007007003003001000000008],
  [0x200000002004004000002000000000008, 0x8, 0xfffffffffffffffffffffffffffffffbffbfe5c61008, 0xe0f23cff1fe3fc7ff3ffbbf3ff03810a2008, 0xc0f078ff1fc3f07fc7ff07e01e1301000008, 0xc160f0fe1f83f07f87fe0fc01c0601000008, 0x41f0fc1f83e07f07fc1f80380e02040008, 0x1e0fc1f03c07e07f80f00700604040008],
  [0xc0f81e03c07807f01e00700c00000008, 0x70380e01c03007007c03c00c01000000008, 0x60380e01802007007803801001000000008, 0x60300c01002007007003001001000000008, 0x4000000300c00002006006002003000000000008, 0x80000000000000800002004006000003000000000008, 0xffffffffffffffffffffffffffffbffbffbdc8820008, 0xc1c0f3bcff1fe3ff7ff7ff3ff01e0301000008],
  [0x1c3c1f3f8fe1fc3fc7fe7fe03e11c0203000008, 0x1c3c3e3f0fe1f83f87fc3fc03c0780602040008, 0x1c7c7c3f0fc1f03f07f87f80780f00e00000008, 0x185c7c3e0f81f03e07f07f00f00301404000008, 0x1818783c0f81e03c07e07e01e00700000000008, 0x810383c0f01c03807c07c01e00e00000000008, 0x8306060300c01802007007803801000000000008, 0x8206060300c01002006007003003000000000008],
  [0x80008004040200800002006006000003000000000008, 0x100000040000800002004004000000000000000008, 0x8, 0xfffffffffffffffffffffffff7ff9ffb9f3381020008, 0x4181e4f3f8ff1ffbff7fe7ff03e11c0200000008, 0xc383e5e3f8fc1fe3fe7fc7fe03c0100e00000008, 0xc387c7e3f0fc1fc3fc7f807c0380700c04000008, 0xc387c7c3e0fc1f83f87f00f83e00f00004000008],
  [0xc3878783e0f81f03f07e01f00601e01000000008, 0xc3878783c0f01e03e07c03e00e00c00000000008, 0xc387070380f01c03c07807c01e00000000000008, 0x8387070380e01803807007c03c00000000000008, 0x80008204040200801002006007000000000000000008, 0x8204000200800002004006000000000000000008, 0x8, 0xffffffffffffffffffffff7ff7ffa3f01e0301000008],
  [0x81c1c7c3d8ffdffbfe7fe07e03c0300e00000008, 0x83c3c7c3e0ff1ff3fc7fc07c0380700000000008, 0x83c7c7c3c0fe1fe3f87f80780600e01000000008, 0x83c787c3c0fc1fc3f03f00703e00001000000008, 0x83878783c0f81f83e07e00c03e01000000000008, 0x83870703c0f01f03c07c01c03801000000000008, 0x8306070380e01e03807807c00001000000000008, 0x8306060300e01c03007007c00000000000000008],
  [0x8306040300c01802007007800000000000000008, 0x4000000000000000000008, 0xfffffffffffffffffffbff7ff0ff07e0380600000008, 0xc1870763feffdff3fe1fc07c1e00f00000000008, 0xc3870683f8ff9fe3fc1f80f81e00e01000000008, 0xc3870703f0ff1fc3f81f01c03e00000000000008, 0xc3870603e0fe1f83f03e03c00001000000000008, 0xc3870603c0fc1f03e07007c00000000000000008],
  [0xc307060380f81e03c07007800000000000000008, 0x8306060380f01c03807007000000000000000008, 0x8204060300e01803007000000000000000000008, 0x4040200c01002007001000000000000000008, 0x80000000000200800002006000000000000000000008, 0xffffffffffffffffdffbff7fe1fe0f00700000000008, 0x8306c7fbfeff9ff3fc3f87c03e00000000000008, 0x820507e3fcff1fe3f87f07c03c01000000000008],
  [0x820207c3f8fe1fc3f07007c00001000000000008, 0x82040783f0fc1f83e07007800000000000000008, 0x82000703e0f81f03c07000000000000000000008, 0x82000703c0f01e02006000400000000000000008, 0x8200060380e01c02004000000000000000000008, 0x200040300c01802001000000000000000000008, 0x80000000040200801002000000000000000000000008, 0x2000000000000000000000008],
  [0xfffffffffffffeffdffbfe7fc3fc1e00000000000008, 0x2c7f7fbfcff9fe3f87f07c00000000000000008, 0x107c7f3f8ff1fc3f07007800000000000000008, 0x20787e3f0fe1f83e07000000000000000000008, 0x707c3e0fc1f02006000000000000000000008, 0x70783c0f81e02004000000000000000000008, 0x6070380f01c02000000000000000000000008, 0x4060300e01802006000000000000000000008],
  [0x80000004040200c00000004000000000000000000008, 0x800002000000000000000000000008, 0xfffffffffffbfeffdff3fc7f83c03e00000000000008, 0x63f7f7f3fcff1fc3f07007800000000000000008, 0x83c7e7e3f8fe1f82007000000000000000000008, 0x387c7c3f0fc1f02000000000000000000000008, 0x3078783e0f81002000000000000000000000008, 0x2070703c0f00000000000000000000000000008],
  [0x206060380e00800000000000000000000000008, 0x80000204040300c00000000000000000000000000008, 0x200800000000004000000000000000008, 0xfffffffff7fbfeff9fe3f87007c00000000000000008, 0x18fbf7e7f3f8fe1f82006000000000000000000008, 0xe3e7c7e3f0fc0002000000000000000000000008, 0xc3c787c3e0f80000000000000000000000000008, 0x83870783c0c00000000000000000000000000008],
  [0x306070380200000000000000000000000000008, 0x80000204060300400000000000000002000000000008, 0x40200800002000004000000000000000008, 0xfffffff7f7fbfcff1fc2007000000000000000000008, 0x11efbe7e7e3f0fc0000000000000000000000000008, 0x18f3c7c7c3e0000000000000000000000000000008, 0x10e3878783c0000000000000000000000000000008, 0xc307070300000000000000000000000000000008],
  [0x80008206060100400000000000000000000000000008, 0x4040200000000004000000000000000000008, 0xfffffbf7f7f3f8fe1002000000000000000000000008, 0x1def3e7c7c3e0000000000000000000000000000008, 0x11ce3c78783c0000000000000000000000000000008, 0x18c387070000000000000000000000000000000008, 0x80108306060100400000000004000000000000000008, 0x204000000000000000000000000000000000008],
  [0xfffefbf7e7e3f0000000000000000000000000000008, 0xddcf3c7878000000000000000000000000000000008, 0x198e387070000000000000000000000000000000008, 0x8110c306020100400000000000000000000000000008, 0x8204000000000000000000000000000000000008, 0xffdefbe7c7c000000000000000000000000000000008, 0x2d9ce387000000000000000000000000000000000008, 0x8918c306020100400000000000000000000000000008],
  [0x100200000000000000000000000000000000000008, 0xfddef3c7878000000000000000000000000000000008, 0xa998c306000100400000000000000000000000000008, 0x1108200000000000000000000000000000000000008, 0xeddce387000000000000000000000000000000000008, 0x9108200000000000000000000000000000000000008, 0xad980300000100400000000000000000000000000008, 0x29000000000000800000000004000002000000000008]
]

private def inclusionRow22 : List (List ℕ) := [
  [0, 0, 0x7ffffffffffffffffffffffffffffffffff3ff0278030104498, 0, 0x18420810301fc7ffffffffffffffffffffff7ff06f8070104488, 0, 0, 0x4c618707e3ffffffffffffffffffffffffffff0ff81f030cd28],
  [0x818000, 0, 0x3dce78f8fffffffffffffffffffffffffffffff3ff97f170c928, 0x80e08000, 0x803000000, 0xc006008000000, 0x5deeb9ffffffffffffffffffffffffffffffffffffbff3f18908, 0x403e0611000],
  [0x581c01200, 0x4000a00e03000000, 0x2000400f003004000000, 0x4000000008, 0x1fdfffffffffffffffffffffffffffffffffffffffdffd679808, 0xd803f00e0c71200, 0x12007c03c0823000, 0x2400580781020200],
  [0x1004801801f803e01e02000008, 0x2008003200f007803c04040008, 0x8000011005c014006003008000008, 0x80060010008000000000008, 0x1fffffffffffffffffffffffffffffffffffffffffb7e3e9a208, 0x9c05ff03fe03f01cfc21200, 0x12903fc17f807e01818e0000, 0x405207f80ff00fc0301022008],
  [0x802404d01fe01f80601000000, 0x401e03600f807e01f807e00c00040008, 0x402601f007e01f00fc01804000008, 0x400f006c01a003807004000008, 0x3801e0070018006006000000008, 0x100140060010006000000000008, 0x8, 0x1fffffffffffffffffffffffffffffffffffffffff7fe3e31008],
  [0x400a20e18c2fe1ffc1ffc1fe09e7fc1822008, 0x801401c31c1fc1ff03ff03fc13c038d020008, 0x80280383f81fe07fe07f80780301080008, 0x500703781fc07fc1ff00f00603000008, 0x200f037017807781fe02e00602040008, 0x1603e03c03c01f007e01f801c00804000008, 0xc03c03803c01f007c01f003801004000008, 0x801803803801f007801e007001000000008],
  [0x1801003801e007801c00e001000000008, 0x40000000030020020020018004001000c000000000008, 0x200200100040010008000000000008, 0x200100000010000000000000008, 0x1fffffffffffffffffffffffffffffffffffffefff7fefc61008, 0x200c30e3ce3fc3ff1fff1ffcefcdfe038d0a0008, 0x601c21e3dc3f83fc1ffc3ff8df82fc5301000008, 0xe03c23c3f83f83f81ff87ff03f06380201000008],
  [0xc03c0783f83f03f01ff07fe17e00700e02000008, 0xc0580f03f03e03f01fe07fc1fc00e00604040008, 0x101b03e03e03e01fc07f81f802e00c00000008, 0x60181e03c03c03803801f007e01f001801000000008, 0x20100e03c03803003801f007c01e003001000000008, 0x1c03803003003801e007801c002003000000008, 0x1803803002003801c0070018006000000000008, 0x1803002002003001c0060010006000000000008],
  [0x8, 0x1ffffffffffffffffffffffffffffffffffdffefff7fce8c0008, 0x410e38e3fc3f63ffdfff7ff9ffc23c5301080008, 0x100c01e39c3fc3f83ff1ffe7ff17f82380201000008, 0x301c03c3bc3f83f03fe1ffc1fe1ff00300202040008, 0x703c07c3f83f03f03fc1ff83fc01e00200e00040008, 0x703c0f83f03f03e03f81ff07f803c00601c04000008, 0x707c1f03f03e03c03f01fe07f017800e00804000008],
  [0x605c1f03e03c03c03c01fc07e017801c00004000008, 0xc0e0701c03803803003801f007c01e002000000000008, 0x80e0701c03803002003801e007801c006000000000008, 0x80c0601803002002003801c007001800e000000000008, 0x808060180300000200300180060010000004000000008, 0x800040100200000200200180040010000000000000008, 0x40000000100000000200200100000010000000000000008, 0x1fffffffffffffffffffffffffffffff7ffdffeffe738d060008],
  [0x618c3f83f63ffbffdffe7ff90f82380603080008, 0x200e11c3f83e83fe3ff9ffc3ff10f00300602040008, 0x40601e13c3f83f03fc3ff1ff87fe00e00200e00000008, 0xc0e03e1783f83e03f83fe1ff007c10c00600004000008, 0xc0e07c1f83f03e03f03fc1fe00f801801e01000000008, 0xc0e07c1f03e03e03e03f81fc01f003801801000000008, 0xc0e0781e03e03c03803f01f803e007800001000000008, 0xc060781e03c03803803e01f007e00f000000000000008],
  [0x80c0601803003002003801e0078010000000000000008, 0x80c0601003002002003001c0070010000000000000008, 0x808040100200000200300180060010000000000000008, 0x808040000200000000200100040010000000000000008, 0x8, 0x1fffffffffffffffffffffffffffdfff7ffd0fce3c4309000008, 0x41f83f63ffbffbff9ffe03f00f00e00e00000008, 0x300c1f03e83fe3ff3ff1ffc03e00e01e00c04000008],
  [0x80701c1f03d03fc3fe3fe1ff803c01801e00004000008, 0x80f03c1f03e03f83fc3fc03f003803801c01000000008, 0x80f07c1f03c03f03f83f807e006007800000000000008, 0x80f0781f03c03e03f03f00fc00e00f002000000000008, 0x80e0781e03c03c03e03e01f801e00e002000000000008, 0x80e0701c03c03803c03c01f003e000000000000000008, 0x80c0601c03803003803801f007c010000000000000008, 0x401002002002003001c0020000000000000000008],
  [0x200000200200180000000000000000000008, 0x100000000000000000000008, 0x1ffffffffffffffffffffffffbffdfff07f81f80780600000008, 0x781f63ffbffbff3ff81fc03e07e00e00000000008, 0x20781e83fe3ff3fe3ff01f807c0f801c01000000008, 0xc060701d03fc3fe3fc3fe01f00f80f802001000000008, 0xc0e0701a03f83fc3f81fc03e01e00f002000000000008, 0xc0e0701c03f03f83f03f807c03e00e002000000000008],
  [0xc0e0701803e03f03e03f00f007c000000000000000008, 0xc0e0701803c03e03c03e01f0078010000000000000008, 0xc0c0701803803c03803c01f0070010000000000000008, 0x80c0601803803803003801f0060010000000000000008, 0x8080401803003002003801e0000000000000000000008, 0x200000000000000000000000008, 0x1fffffffffffffffffffffbffbffc7fe0ff03f00600e00000008, 0xe07b1ffbffbff3ff0ff03f83fc07801c01000000008],
  [0xc0741fe3ff3fe3fe0fe07f07e00f800000000000008, 0x80c0681fc3fe3fc3fc0fc0fe07e010002000000000008, 0x8080501f83fc3f83f83f81f007e010000000000000008, 0x8080201f03f83f03f03f01f0078010000000000000008, 0x8080401e03f03e03e03e01f0020010000000000000008, 0x8080001c03e03c03c03c01f0000000000000000000008, 0x8080001c03c0380380380180008000000000000000008, 0x808000180380300300380100000000000000000000008],
  [0x8000100300200200380040000000000000000000008, 0x100200000200300000000000000000000000008, 0x1ffffffffffffffffffbffbffbff8ffc1fe07800e00000000008, 0x80ec7fdffbff3ff3fe3fe1ff07e00f000000000000008, 0x80d07f1ff3fe3fe3fc3fc1f007e000002000000000008, 0xa07e1fe3fc3fc3f83f81f007c010000000000000008, 0x407c1fc3f83f83f03c01f0000000000000000000008, 0x80781f83f03f03e03801e0000000000000000000008],
  [0x701f03e03e03c0380180000000000000000000008, 0x701e03c03c0380380000000000000000000000008, 0x601c0380380300380000000000000000000000008, 0x40180300300200380180000000000000000000008, 0x40100200200200000100000000000000000000008, 0x200200000000000000000000000008, 0x1fffffffffffffffbffbffbff3ff1ff83e007800000000000008, 0xd8ff7fdff3ff3fe3fc3fc1f007c000000000000000008],
  [0xa0fc7f9fe3fe3fc3f83801f0000010000000000000008, 0x40f87f1fc3fc3f83f03801e0000000000000000000008, 0x80f07e1f83f83f03c03801c0000000000000000000008, 0xe07c1f03f03e0200380000000000000000000000008, 0xc0781e03e03c0200300000000000000000000000008, 0x80701c03c0380200000000000000000000000000008, 0x8060180380300200080000000000000000000000008, 0x8040100300200200000000000000000000000000008],
  [0x200000200000000000010000000000000008, 0x1ffffffffffffdffbffbff3fe3fe1f803e008000000000000008, 0x58feff7f9ff3fe3fc3f83801f0000010000000000000008, 0x20f8fe7f1fe3fc3f83f0380000000000000000000000008, 0x40f0fc7e1fc3f83f0200300000000000000000000000008, 0xe0f87c1f83f03e0200200000000000000000000000008, 0xc0f0781f03e0000200000000000000000000000000008, 0x80e0701e03c0000000000000000000000000000000008],
  [0xc0601c0380100000000000000000000000000000008, 0x8040180300200000000000000000000000000000008, 0x100200000000200000000010000000000000008, 0x1ffffffffff7fdffbff3fe3fc3c01f0040000000000000000008, 0xc7efefe7f9fe3fc3f8200380000000000000000000000008, 0x1078fcfc7f1fc3f83f0200300000000000000000000000008, 0x70f8f87e1f83f0000200000000000000000000000000008, 0x60f0f07c1f03e0000000000000000000000000000000008],
  [0x40e0e0781e0000000000000000000000000000000000008, 0xc0c0701c0000000000000000000000000000000000008, 0x808060180100200000000000000000000000000000008, 0x40100200000000000100000000000000000000008, 0x1fffffffeff7fdff3fe3fc300380000000000000000000000008, 0x31f7efcfe7f1fc3f8000200000000000000000000000000008, 0x1c7cf8fc7e1f83f0000000000000000000000000000000008, 0x1878f0f8001f0000000000000000000000000000000000008],
  [0x1070e0f078000000000000000000000000000000000000008, 0x60c0e000000000000000000000000000000000000000008, 0x4080c020080100200000000000000010000000000000008, 0x8000000000000000000000000000000000000000008, 0x1fffffefeff7f9fe3fc3f8200000000000000000000000000008, 0x23df7cfcfc7e1f83f0000000000000000000000000000000008, 0x31e78f8f87c1f0000000000000000000000000000000000008, 0x21c70f00078000000000000000000000000000000000000008],
  [0x1860e00000000000000000000000000000000000000000008, 0x1040c00000080100200000000000000000000000000000008, 0x800000000000000000000000000000000000000000008, 0x1ffff7efefe7f1fc3f8000200000000000000000000000000008, 0x3bde7cf8f87c1f0000000000000000000000000000000000008, 0x239c78f00000000000000000000000000000000000000000008, 0x31870000000000000000000000000000000000000000000008, 0x21060000000080100200000000000000000000000000000008],
  [0x40000000000000000000000000000000000000000000008, 0x1ffdf7efcfc001f8000000000000000000000000000000000008, 0x1bb9e78f00078000000000000000000000000000000000000008, 0x331c70000000000000000000000000000000000000000000008, 0x221860000000000100200000000000000000000000000000008, 0x1000000000000000000000000000000000000000000000008, 0x3fbdf7cf80000000000000000000000000000000000000000008, 0x5b39c70000000000000000000000000000000000000000000008],
  [0x1231800000000000100200000000000000000000000000000008, 0x20000000000000000000000000000000000000000000000008, 0x3b81e08000000000000000000000000000000000000000000008, 0x5030800000000000000200000000000000000000000000000008, 0x220000000000000000000000000000000000000000000000008, 0x800000000000000000000000000000000000000000000000000]
]

private def inclusionRow24 : List (List ℕ) := [
  [0, 0, 0xfffffffffffffffffffffffffffffffffffff81ff0078030104498, 0, 0x3f00804010020060033f1bfffffffffffffffff93ff06f8070104488, 0, 0, 0xf008180c0300e00ffc7fffffffffffffffffffffffff0ff80f030cd28],
  [0x818000, 0, 0x438381c0f01ff1fffffffffffffffffffffffffffff3ff83f070c928, 0x80e08000, 0x803000000, 0x80000000000c004008000008, 0x838385c1703ffffffffffffffffffffffffffffffff7ff97f3f18908, 0x403e0611000],
  [0x581c01200, 0x4000a00e03000000, 0x40008004400f003004000008, 0x1000000060000004000000008, 0x103978bc3ffffffffffffffffffffffffffffffffffffffbfffe79808, 0xd803f00e0c71000, 0x12007c03c0823000, 0x2400580781020200],
  [0x10052016003b807e01e02000008, 0x2002000c806f007803c04040000, 0x40080006c0160074006003008000008, 0xa000a00100030008000000000008, 0x207af9fcffffffffffffffffffffffffffffffffffffffff7ededa208, 0x127017fc03fe03f01c2ca1208, 0x4a00ff017f807e01818e0008, 0x9001fe02ff00fc0301022000],
  [0x12101b405de03f80601000000, 0x1400700c601bc01b807f807e01c00040008, 0x800700cc017c017007e00fc01804000008, 0x10006005800bc00b0078003807004000008, 0x4002002800f801f00180070006006000000008, 0x8005000a00080070004000000000008, 0x20000000000000060000000000000008, 0x40fdfbfdfffffffffffffffffffffffffffffffffffffff7febe31008],
  [0x1020c06306fc1ffb07ff01fe09e2fcd862200, 0x2002001c0c60df81ffc0ffc03fc13c078d022008, 0x4005003810c0bf81ff81ff807f80781f01080008, 0x800a007021c07701ff01ff01ff00f02601000008, 0x400a003806601de01de03fe03e00602040008, 0x3005807803c03e00fc01fc01f807f807c00804000008, 0x100d803803e00f801fc01f007f00f801004000008, 0xb003803c007801f801e007e007001000000008],
  [0x20030010007801f801c007c00e001000000008, 0x800c004003000e001c0010007000c000000000008, 0x18008004001000c000c00000070008004000000008, 0x10000000000080040010008000800000060000000000000008, 0x81fbfffffffffffffffffffffffffffffffffffffffefff7fefc61008, 0xc1838c3fe0ffb07ffc7ff2efcdfe538d0a2008, 0x40c387183fe0ff40fff0ffe4df82fc5301080008, 0x800c08707383fc0ff81ffe1ffc03f07f80201000008],
  [0x1801c00f07703f80ff01ffc1ff817e0c701200000008, 0x3803c01e07e03f80fe01ff81ff03fc00e04600040008, 0x3002c03c03e03f00fc01ff01fe07f802e00c00000008, 0x700b01f00f807803c00f801fc01f807f001801000000008, 0x601701f00f007003c00f801f801f007e003001000000008, 0x600601e00e007003800f801f001e003c002003000000008, 0x200400600e006003800f001f001c0078006000008000008, 0x4008004003800f001e00180070006000000000008],
  [0x20000100000000040020008001800000060000000000000008, 0x20008001000000040000000000000008, 0x8, 0x3ffffffffffffffffffffffffffffffffffffff7ffefff77cd8e2208, 0x1800e107f83fd8fffcfffdffe7ffc23c0301082008, 0x1060e307f03fa0fff1fff9ffc37f82380203000008, 0x1010e0c707f03f40ffe1fff07f87ff00300202000008, 0x1003001e0ce07f03f80ffc1ffe0ff061e02200200040008],
  [0x3007003c0de07e03f00ff81ffc1fe003c00600400000008, 0x3007007c0fc07c03f00ff01ff81fc017800e00804000008, 0x300500f80f807c03e00fc01ff01f8037801c00004000008, 0x300a01e01e00f007003800f801fc01f000e002000000000008, 0x300601e01e00e006003800f801f801e003c006000000000008, 0x300e01c01c00c006003800f001f001c005800e000000000008, 0x200e01c01c00c004003800e001e00180030000004000000008, 0x200c018018008004003000e001c0010007000c000000000008],
  [0x2008008018008004002000c001800000070000000000000008, 0x3ffffffffffffffffffffffffffffffffffdfff7ffe7fe5f8b060008, 0x1c00fe07f63ffefffdfff9ffe10f80380601080008, 0x1840fe07e83ff8fff9fff0ffc10f00300e02040008, 0x1810c0fc07d03ff0fff07fe1ff800e00200e04040008, 0x2003801c0fc07a03fe0ffe0ffc01f010c00600c04000008, 0x1006007803c0fc07c03fc0ffc1ff803e001800e00804000008, 0x100600f80780fc07803f80ff81ff007c003801c00000000008],
  [0x100601f00f80f807803e00ff01fe00f8007801801000000008, 0x100401f01f00f007803c00fe01fc00f800f000000000000008, 0xe01c01c00e006003800f801f801e0010000000000000008, 0x200c01801c00c004003800f001f001c0070000000000000008, 0x200c018018008004003800e001e00180070000000000000008, 0x200c018010008004003000c001c00100070000000000000008, 0x2008010010000004002000c001800000030000000000000008, 0x20080100000000040000008001000000020000000000000008],
  [0x8, 0x3ffffffffffffffffffffffffffffffdfffdfff7ffcefc3305000008, 0x1801fc0fec7ffbffefff9fff80fc00f00f00602040008, 0x1001f80fd07fe3ffcfff0fff00f800e01e00e00000008, 0x101f80fa07fc3ff8ffe1ffe00f001c01e01004000008, 0x300301f00f407f83ff0ffc00fc00e003801e01000000008, 0x200700701f00e807f03fe0ff801f801c007801801000000008, 0x200f00f01f00f007e03fc0ff003f003800f000001000000008],
  [0x200f01f01f00e007c03f80fe007e007800e002000000000008, 0x200f01e01f00c007003f00fc007c00f800c002000000000008, 0x200e01e01e008007003e00f800fc01f0008006000000000008, 0x200c01800000c004003800f001f00000070000000000000008, 0x2008010000008004003000e001e00000000000000000000008, 0x10000000004003000c001c00000000000000000000008, 0x20008001800000000000000000000008, 0x8],
  [0x3ffffffffffffffffffffffffffefffdfffdffe7ff80784609000008, 0x1f01fd8fff7ffbffcfff807f00f807e01e00c00000008, 0x1f01fa0ffc7ff3ff8fff007e01f00f801e00004000008, 0x1e01f40ff87fe3ff0ffe007c03e00f803c01000000008, 0x201e01e80ff07fc3fe01fc0078078007802000000000008, 0x300601c01d00fe07f83fc03f801f00f800f002000000000008, 0x300e01c01a00fc07f03f807f003e01f8004002000000000008, 0x300e01c01400f807e03f00fe007c01f8010000000000000008],
  [0x300e01c00800f007c03e00fc00fc01c0010000000000000008, 0x300e01c01000e007803c00f801fc0180030000000000000008, 0x300c01c00000c007003800f801f80100070000000000000008, 0x8000010008004003000e000400000000000000000000008, 0x10000004002000c000000000000000000000000008, 0x8000000000000000000000000008, 0x3fffffffffffffffffffffffbffefffdfff9ffc13f00e00600000008, 0xf01fb1ffefff7ff3ffc0ff007e0ff00f801c00000000008],
  [0xe01f41ff8ffe7fe3ff80fe01fc1f800f802001000000008, 0xe01e81ff0ffc7fc3ff00fc03f81f801f002000000000008, 0xc01d01fe0ff87f81fe00f807e00f801e002000000000008, 0x200c01a01fc0ff07f03fc01f00fc01f0000000000000000008, 0x200801401f80fe07e03f80fe01fc00e0010000000000000008, 0x200800801f00fc07c03f00fc01fc0180000000000000000008, 0x200801001e00f807803e00f801fc0000010000000000000008, 0x200800001c00f007003c00f801f80000000000000000000008],
  [0x200800001c00e006003800f801800080000000000000000008, 0x200800001800c004003800f001000000000000000000000008, 0x20008000000000000000000000000008, 0x3ffffffffffffffffffff7ffbffe7ff9bff07f807c00e00800000008, 0x300fb1ffdffeffe7ff0ff80fe07fc1f800f800001000000008, 0x300f41ff1ffcffc7fe0ff00fc1ff81f8010002000000000008, 0x200e81fe1ff8ff87fc0fe0ff81fc01f0010000000000000008, 0x200d01fc1ff0ff07f80fc0ff01fc01e0010000000000000008],
  [0xa01f81fe0fe07f01f80f801fc0000010000000000000008, 0x401f01fc0fc07e03f00f801f80000000000000000000008, 0x801e01f80f807c03e00f801e00000000000000000000008, 0x1c01f00f007803c00f800000000000000000000000008, 0x1c01e00e007003800f800000000000000000000000008, 0x1801c00c006003800f000000000000000000000000008, 0x10018008004003800e001800000000000000000000008, 0x100000000040030000001000000000000000000000008],
  [0x3ffffffffffffffffefff7ffbffcfff07fe0fc007801000000000008, 0x3d8ffdffdffcffe7fe0ff0ffc1fc01f8000002000000000008, 0x3a0ff1ff9ff8ffc7fc0fe0ff81fc01f0010000000000000008, 0x340fe1ff1ff0ff85f80fc0f801fc0000000000000000000008, 0x280fc1fe1fe0ff07f03f80f801f00000000000000000000008, 0x100f81fc1fc0fe07e03800f800000000000000000000000008, 0x200f01f81f80fc07c03800f000000000000000000000000008, 0xe01f01f00f807803800e000000000000000000000000008],
  [0xc01e01e00f007003800c000000000000000000000000008, 0x801c01c00e0060038000000000000000000000000000008, 0x801801800c0040038002000000000000000000000000008, 0x80100100080040030000000000000000000000000000008, 0x40020000000000000040000000000000008, 0x3fffffffffffffdffefff7ff3ff8ffe0fe01f8008000000000000008, 0x763feffdff9ffcffc7fc3fe0f801fc0000010000000000000008, 0x683f8ff9ff1ff8ff87f83fc0f801f80000000000000000000008],
  [0x503f0ff1fe1ff00007f03800f801f00000000000000000000008, 0x203e0fe1fc1fe0fe00003800f000000000000000000000000008, 0x403c0fc1f81fc000040038000000000000000000000000000008, 0x380f81f01f8000040030000000000000000000000000000008, 0x300f01e01f0000040020000000000000000000000000000008, 0x200e01c01e0000040000000000000000000000000000000008, 0xc01801c0000040008000000000000000000000000000008, 0x80100180080040000000000000000000000000000000008],
  [0x100000040000008000000000040000000000000008, 0x3ffffffffffdffdffeffe7fe3ff0ffc1fc0100000000000000000008, 0x647fbfeff9ff9ff8ff87f83fc0f800000000000000000000000008, 0x507e3fcff1ff1ff0ff07f03800f000000000000000000000000008, 0x207c3f8fe1fe0000fe04003800e000000000000000000000000008, 0x40783f0fc1fc000000040030000000000000000000000000000008, 0x703e0f81f8000000000020000000000000000000000000000008, 0x603c0f01f0000000000000000000000000000000000000000008],
  [0x40380e01e0000000000000000000000000000000000000000008, 0x300c01c0000000000000000000000000000000000000000008, 0x20080180080080000000000000000000000000000000000008, 0x100000000000000000001000000000000000000000008, 0x3fffffffeffdffdffcffc7fc3fe0f801fc0000000000000000000008, 0x47f7fbfcff9ff1ff0ff07f03800f000000000000000000000000008, 0x7c7f3f8ff1fe000000040038000000000000000000000000000008, 0x20787e3f0fe000000000040020000000000000000000000000000008],
  [0x707c3e0fc000000000000000000000000000000000000000000008, 0x60783c0f8000000000000000000000000000000000000000000008, 0x4070380f0000000000000000000000000000000000000000000008, 0x6030000000000000000000000000000000000000000000000008, 0x4020000080080080000000000000000000040000000000000008, 0x8, 0x3fffffbfeffdff9ff88007f83800f800000000000000000000000008, 0x23f7f7f3fcff1fe0000fe040030000000000000000000000000000008],
  [0x3c7e7e3f8fe000000000040020000000000000000000000000000008, 0x387c7c3f0fc000000000000000000000000000000000000000000008, 0x3078783e000000000000000000000000000000000000000000000008, 0x2070703c000000000000000000000000000000000000000000000008, 0x606038000000000000000000000000000000000000000000000008, 0x404000000000080080000000000000000000000000000000000008, 0x8, 0x7fff7fbfeff9ff000000040018000000000000000000000000000008],
  [0x3bf7e7f3f8fe000000000000000000000000000000000000000000008, 0x63e7c7e3f000000000000000000000000000000000000000000000008, 0xc3c787c00000000000000000000000000000000000000000000000008, 0x838707800000000000000000000000000000000000000000000000008, 0x30607000000000000000000000000000000000000000000000000008, 0x20406000000000080080000000000000000000000000000000000008, 0x4000000000000000000000000000000000000000000000000008, 0x7f7f003fc01000000000000010000000000000000000000000000008],
  [0xfbe007e01000000000000000000000000000000000000000000000008, 0xf3c7c0400000000000000000000000000000000000000000000000008, 0x638080000000000000000000000000000000000000000000000000008, 0xc30000000000000000000000000000000000000000000000000000008, 0x820000000000000000080000000000000000000000000000000000008, 0x8, 0x1000000000000000000000000000000000000000000000000000000],
  [0xe00000000000000000000000000000000000000000000000000000008, 0x400000000000000000000000000000000000000000000000000000000]
]

private def inclusionRow26 : List (List ℕ) := [
  [0, 0, 0x1ffffffffffffffffffffffffffffffffffffe27fe0278010104498, 0, 0x7fe00100080020008006000c078ff7fffffffffe6ffe0278070104488, 0, 0, 0x1fe0010030018006003800e1f1f9ffffffffffffffe6ffe07f80f030cd28],
  [0x818000, 0, 0x807007003801e007bf1e3ffffffffffffffffffefffe1ff83f070c928, 0x80e08000, 0x803000000, 0x800000010001c004008000000, 0x100700700b802e00fffffffffffffffffffffffffffff7ff97f1f18908, 0x403e0610200],
  [0x581c01200, 0x8000a00e03000000, 0x40002001c800c007004000008, 0x100000000000080010000000000008, 0x200702f017807fffffffffffffffffffffffffffffffffffbff3e39808, 0x9b003f00e0c13000, 0x24007c03c0821000, 0x4800580781020200],
  [0x4000d80177007e01e02000000, 0x80013200ee01f803c04040000, 0x20000002280078015001c0016007008000008, 0x4000400220000001000100018000000000008, 0x400f05f03f81ffffffffffffffffffffffffffffffffffffffede7b208, 0x1000127007bb007fc03f01c2ce1200, 0x200004a00ff402ff007e0181862200, 0x90017f805fe00fc0303022008],
  [0x120006d00bbc03f80601040008, 0x1000a001c021c00c401bc01fe00ff007e01c000c0008, 0x4002800180188017c01dc01fc00fc03804000008, 0x100030031800bc01a801f001b80700c000008, 0x10008002e000f001e001e001e001e006000000008, 0x2000000020012000e001c001e001c000008000008, 0x100040008000000100010000800180010000000000000, 0x801f0bf07f83ffffffffffffffffffffffffffffffffffff7febeb3008],
  [0x200210826fc1ffb01ffc03fc09e2fcd822208, 0x1803100df81ff40bff007f813c078d0a2008, 0x10003004301bf01fe81ffe00ff00781f01080000, 0x400200070086037601fd01ffc03fe00f02605000008, 0x8005000e010c026601de00ff807fc03e0060a000008, 0x6002801e013803f803f801fc01fe01ff007c00804000008, 0xc005803c003803f003f801f801fc01fe01f801004000008, 0xc00b0038007003e0037801f801f001fc017005000000008],
  [0x2000800600360027801f001f001f801e001000000008, 0x20010004000001c003c003c001c0018001e001c000000000008, 0x800000000038001c00180018001e0008004000000008, 0x1000000000010000800100000001c0010000000000008, 0x8, 0x1003f17f0ff87ffffffffffffffffffffffffffffffffdfff7fefc61008, 0x3001bf03ffb07ffc1ffc5df8dfe53810a2008, 0x6103ff03ff40fff03ff89bf02fc5301000008],
  [0x180c303fe03fe81ffe07ff107e07f80201000008, 0x800381c603fe03fd01ffc0ffe02fc1c701200000008, 0x20018007018e03fc03fe01ff81ffc07f800e04600000008, 0x2001000f011c01f803fc01ff01ff80ff002e00c00000008, 0x1000800f803c01b003f003f801fc01fe00fe001801000000008, 0x3001401f003801f003e003f801f801fc01fc003001000000008, 0x7002c01e007801e003e003f001f001f80078012003000000008, 0x6004c01e007001c001e003f001e001f000f0006002008000008],
  [0x60008010006001c001e003e001c001e001e0006000000000008, 0x8004004001000400180030003800100018001c0000000000000008, 0x800800200100040018002000300000001800180010000000000008, 0x800000400000000010002000200000001800100010000000000008, 0x2000200000001000000010000000000008, 0x2007f2ff1ff8fffffffffffffffffffffffffffffdfffdfff7fcd8e2208, 0x38007f03ff63fffcfffd7ff9fff923c0301080008, 0x3000fe03fe83fff1fff87ff06ff12380203000008],
  [0x2101fe03fd03ffe1fff09fe0ffe00300202040008, 0xc00301fc03fa03ffc1ffe1bfc1c3c02200200040008, 0x4001c00701bc03f403ff81ffc1ff8007810600400000008, 0x4003c00e01bc03f803ff01ff81ff002f000e00800000008, 0x4007801e01b803f003fe01ff01fe006f001c00004000008, 0x2007c01f003801c003e003f801fc01fc001c002003000000008, 0x4004007c01e007001c003e003f001f801f80038002000000000008, 0xc00a007801c007001c003e003e001f001f0003000e000000000008],
  [0xc006007801c006001c003c003e001e001e0016000e004000000008, 0xc00e0070018004001c003c003c001c001c000e0014004000000008, 0x80020070018004001c0038003800180018000e0000000000000008, 0x800800400000000010000000200000001000000000000000000008, 0x8, 0x400ff5ff3ff9fffffffffffffffffffffffffdfffdfffd7fe5f8b020008, 0x7f01ff63fffbfffdfff9fff821f00380603002008, 0x7f01fe83ffe3fff9fff1bff021e00300e02000008],
  [0x7e01fd03ffc3fff07fe1ffe001c00200e04040008, 0x807e01fa03ff83ffe0ffc107c021800600404000008, 0x6001807c01f403ff03ffc1ff800f8003000e00804000008, 0xe003803c01e803fe03ff81ff009f0007001c00004000008, 0x1e007803c01d003fc03ff01fe01be000f001801000000008, 0x3e00f003c01e003f803fe01fc01be001e001001000000008, 0xf007801e004001c003e003f801f80078002000e000000000008, 0x800e007801c0040018003e003f001f000f0006000c004000000008],
  [0xe00700180040018003c003e001e000e000e0000000000000008, 0x800c006001800400180038003c001c001c001e0010000000000008, 0x800c00600100040018003800380018001800060010000000000008, 0x800c006000000400180030003000100018000c0000000000000008, 0x800800000000040010002000300000001800180000000000000008, 0x801ffbff7ffbfffffffffffffffffffffdfffdfffdfff87fc3f05040008, 0x1fc07fb1fffbfffbfff9fff883f001e00f00e02080008, 0x1f807f41ffe3fff3fff0fff083e001c01e00e04040008],
  [0x1f807e81ffc3ffe1ffe1ffe003c003801e01c04000008, 0x1f007d01ff83ffc3ffc00fc0838007000e01804000008, 0x401f007a01ff03ff83ff801f8007000f001c00000000008, 0xc01e007401fe03ff03ff003f000e001f000801000000008, 0x1c01e006801fc03fe03fe007e001e001e002000000000008, 0x3c01e005001f803fc03fc00fc003e0018002000000000008, 0x7c01e006001a003f803f800fc007c0010006000000000008, 0xe0070000006001c003e003f001f0018001e0000000000000008],
  [0xc00c0060000000001c003c003e001e0018001c0010000000000008, 0x800c004000000000180038003c001c001800000010000000000008, 0x800000000000018003000380018001800000000000000000008, 0x10003000300010001800000000000000000008, 0x2000200000001800000000000000000008, 0x8, 0x1003ff7fffffffffffffffffffffffbfffdfffdfff9fff1ff87e09000008, 0x7e01fec7ffdfffbfff3fff807f003e027c01e00e00040008],
  [0x7e01fd07ff1fff3ffe3fff007e003c01f801e01004000008, 0x7c01fa07fe1ffe3ffc3ffe007c00f801f003c01000000008, 0x7c01f407fc1ffc3ff801fc007801f001f003801000000008, 0x7801e807f81ff83ff003f800f003e001e000001000000008, 0x7801d007f01ff03fe007f001e007e001c002000000000008, 0x7001a007e01fe03fc00fe007c007e0038000000000000008, 0x60014007c01fc03f801fc00fc007c0020002000000000008, 0x40008007001f803f001f801fc00780020000000000000008],
  [0x10003001f003e003f801f800c00060000000000000008, 0x18004001c003c003e0000001800020000000000000008, 0x400180038003c0000001000000000000000000008, 0x18003000380010000000000000000000000008, 0x10002000300000000000000000000000000008, 0x200000000000000000000000000008, 0x7ffffffffffffffffffffffbfffbfffcdff9fff03fe13f05602000008, 0x7fb1fff7ffdfff3fff00ff007e09fc01f001e00004000008],
  [0x7f41ffc7ff9ffe3ffe00fe007c03f801f003c01000000008, 0x7e81ff87ff1ffc3ffc00bc007807e002f002000000000008, 0x7d01ff07fe1ff807f800f807f007e003c002000000000008, 0x7a01fe07fc1ff00ff001f00fc003e0020002000000000008, 0x7401fc07f81fe01fe003e01fc007c0020000000000000008, 0x6801f807f01fc03fc007c01fc00f00020000000000000008, 0x5001f007e01f803f803f801fc00800020000000000000008, 0x2001e007c01f003f003f801f801800040000000000000008],
  [0x4001c007801e003e003f801f001800080000000000000008, 0x18007001c003e003f001e001800000000000000000008, 0x400100040018003800380000001800000000000000000008, 0x400000000010003000000000001000000000000000000008, 0x2000200000000000000000000000000008, 0x7ffffffffffffffffffdfffbfffbfff9bff0dfe02f803e00800000008, 0xfec7ffdfff7ff9fff03fe00fe07fc0fe001f002001000000008, 0xfd07ff1ffe7ff1ffe03fc00fc0ff807e003e002000000000008],
  [0xfa07fe1ffc7fe1ffc020000f81fc007e003c002000000000008, 0xf407fc1ff87fc0ff803f000001fc00fc0020000000000000008, 0xe807f81ff07f81ff006003f801fc01800020000000000000008, 0xd007f01fe07f01fe00e003f801f800000000000000000000008, 0xa007e01fc07e01fc01e003f801f000800000000000000000008, 0x4007c01f807c01f803e003f801e000800000000000000000008, 0x8007001f007801f003e003f8000001000000000000000000008, 0x7001e007001e003e003f0000000000000000000000000008],
  [0x7001c006001c003e003e0000000000000000000000000008, 0x60018004001c003c003c0000000000000000000000000008, 0x10002000000000000000000000000000000008, 0x7fffffffffffffff7ffdfffbfff2cff17fe03fc01f001000000000008, 0xfc8fff7ffdffe7ff9ffe03fc00fc1ff807e0020002000000000008, 0xfa0ffc7ff9ffc7ff07fc03f83ff81fc00fc0020000000000000008, 0xf40ff87ff1ff87fe040003f03f801fc00f80020000000000000008, 0xe80ff07fe1ff07fc040000003f801f801800020000000000000008],
  [0xd00fe07fc1fe07f80c0002003f001f001800000000000000000008, 0xa00fc07f81fc07f01c003c003f0000000000000000000000000008, 0x400f807f01f807e01c003c003e0000000000000000000000000008, 0x800f007e01f007c01c003c003c0000000000000000000000000008, 0xe007c01e007801c003c00380000000000000000000000000008, 0x8007801c007001c003c00300000000000000000000000000008, 0x80070018006001c003c00000000000000000000000000000008, 0x80060010004001c003800080000000000000000000000000008],
  [0x800000000040018003000000000000000000000000000000008, 0x7fffffffffffdfff7ffdfff3ffe18fe0ffc07e001f000000000000008, 0x8ffefff7ff9ffe7ff1ffc03f83ff81fc00fc0020000000000000008, 0xff8ffe7ff1ffc7fe040002003f800fc00800000000000000000008, 0x40ff0ffc7fe1ff840004003e003f801f000800000000000000000008, 0x80fe0ff87fc1ff040000003e003f0000000800000000000000000008, 0x100fc0ff07f81fe0400000004003e0000000000000000000000000008, 0x200f80fe07f01fc0400080038003c0000000000000000000000000008],
  [0x400f00fc07e0000040010003800000000000000000000000000000008, 0xe00f807c0000040010003000000000000000000000000000000008, 0xc00f00780000040010002000000000000000000000000000000008, 0x800e007001c0040010000000000000000000000000000000000008, 0xc00600180040010000800000000000000000000000000000008, 0x800400100040010000000000000000000000000000000000008, 0x40010000000200000000000000010000000000008, 0x7ffffffff7ffdfff7ff9ffe030030fc1fc007e0000000000000000008],
  [0x47feffeffe7ff9ffc7fe040003f03f800f800800000000000000000008, 0x7f8ffcffc7ff1ff840004003e003f801f000800000000000000000008, 0x7f0ff8ff87fe1ff040000003c003f0000000000000000000000000008, 0x7e0ff0ff07fc000000018003c00000000000000000000000000000008, 0x7c0fe0fe07f8000000008003800000000000000000000000000000008, 0x780fc0fc07f0000000010003000000000000000000000000000000008, 0x700f80f80000000000000000000000000000000000000000000000008, 0x600f00f00000000000000000000000000000000000000000000000008],
  [0x400e00e00000000000000000000000000000000000000000000000008, 0xc00c00000000000000000000000000000000000000000000000008, 0x800800600100000000000000000000000000000000000000000008, 0x400000000000000000000000001000000000000000000008, 0xfffffefff7ffdffe3ff02000200208018c00000000000000000000008, 0x77feffcffe7ff1ff840004000400010000000000000000000000000008, 0xc7fcff8ffc7fe0000400000006003e0000000000000000000000000008, 0x187f8ff0ff8000000000008003c00000000000000000000000000000008],
  [0x307f0fe0ff0000000000000003800000000000000000000000000000008, 0x607e0fc0fe0000000000010000000000000000000000000000000000008, 0xc07c0f80fc0000000000000000000000000000000000000000000000008, 0x180780f00f80000000000000000000000000000000000000000000000008, 0x100700e00000000000000000000000000000000000000000000000000008, 0x600c00000000000000000000000000000000000000000000000000008, 0x400800000200100000000000000000000000000000000000000000008, 0x8],
  [0xffeffe0007ff900420000000200000010800000000000000000000008, 0x1ff7fc000ffc002000040008000000020000000000000000000000000008, 0x1fe7f8ff8008000000000000000800000000000000000000000000000008, 0xc7f0010000000000000000000000000000000000000000000000000008, 0x187e0000000000000000010000000000000000000000000000000000008, 0x307c0000000000000000000000000000000000000000000000000000008, 0x60780000000000000000000000000000000000000000000000000000008, 0xc0700000000000000000000000000000000000000000000000000000008],
  [0x180600000000000000000000000000000000000000000000000000000008, 0x100400000000000100000000000000000000000000000000000000000008, 0x8, 0x2000000000000000000000000000000000000000000000000000008, 0, 0x1fc000000000000000000000000000000000000000000000000000000008, 0x8000000000000000000000000000000000000000000000000000000000]
]

private def inclusionRow28 : List (List ℕ) := [
  [0, 0, 0x3ffffffffffffffffffffffffe7ffe008f89ff804f0030104498, 0, 0xfffc000400080008000400030000c00c7df7f9bff80df0070104488, 0, 0, 0x3ffc0002000c00180018001c00070071df3ffffffbfff81ff007030cd28],
  [0x818000, 0, 0x1000e001c00380078003c078ff8fffffffffffffff85ff01f070c928, 0x80e08000, 0x803000000, 0x1000060002000c000000000, 0x2000e001c00b800b8007c0ffffffffffffffffffff87ff07f1f18908, 0x803e0610200],
  [0x581c01000, 0x20001400e03000000, 0x8800720058007004002000, 0x8000000018000000060008000000008, 0x4000e00bc017801f8bffffffffffffffffffffffffafff3ff3e39808, 0x26c007e00e0c13000, 0x49000f803c0821200, 0x12004b00781020200],
  [0x400136005dc00fc01e02002008, 0x80004c003b803f003c04040008, 0x400020001000470007001d40070007c007008080000, 0x40020000400000000c000480070008000000008, 0x8001e017c03fc07fffffffffffffffffffffffffffffffffefe79008, 0x2000127001eec01ff007e01c2ce1208, 0x400004a003dd00bfc00fc0181862000, 0x8000090005ba01ff801f80303022000],
  [0x320009b402eb007f00601040000, 0x100020001c00860098003bc017e803fc00fc01c000c0008, 0x2000500038010400310037c00ff007f001f803804000008, 0x4000a00030020c0063000b800ea007c003f00700c000008, 0x600040010000c003f8009c003e001f00078007c00e000000008, 0x80008000000310002c000c0017000780078008008000008, 0x1000000028000200000001e000600020000000000008, 0x8],
  [0x10003e02fc07fe0fffffffffffffffffffffffffffffffeffefef3208, 0x30400e9f01ffb007ff00ff013c2fcd822208, 0x200009be03ff402ffc01fe0278078d0a0008, 0x2108036e03fe807ff803fc00f01f01080008, 0x60021006ec01dd00fff00ff801e02605000008, 0x10000c004300cc8019e01bf601ff007c0060a000000, 0x200070063802e400ff003fc01ff807fc00f800804000008, 0x10004000f0043001e800ff003f801ff007f803f001004000008],
  [0x3000a000e0046003f800ef003f001fc007f006e005000000008, 0x20012000c0006003f800ce0036001f8007e007c009000000008, 0x2000200380030007c000e000f80038001e000780038000000000008, 0x20004000000000058001e000b00030001e000700030004000000008, 0x200000000000000100014000600030000e000600020000000000008, 0x20000000000000000004000000000000200018000000040000000000008, 0x200010000000000000000000008, 0x20007e05fc0ffc1ffffffffffffffffffffffffffff3ffeffefce1008],
  [0x34f80fff62fffc07ff177e5bfcd3810a2008, 0x29f80ffe82fff00ffe26fc05f8d301000008, 0x1bf00ffd03ffe01ffc41f80ff00201000008, 0x10403f700ffa03ffc03ff80bf038e01200000008, 0x18030c036600f7403ff807ff01fe041c04600000008, 0x380318026600ff803fb00ffe03fc005c08c00000008, 0xf000e0063003f800ff003fc01ff803f8003001000000008, 0x2001e000e0066003f800fe003f801ff007f0006001000000008],
  [0x10004001e001c006c003f800fe003e001fe001e0024001000000008, 0x1000a001c0038007c003f800fc003e001fc003c000c002008000008, 0x1001600180038007c0037000f8003c001f80078000c000008000008, 0x1000e0018002000700070003c000e00030001e00070000000c000000008, 0x200100020007000700038000c00020001e000600020000000000008, 0x20006000600030000c00020001c000400020000000000008, 0x1000000040006000200008000200018000000020000000000008, 0x4000fe0bfc1ffc3ffffffffffffffffffffffff7fff7ffe7fcf8e2208],
  [0x3e03efd8ffffa7ffddffe7ffe24780301080008, 0x4bc03ffa0fffe3fff99ffc1bfc24700203000008, 0x1bc03ff40fffc3fff127f83ff800600202040008, 0x3b803fe80fff83ffe06ff070f004400200040008, 0x1003b803fd00fff03ffc0ffe001e020c00400000008, 0x30033003ba00ffe03ff81ffc00bc001c00800000008, 0x700230033c00fec03ff01ff801bc003800004000008, 0x1e000c003c003e800ff003fc01ff00070004003000000008],
  [0x1f001c0018007c003f000fe003f801fe000e0004002008000008, 0x2001e003c0030007c003e000fc003f0007c000c000c000008000008, 0x4001c00380070007c003e000f8003e000f80018001c000000000008, 0x8001c00300070007c003e000f0003c001f000380008004000000008, 0x1c002000700038003c000f00038001e000380050000000000008, 0xc00100000004000600030000800020001c000000020000000000008, 0x20000000000000040004000200008000200018000000000000000000008, 0x4000000000000200010000000000000000000008],
  [0x8, 0x8001fe17fc3ffc7fffffffffffffffffffdffff7fff7ffcff8d060008, 0xf8077f63fffe3fff9fff9fffe087c0070d203002008, 0xf806fe83fff87fff1fff0effc087800600e02040008, 0x4f007fd03fff0fffe27fe1fff8007000400e04040008, 0x4f007fa03ffe0fffc2ffc1c1f0086000c00c04000008, 0x4e007f403ffc0fff83ff8003e000c001c00800000008, 0x4e007e803ff80fff03ff0027c001c003800004000008],
  [0x4c005d003ff00ffe03fe006f8003c003001000000008, 0x8001e003f600ffc03fc00ef80078002001000000008, 0x700074003f800ff003f8001e0008000c000000000008, 0x2000700048003f000fe003f0003c00180018004000000008, 0x10000002000700070003e000fc003e0003800380000004000000008, 0x2001c002000700060003e000f8003c0007000780000000000000008, 0x40000002000600060003c000f00038000e000180020000000000008, 0x800000020006000600038000e00030000e000300000000000000008],
  [0x20006000600038000c00020001e000600000000000000008, 0x8, 0x10003fe2ffc7ffcffffffffffffffffbfffdffff7ffe7ff8df030c0008, 0x1fec7fffbfffeffff3fff820fc007824e00e02080008, 0x3fd07ffe3fffcfffe2fff020f8007001c00e04040008, 0x7fa07ffc3fff8bffc3ffe000b0006003c01404000008, 0x7f407ff83fff07ff800fc020e001c003c01804000008, 0x7e807ff03ffe0fff001f8001c003c001801004000008],
  [0x7d007fe03ffc0ffe023f00038007c003001000000008, 0x7a007fc03ff80ffc027e000780078006001000000008, 0x74007f803ff00ff802fc000f80070004001000000008, 0x78007a003fe00ff002fc001f00060004000000000008, 0x50007c003f800fe001f0007800380000000000000008, 0x20007c003f000fc003e000e000700000000000000008, 0x400070003e000f8003c001e000000020000000000008, 0x70003c000f00038001e000000000000000000008],
  [0x600038000e00030000e000000000000000000008, 0x600030000c00020001e000000000000000000008, 0x400030000800020001c000000000000000000008, 0x200000000200018000000000000000000008, 0x20007fe5ffcfffcfffffffffffeffffbfffdeffe7ffc7ff0be07040008, 0x1fec5fff7fffbfffcffff207f000f809f027c00e040c0008, 0x1fd07ffc7fff3fff87ffe207e000f003e003c01c04000008, 0x1fa07ff87ffe3fff0fffc0040000e007c001c01804000008],
  [0x1f407ff07ffc3ffe0c3f820780000007c007800000000008, 0x1e807fe07ff83ffc007f020c000f8007c004001000000008, 0x1d007fc07ff03ff800fe001c001f80078000000000000008, 0x1a007f807fe03ff001fc003c001f800e0004000000000008, 0x14007f007fc03fe003f8007c001f00080004000000000008, 0x8007c007f803fc003f001fc001e00180008000000000008, 0x100068007f003f8007f001f8003c00180010000000000008, 0x300070007c003f000fc003c001e000000020000000000008],
  [0x700078003e000f80020001e000000000000000000008, 0x400070003c000f000200000000200000000000000008, 0x600038000e000200000000000000000000000008, 0x600030000c000200000000000000000000000008, 0x4000200008000200000000000000000000000008, 0x200000000000000000000000008, 0x4000ffebffdfff8fffffffbfffeffffafff91bfc7df87fe05e0e040008, 0x1ff23fff1fff7bff3fffc1ffe007e020f00fe003c01004000008],
  [0x1fe83ffc7ffe7ffe3fff801fc007c00fe007c007801000000008, 0x1fd03ff87ffc7ffc3fff00100007801f8007c007001000000008, 0x1fa03ff07ff87ff831fe00100000001f800f8000001000000008, 0x1f403fe07ff07ff003fc00300004001f000f0004000000000008, 0x1e803fc07fe07fe007f8007001f8001f00180000000000000008, 0x1d003f807fc07fc00ff000f001f8003e00080000000000000008, 0x1a003f007f807f801fe001f001f8003c00080000000000000008, 0x14003c007f007f003fc003f001f8006000100000000000000008],
  [0x80038007e007e003f8007f003f000e000200000000000000008, 0x100018007c007c003f800fe003e001e000400000000000000008, 0x18002000700078003e000f000200000000000000000000000008, 0x2000600070003c0000000200000000000000000000000008, 0x40006000380004000000018000000000000000000008, 0x4000300000000000010000000000000000000008, 0x200000000200000000000000000000000008, 0x8001fff7ffcfff87ff7fffbfffe7fff3fff016f803f067c09e04000008],
  [0x11fff9fff0ffe7fff3fff8fffc207c02fe007c007801000000008, 0x1ffe3ffe5ffc7ffe3fff00100004001f800bc004000000000008, 0x81ffc3ffc7ff87ffc0080001001fc001f800f0004000000000008, 0x101ff83ff87ff04ff80080000001fc003f00080004000000000008, 0x201ff03ff07fe01ff0018000000008003e00180000000000000008, 0x401fe03fe07fc03fe00380002001f000fc00380000000000000008, 0x801fc03fc07f807c0007800fc003f001e000000000000000000008, 0x1001f803f807f007c000f800fc003e0002000000000000000000008],
  [0x2001f003f007e007c001f800fc003c0006000000000000000000008, 0x4001c003e007c007e003f800fc0038000e000000000000000000008, 0x80018003c0078007c003f800fc00200010000000000000000000008, 0x1800380070007c003f000f800200000000000000000000000008, 0x8001000200060007000380004000000000000000000000000000008, 0x8000000000040006000000000000000000000000000000000000008, 0x4000000000000000000000000000000000000008, 0x10003ffefffcfff0fff7fffbfffc7ffe146000cf007c003c00000000008],
  [0x8fffdfff9ffe7ffe7ffe3fff00100207801f800b8004000000000008, 0xfff1fff3ffc7ffc7ffc0080001001fc000f800f0004000000000008, 0xffe1ffe3ff81ff87ff80080000001f8003f00000000000000000008, 0xffc1ffc3ff03ff0040000000fe003f8002000080000000000000008, 0xff81ff83fe07fe00c000000002003f0002000000000000000000008, 0xff01ff03fc07fc01c000000004001e001e000000000000000000008, 0xfe01fe03f8070003c0002000f80020001e000000000000000000008, 0xfc01fc03f0070007800040007800200000000000000000000000008],
  [0xf801f803e00700078000c000f000200000000000000000000000008, 0xf001f003c00700078001c000e000200000000000000000000000008, 0xe001e00380078007c003c000c000200000000000000000000000008, 0x8001c00300070007c003c0008000200000000000000000000000008, 0x18002000700078003c0000000000000000000000000000000008, 0x40004000000000000000000000000000000000000008, 0x11ffefff8fff0fff03ff007f8808008400188006c000000000000000, 0xefffdfff1ffe1ffc07fc008000100008002100080000000000000008],
  [0x18fff9ffe3ffc1ff8040000800000000c003e00000000000000000008, 0x30fff1ffc3ff8100004000000002003f8000000080000000000000008, 0x60ffe1ff83ff0700004000000000003f0002000000000000000000008, 0xc0ffc1ff03fe030000000000000400200000000000000000000000008, 0x180ff81fe03fc05000000002000f800200000000000000000000000008, 0x300ff01fc03f8010000000000000000200000000000000000000000008, 0x600fe01f80200000002000000000000000000000000000000000000008, 0xc00fc01f00200000004000380000000000000000000000000000000008],
  [0x1800f801e00200000000000300000000000000000000000000000000008, 0x3000f001c00200000000000200000000000000000000000000000000008, 0x2000e001800200030000000000000000000000000000000000000000008, 0xc001000200030000000080000000000000000000000000000000008, 0x200020000000000000000000000000000000000000000008, 0x11ffc3ff90000ffe0202004000000104001000048000000000000000, 0x1ffe3ff80003ffc10080400008000200200002200080000000000000000, 0x3ffcfff1ffe200810000400000000000010000000000000000000000008],
  [0x18ffe0004200010000000000000000000002000000000000000000008, 0x30ffc0000200000000000000000400200000000000000000000000008, 0x60ff80000200000000000000000800200000000000000000000000008, 0xc0ff00000200000000000040000000000000000000000000000000008, 0x180fe00000200000000000000000000000000000000000000000000008, 0x300fc00000200000000000000000000000000000000000000000000008, 0x600f800000000000000000000000000000000000000000000000000008, 0xc00f000000000000000000000000000000000000000000000000000008],
  [0x1800e000000000000000000000000000000000000000000000000000008, 0x3000c000000000000000000000000000000000000000000000000000008, 0x20008001000000000000000000000000000000000000000000000000008, 0x10000000000000000000008, 0x4000000008000000000000000000000000000000000000000000, 0x10000000000000000000000000000000000000000000, 0x3ff80000000200000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000000000000]
]

private def inclusionRow30 : List (List ℕ) := [
  [0, 0, 0x41ffffffffffffffffffffff00efe000700020060104498, 0, 0xfffbe0010000200002000080003000060003013e00e0104488, 0, 0, 0x3ffe70004000300006000060003800070008e4e7f03fe01e030cd28],
  [0x818000, 0, 0x40008001c00070000e0001e00078018fc71ffffff0ffe07e070c928, 0x100e08000, 0x1003000000, 0x40000c00040018000000008, 0x10001c00070002e0002e000f803fffffffffff5ffe2fe0f18908, 0x1007c0610200],
  [0xb01c01000, 0x40012801c03000000, 0x22001e400b000e004002008, 0x180000000000000600010000c0010010000008, 0x20001c002f0005e0007e05ffeffffffffffffffffe2fe3639808, 0x4d800fc01c0c13000, 0x92001f00780821200, 0x24009600f01020200],
  [0x2200049800ba801f803c02002000, 0x440009300071007e007804040000, 0x4000080002000830008c004380074000e000f800e008080008, 0x100000000000000000c0000800040000f0000c000c0010010000008, 0x4000000001000000000000000008, 0x40003c005f000fe041fffffffffffffffffffffffe7fc7e79008, 0xd38007bb003fe00fc0382ce1200, 0x8000425000f74017f801f80301862000],
  [0x100000480016e803ff003f00603022008, 0x1900024d005d600fe00c01040000, 0xc0010801300019e00dfa007f801f8038000c0008, 0x8000180020800620033c00bf401fe003f007004000000, 0x200010000180041000c6002580032801f8007e00e00c000000, 0x8000400020008e000fe001380076000fc001f000f801c010000008, 0x40000000020017600070006400070001f000f0010008000008, 0x900005000100004000070001800040010000000008],
  [0x800000000000004000080001000000000000000008, 0x80007c00bf001fe0e3fffffffffffffffffffffffdffcfef3208, 0x1c1c00fbd809ffc01fe02785f9d822200, 0x1a5801ffa00bff003fc04f00f0d0a0000, 0x1800014d803ff401ffe007f801e03e01080000, 0x100000d9006ee803ffc01ff003c04c05000008, 0x10840191004cf006fd801fe00f800c0a000008, 0x21801900019e007fa001fe00ff801f001014000008],
  [0x1c006100131001fe007f400ffc00ff007e002004000008, 0x40001800c300173001dc007f800ff001fe00dc00a000000008, 0x8000100086000f700198007b000fe001fc00f8012000000008, 0x18000e000dc001dc001e0007c000f8001f00070000000000008, 0x3000000016000fc000b8001400078000f8001e00060008000000008, 0x4000c800030000c00070000b8001c000c0008000000008, 0x400010000c000080000000070000c0001000080000000000008, 0x200000000c00010000000006000080000000000000000000008],
  [0x10000fc017f003fe1c7fffffffffffffffffffe7ffdffdfce3208, 0xe01fbec1fffe01ffc2efcb7f9a7010e2000, 0x1c0e01f7d03fff80bff84df80bf1a611000008, 0x1a4c01ffa07fff00fff083f01fe00411000008, 0x14cc01ff407ffe00ffe017e071c02400000008, 0xcc801ee807ffc00ffc03fc083808c00000008, 0x1c8801cf005fd800ff807f800b811800000008, 0x20001cf001fa003fe00ffe017f0006002000000008],
  [0x420019f001e4007fc00ffc01fe000c002000000008, 0x20002000c6001fe001f8007f000ff8013c0048002000000008, 0x40003000ce001ee001f0007e000ff001780018004000000008, 0x80002000ce001ec001f0007c000fe001f00018000008000008, 0x30001c000b8001f0001800070000f8001e00000008000000008, 0x30003800070001a0001800070000f0001c00040000000000008, 0x400020000800060001e0001000070000f0001800040000000000008, 0x2000080006000140000000070000e0001000040000000000008],
  [0x8, 0x20001fc02ff007fe3cffffffffffffffffdfffefffcff9f8c2208, 0x1f9fb0ffff03ffe17bf8fffc48f0061d080008, 0x1fbf41fffc17ffce7ff037f848e00401080008, 0x1f7e81fff87fff8c1fe17ff000800402040008, 0x90001f7d01fff07fff01bfc1e1e008800400040008, 0x10001f7a01ffe07ffe03ff8003c041800800000008, 0x10001ff401ffc01ffc07ff00178003801000000008],
  [0x10001ef801fd801ff80ffe00378007000004000008, 0x20000bc001fd001fe007fe007fc000e0008002000000008, 0x3c001f2001fc007fc00ff8001c0008004000000008, 0x40007c001e4001f8007f8001f001180018000008000008, 0x4000fc001d0001f0007f0003e000300038000000000008, 0x6000d8001f0001e0007e0007c000700010008000000008, 0x400098001e0001c0007c000f8000700020000000000008, 0x40003000080001c0001000070000f0000800040000000000008],
  [0x40003000040001c0000000070000e0001000000000000000008, 0x20000c000180000000060000c0001000000000000000008, 0x20000800010000000006000080001000000000000000008, 0x800000000000004000000001000000000000000008, 0x40003fc05ff00ffe7cfffffffffffeffffdfffefbf9ff0f060008, 0xf1fb07dffc3fff73ffcf7ff910f800e1a41f080008, 0xe5f41ffff0fffe4fff87bff110f000c00c12040008, 0xede81fffe1fffc0bff07ffe0008000801c00040008],
  [0xcdd01fffc1fff817fe0f07c010c000001804000008, 0xcda01fff81fff07ffc000f81018003800004000008, 0xdd401fff01ffe07ff8009f00038007000000000008, 0xdc801ffe01ffc07ff001be00078006002000000008, 0xdd001fec01ff807fe003be000f0004002000000008, 0x38000fa001ff001fe007fc0007800180018000008000008, 0x38000e4001fe001fc007f8000f000300038000000000008, 0x18000c8001fc001f8007f0000e000700000008000000008],
  [0x1800080001f8001f0007e0001c000f00000000000000008, 0x1800040001f0001e0007c00038000300040000000000008, 0x18000c0001f0001c0007800078000600000000000000008, 0x10000c0001e000180007000078000c00000000000000008, 0x8000180000000060000c0001000000000000000008, 0x10000000004000000001000000000000000008, 0x8, 0x80007fc0bff01ffe60fffffff7fffeffffdf7fcf7f1fe1b082008],
  [0x1fc803ffc01ffdfdfe7fffc08ff000f048c1bc12042008, 0x21fa0f7ff07fff8fffc0fff8183e000e003801c14040008, 0x9f40fffe1ffff1fff87fff00020000c007801804000008, 0x9e80fffc1fffe0fff07c7e008200000007803000000008, 0x9d00fff81fffc1ffe020fc008600008003002004000008, 0x9a00fff01fff81ffc011f8000e000f0006000000000008, 0x9400ffe01fff01ff8033f0001e000f000c002000000008, 0x8800ffc01ffe01ff0077e0003e000e0008002000000008],
  [0x9000f5001ffc01fe0077e0007c000c0018004000000008, 0x2a000fe001ff001fc000f8001e000f00000008000000008, 0x24000fc001fe001f8001f00038000f00000000000000008, 0x8000f8001fc001f0001e00078000e00040000000000008, 0xe0001f8001e0003c000f8000000000000000000008, 0xe0001f0001c00078000f8001000000000000000008, 0xe0001e000180007000078000000000000000000008, 0xc0001c0001000070000f0000000000000000000008],
  [0xc000180000000070000e0001000000000000000008, 0x10000ffc17ff00ffec07fdffff7fffe7bff9fff8bde17c07040008, 0x203ffe01ffc00ff9fffe7fff8f7fe110e04b801c040c0008, 0x7ff807ff9fdff1fffc13ff000200008007802804000008, 0x1027ff0ffff1fffe1fff870200002000f8007803004000008, 0x2037fe0fffe07ffc1e7f010200000000f800f002004000008, 0x4037fc0fffc1fff800fe0106000000001000e002000000008, 0x8037f80fff81fff001fc020e00004000e000c002000000008],
  [0x10037f00fff01ffe003e0041e00078001e0018000000000008, 0x20037e00ffe01ffc007e0003e00078001c0008000000000008, 0x40037c00ffc01ff800fe0007e0007800300010000000000008, 0x80035000ff801ff000fe000fc0007000700020000000000008, 0x50003e000fe001fe001f8001e000f8000000040000000000008, 0x20003e000fc001fc001f00070000f8001000000000000000008, 0x400038000f8001f8001e00070000f0001000000000000000008, 0x20000f0001f0001c00070000e0001000000000000000008],
  [0xe0001e000180007000000000000040000000000008, 0xc0001c000100007000000000000000000000000008, 0xc00018000000007000000000000000000000000008, 0x800010000000006000000000000000000000000008, 0x4000000000000000000000000008, 0x20001ffc0fff00ffd80ffdffff77ffc7bff08ac0c3c0fc0e040008, 0x40fff81ffe01ff9ffff9fffc6fff00020110c007802814000008, 0x2ffe03ffc03ff1ffff1fff810200082000f8003803004000008],
  [0x2ffc0fff8f7fe001fe0fff000200000000f000f000000000008, 0x2ff83fff0fffc1fbfc002000000007c001f0008002000000008, 0x2ff03ffe0fff8007f80060000000004001e0008000000000008, 0x2fe03ffc0fff000ff000e0000000008000c0018000000000008, 0x2fc03ff80ffe001f0001e000080007000700038000000000008, 0x2f803ff00ffc003f0003c00010000b000f00000000000000008, 0x2f003fe00ff8007f0007c00030001e000300000000000000008, 0x2e003fc00ff0007f000fc00070003c000700000000000000008],
  [0x28003f800fe000ff001fc000f00078000800000000000000008, 0x70003e000fc001fc001e0007000000001000000000000000008, 0x70003c000f8001f800000007000000000000000000000000008, 0x400038000f0001f000000006000000000000000000000000008, 0x30000e0001e000000004000000000000000000000000008, 0x20000c00004000000000000080001000000000000000008, 0x800000000000000000000000000000000000000008, 0x4000000000000000000000000008],
  [0x40083ffc0ffe00ffd00ffc01fe001f88410004800681940c040000, 0x70fff81ffc01ff801ff003f80020008200010009002010000000, 0xc1fff03ff8ffff001fe00200102000000001800e000000000008, 0x183ffe07ff0fffe001000020000000004001f0000002000000008, 0x307ffc0ffe007fc1ff000020000000000001e0008000000000008, 0x603ff83ffc00ff800300000000000008800100000000000000008, 0xc03ff03ff801ff000500000000080007000100000000000000008, 0x1803fe03ff003fe000900000000000000000f00000000000000008],
  [0x3003fc03fe007e00010000100000000f8000e00040000000000008, 0x6003f803fc00fe0002000020000e00010001000000000000000008, 0xc003f003f800fe0004000040000c00038000000000000000000008, 0x18003e003f000fe0008000080000800078000000000000000000008, 0x20003c003e000fe00102001000000000f8000000000000000000008, 0x400070003c000000000000000006000000000000000000000000008, 0x600038000000000000000000000000000000000000000000008, 0x400030000000004000000000000000000000000000000000008],
  [0x20000000000000000000000000000000000000000000008, 0x8, 0x80087ff807fe0100000ff801040010000000088004011800000000, 0xfff07ff0000003ff0010200200002000040010000a002000000000, 0x3ffe1ffe03ff8020200100002000000000000020000000000000000, 0xc3ffc02010020000100000000000000000000008000000000000, 0x187ff806000020000000000000000000800100000000000000000, 0x307ff00e000060000000000000000001000100000000000000008],
  [0x607fe01e0000a0000000000000100000000000000000000000008, 0xc07fc03e000120000000000000000008000000000000000000008, 0x1807f803e000220000000000000000010001000000000000000008, 0x3007f003e000400000000000000000000001000000000000000008, 0x6007e003e000800000000000001000000000000000000000000008, 0xc007c003e000000000000000001000000000000000000000000008, 0x180078003e000000000000000001000000000000000000000000008, 0x200070003e000040000000000001000000000000000000000000008],
  [0x4000600000000000004000000000000000000000000000000000008, 0x400000000000000000000000000000000000000000000000008, 0x8, 0x80000000000080000000000000000000000000000000000, 0x100000000000000000000000000000000000, 0x1ffc000000000020000000000000000000000000000000000000000, 0x4008100002000000000000000000000000000000000000000000000, 0x300000000000000000000000000000000000000000000000008],
  [0x700000000000000000000000000000000000000000000000000, 0x700000000000000000000000000000000000000000000000008, 0x700000000000000000000000000000000000000000000000000, 0x700000000000000000000000000000000000000000000000000, 0x700000000000000000000000000000000000000000000000000, 0x700000000000000000000000000000000000000000000000000, 0x700000000000000000000000000000000000000000000000000, 0x700000000000000000000000000000000000000000000000000],
  [0x700000000000000000000000000000000000000000000000000, 0x700000000000000000000000000000000000000000000000000, 0x8]
]

private def inclusionRow32 : List (List ℕ) := [
  [0, 0, 0x803ff9fffffffffc6fff8009f00020020104498, 0, 0x7ff7fc00e000080000400008000300060020104488, 0, 0, 0x1ffcff800800018000180000c000380007000e016030cd28],
  [0x818000, 0, 0xfe00100003800038000380003c00078000f047e07e070c928, 0x100e08000, 0x1003000000, 0x40000100002c00040018000000000, 0x200003800038000b80005c000f800bf5ffe2fe1708900, 0x1007c0610200],
  [0xb01c01000, 0x40012801c03000000, 0x20000088001c000b000e004002000, 0x6000000000600003000050000c0010010000008, 0x40000380017800178000fc017feef7ffffe7fe3e09800, 0x4d800fc01c0c13000, 0x92001f00780821200, 0x24009600f01020200],
  [0x8800126000ba801f803c02002008, 0x1100024c00061007e007804040000, 0x80020c0008c0010c00190002e000f800e008080000, 0x80000300000800070000380006c000c0010010000008, 0xc0000000000000060000000002000000000000000008, 0x8000078002f8003f8023fc1ffffffffffffffcfe18008, 0x4001eec003fe00fc0382c61208, 0x204003dd0017f801f80301862008],
  [0x120007ba003ff003f00603022000, 0x464000934005d600fe00c01040000, 0x520002670037e8003f801f8038000c0000, 0x8000442004cf002f90017e003f007004000008, 0x400104000c400096000ca001fc007e00e00c000008, 0x4180033800530007d8003c0003f000f801c010000008, 0x850005700006000390001c0003f000f0010008000008, 0x8000440001000030000700001c0003800040010000000008],
  [0x40000000002000030000000005000000000000000008, 0x100000f8005f8007f8077ff3fff9ffff5ffdffdfe71208, 0x3cf600fff001fe02785f8d822200, 0x3de807ffc003fc04f00f0d0a0000, 0xfbd00fff8007f801e03e01080000, 0x90001fba00fff001ff003c04c05000000, 0x110001b3c01bf6001fe00f800c0a000000, 0x40003bc006fe8007f800ff801f001014000008],
  [0x800073c005f9000ff000ff007e002004000008, 0x2000010800658007f2001fc000fe00dc00a000000008, 0x2000030800598007e0003f0000fc00f8012000000008, 0x4200026000780007e0003e0007f00070000000000008, 0x8e0002c000740007c0003e0003e00060008000000008, 0x4000040005c000480003c0002e0005c000c0008000000008, 0x60000200006000078000300003000080000000000008, 0x60000400004000050000200002000000000000000008],
  [0x200001f800bf800ff88e7ffffffbfffe7ffdffdfce3200, 0xf1ec00eff803ff032fcb7f9a7010e2000, 0x1e5d007ffe00ffe00cf80bf1a611002000, 0x1eda01fffc07ffc083f01fe00411000000, 0x5cd403fff80fff8017e071c02400000008, 0x5cc807fff00bff003fc083808c00000008, 0x5dd007ff6003fe007f800b811800000008, 0x770007fa000ff803ff8017f0006002000000008],
  [0x100006f0007e4001ff003ff003fe000c002000000008, 0x200004b0007c8003fe003fe0073c0048002000000008, 0x400001b000780007f8003fc003780018004000000008, 0x12000540007f0003f8007f00018000008000008, 0x4800030000780007c0003e0001e00000008000000008, 0x1800060000700007c0003c0001c00040000000000008, 0x10000b800050000600007c000380003800040000000000008, 0x200003000020000600007c000300007000040000000000008],
  [0x8000080000000004000060000000006000000000000000008, 0x80000000000000040000000004000000000000000008, 0x8, 0x400003f8017f801ffb0c7ffffff7fffefffcff9f8c2200, 0x3e4003ff000ff81f7e7fffc48f0061d0c2008, 0x7c3d00f7fc00fff3cffc00ff848e00401082008, 0x793a07fff807ffe113f807ff000800402000000, 0x793407fff01fffc02ff03e1e008800000040008],
  [0x712807ffe07fff807fe0603c041800000000008, 0x611007ffc07fff01ffc00178003801000000008, 0x412007f58067fe03ff800378007000004000008, 0x40007d4007fe007ff801ff0000e0008006000000008, 0x1c0007c8007fc007ff003fe0001c0008004000000008, 0x8000034000790007f8007fe000fc001180018000008000008, 0x24000700007e0007fc000f8000300038000000000008, 0x24000400007c0007f8001f0000700030008000000008],
  [0x24000000007c0007f0003e0000700020000000000008, 0x200000000070000600007c0003c0000800040000000000008, 0xc000060000600007c000380001000040000000000008, 0x400006000078000300001000000000000000008, 0x4000040000400006000070000200003000000000000000008, 0xc0000000006000060000000003000000000000000008, 0x800007f802ff800ffe183fbffff7fffefbf9ff0f060008, 0x4007ff001ff0007f3fffe7fff8b7e1a41d080000],
  [0xffc007fe03efe3fffc113f0008004120c0000, 0x207cff80fffc73ffc01ff80308000801c00040008, 0x407eff07fff844ff83f9f01108000001804000008, 0x807efe07fff00fff0243e01118000000004000008, 0x1007efc07ffe01ffe0027c00038001000000000008, 0x2007ef807ffc07ffc006f800078006002000000008, 0x4007eb003ff807ff800ef8000f0004002000000008, 0xfa8007fc007fe007ff0001e000180038000008000008],
  [0x20000f10007f8007fc007fe0003c000300038008000000008, 0xc0000f20007f0007f8000fc00038000700030008000000008, 0xe40007c0007f0007f800070000f00020008000000008, 0x80000780007e0007f0000e0000f00040000000000008, 0x680007c0007e0001e0000600040000000000008, 0x50000780007c0001e0000c00000000000000008, 0x40000400006000078000300003000000000000000008, 0xc0000000004000070000200007000000000000000008],
  [0x80000000004000060000000000000000000000000008, 0x4000040000000000000000000000000008, 0x8, 0x100000ff801ff800ff4307fbffff377fcdbf1f60b082008, 0x8007ff003ff001fe7ffff3fffc6eff00081a412042008, 0x17fc007fe003fc7bffe3fff81108048801c10040008, 0x17f801ffc1f7f87c0fc02ff00008000001804000000, 0x17f07fff80fff007df81e0800000007003004000000],
  [0x17e07fff06ffe0683f0021800000001002004000008, 0x17c07ffe06ffc0147e0043800000002000000000008, 0x17807ffc06ff802cf80087800020004002000000008, 0x17007ff806ff001df8000f000040008006000000008, 0x16007ff007fe003df8001f0000c0018004000000008, 0x8000ff8007fc007fc0003e00038000f00000008000000008, 0xff0007f8007f80007c00020000f00040000000000008, 0xfe0007f0007f000078001e0000e00040000000000008],
  [0x80000fc0007e0007e0000f0003e0000c00040000000000008, 0xf00007c0007c0001c0003e0001000040000000000008, 0xe000078000780003c0000e0001000000000000000008, 0xa000070000700003c0001c0000000000000000000008, 0x2000060000600007c000380001000000000000000008, 0x80000000004000060000000000000000000000000008, 0x8, 0x201001ff801ff000ff0207f8007e00078a4418c07040008],
  [0xe007ff003fe001fe040fe000f800080488008040c2008, 0x1800ffe007fc5fffc040fc020801108000000804000008, 0x3001ffc00ff81fff804080020800000001003000000000, 0x6007ff801ff0607f003f80000800000000002004000008, 0xc009ff07ffe040fe07c18000000000000a002000000008, 0x18019fe07ffc001fc008280000000020004002000000008, 0x30021fc07ff8003f8010480000000000000006000000000, 0x60041f807ff0007e0020800004000000038004008000000],
  [0xc0081f007fe000fe0041000008000080010008000000000, 0x180001e007fc000fe0002000010000000038000000000008, 0xe000ff8007f8000000004000020000e00040000000000008, 0x18000ff0007f0002000004000020001000000000000000008, 0x70000fe0007e0002000004000040001000000000000000008, 0x60000fc0007c000600007c000380001000000000000000008, 0xc0000f8000780006000074000000001000000000000000008, 0x80000f0000700006000018000000000000000000000000008],
  [0xe0000600006000038000000000000000000000000008, 0xc0000400006000078000000000000000000000000008, 0xc0000000006000070000000000000000000000000008, 0x401003ff000ff001010007f00044000400001140a040000, 0xffe003fe00000003fc00084000800008001002014080000, 0x1ffc00ffc007fc0020800080000800000000001000000000, 0x1801ff8004082020000080000000000000000004000000, 0x3003ff000c002020000000000000000002002000000000],
  [0x6007fe001c000060004000000000000004002000000000, 0xc00ffc003c0040a0000000000000040000000000000000, 0x1801ff8007c000120000000000000000008000000000008, 0x3003ff000fc000220000000000000000010008000000000, 0x6007fe001fc000400000000000000000040008000000000, 0xc00ffc003fc000800000000000000100000000000000000, 0x1800ff8007fc001000000000000000100000000000000008, 0xfe000ff000000002000000000040000000000000000000008],
  [0xfc000fe000000000000000000080001000000000000000008, 0x18000fc000000000000008000000000000000000000000008, 0x30000f8000000000000010000000000000000000000000008, 0x60000f0000000000000000000000000000000000000000008, 0xc0000e0000000004000000000000000000000000000000008, 0x80000c0000400000000000000000006000000000000000008, 0x80000000000000000000000000000000000000000008, 0x40000000000000000000000000008],
  [0x80000001000000000000040000000000000000000000000, 0x80000000000000000000000000, 0x1ff800000000000020000000000000000000000000000000, 0x201000800004000000000000000000000000000000000000, 0x400001800000000000000000000000000000000000000000, 0x800003800000000000000000000000000000000000000000, 0x1000007800000000000000000000000000000000000000000, 0x200000b800000000000000000000000000000000000000000],
  [0x4000013800000000000000000000000000000000000000000, 0x8000023800000000000000000000000000000000000000000, 0x43800000000000000000000000000000000000000008, 0x3800000000000000000000000000000000000000000, 0x3800000000000000000000000000000000000000000, 0x1c00000000000000000000000000000000000000000000000, 0xf800000000000000000000000000000000000000000000008, 0x1000000000000000000000000000000000000000000000000]
]

private def inclusionRow34 : List (List ℕ) := [
  [0, 0, 0x4001ff03fff027fe000e0020104490, 0, 0xff80fe013c0010000200020020104480, 0, 0, 0x7fc0ff007f00038000300006000e006030cd28],
  [0x818000, 0, 0xff801f0001c00007000070001e001e00e070c928, 0x100e08000, 0x1003000000, 0x100000200005000040010000000000, 0x10000200001c00007000170002e002e01e1708908, 0x1007c0610000],
  [0xb01c01000, 0x80012801c03000000, 0x800001100038000b000e004002008, 0x800000000038000060000a000180010010000008, 0x400001c0002f0002f0007e007e5be3e18800, 0x9b000fc01c0c11000, 0x124001f00780821200, 0x48009600f01020200],
  [0x200034c00175001f803c02002000, 0x44000c98000c2007e007804040000, 0x4000080400043000b00004c0007800e008080000, 0x840001c0000e0000f8000c0018010000008, 0x80000100000800004000100000000000008, 0x800003c0005f0007f004fe04ffffcfe79000, 0x18d8005fc00fc0382c61200, 0x32a002ff001f80301862008],
  [0x364007fe003f00603022008, 0x1a6800bac00fe00c01040008, 0xc98006f50007f001f8038000c0000, 0x20001a38005f2002fc003f007004000000, 0x400022500018400378003e00e00c000000, 0x490003c0000f80003e000f801c010000008, 0x80000030002e0000f00007c000f0010008000008, 0x60000d00001e0000b00006000140010000000008],
  [0xd0000200000800008000000000000000008, 0x1000007c000bf000ff002fe0ffdbfdfef3000, 0x1c8001fe001fc03787f8d822200, 0xe1a001bf8007f800f00f0d0a0000, 0xc9400fff002ff001e03e01080000, 0xc8803ffe007fe003c04c05000000, 0x890077ac003fc00f800c0a000000, 0x8003fea00cff001ff001f001014000008],
  [0x838003fe4009fe001fe007e002004000008, 0x20000068002fc800af8001fc00dc00a000000008, 0x4000004800168000fe0001f800f8012000000008, 0x48000c00003e8000fc000fe00170000000000000, 0x880003e0000fc0007c00160008000000008, 0x800002f0000d8000b8000c0008000000008, 0x80000e00003c0000c00006000180000000000008, 0x100003c0000800004000000000000000008],
  [0x800000000000000000000008, 0x200000fc0017f0007f04c7c7ffc7fd7ce3200, 0x20003fe000fe000f8fff9ff030e2000, 0x7f8003fc01df0bff1a611002000, 0x1001e7f001ff8197e007e00411000000, 0x2005f7e00fff0027c031c02400000000, 0x401df7c03ffe007f8083808c00000000, 0x803df58077fc00ff000b811800000008],
  [0xaf5003bfe00fff002fe0006002000000008, 0x8000ee20007fc00ffe007fc000c002000000008, 0x300006e4000bf8007fc00e780048002000000008, 0x6c80013e0007f8006f00118004000000008, 0x6000023c0007f000fe00018000008000008, 0x600003f0000fc0003c00000008000000008, 0xc80003f0000f80003800040000000000008, 0xd0000370000f00007000040000000000008],
  [0xe00003e0000e0000e000040000000000008, 0xe000030000080000c000000000000000008, 0x100000c0000200000800008000000000000000008, 0x80000200000800000000000000000000008, 0x400001fc000ff0007e598fcfffcef8f8c2200, 0x8000ff8001fe000fcffff9fff05e110c2000, 0x2fe0003fc001f8ddff1ffe1a40d082000, 0x2fc000ff803bf00e1e14bc00400000000],
  [0x2f801fff061fe063bc018800000040000, 0x2f005ffe00dfc03478049800000000000, 0x2e01dffc01df8002f0103800000000000, 0x2c03dff80bff0006f0007000000000000, 0x2000aff003ffe003fe0001c0008006000000008, 0x7fe003ffc00ffc000380008004008000008, 0xbfc003ff8008f8002300018000008000008, 0x200003f8003ff0009f0000600038000000000008],
  [0x3e0003fe000fe0000e00030008000000008, 0x380003fc000fc0000e00020008000000008, 0x40000f00003f0000f80001000040000000000008, 0xe00003e0000f000020000c0000000000008, 0x700003c0000e00002000080010000000008, 0xe00003c0000c00006000000000000000008, 0x60000380000800006000000000000000008, 0x8],
  [0x810003fc000fe0007e910fd0079830f060000, 0xe000ff8001fc000fc221f000e0041d080000, 0x18001ff0003f87bff8221e14881a400080008, 0x30003fe0007f003ff02210148800010040000, 0x6000ffc000fe07c3e001f0000800000000000, 0xc0013f801ffc0887c01e30000000004000008, 0x180033f007ff8010f80e450000000000000008, 0x300043e00fff0021f004890000000000000000],
  [0x600083c01ffe0001f000100004000000000000, 0x3800fff0001fc00000000200008000008000008, 0x6000ffe003ff800040000200008008000000008, 0x1c000ffc0003f000840000200010008000000008, 0x18000bf80007e0000c0001e00020008000000008, 0x300007f0000fc0001c0001a00040008000000008, 0x60000fe0001f8000bc0000c00040000000000000, 0xc0000fc0003f0000bc0001800000000000000008],
  [0x180000f00003e0000600002000000000000000008, 0xe00003c000080000e000000000000000008, 0xc000038000080000c000100000000000008, 0x80000300000800000000100000000000008, 0x80000200000800000000000000000000008, 0x80000000000800000000000000000000008, 0x1010007f80007e00082000f800510209040000, 0x3fe0007f000000001f800120008004120c2000],
  [0x7fc001fe0003f8001100010000800010000000, 0x18003fc000210841000010000000000000000, 0x30007f8000600041000000000000000000000, 0x6000ff0020e00803000200000000000000000, 0xc021fe0051e00085002000000000000000000, 0x18023fc0093e00109000000000000000000008, 0x30027f80117e00211000000000000000000000, 0x6002ff0021fe00420000000000000008000000],
  [0xff8003fe00010000840000000010000000000000, 0xff0003fc00010000000000000020008000000008, 0x60003f800010000000000400000000000000000, 0xc0007f000030000000000800000000000000000, 0x18000fe000070000000002000040000000000000, 0x30000fc0000f0000080002000000000000000008, 0x60000f80001f0000100000000000000000000008, 0x80000f00001f0000100000000000000000000008],
  [0x100000e0000080000000000000000000000000008, 0xc0000000000800000000000000000000008, 0x80000000000000000000000000000000008, 0x8, 0x20000000800000000000008000000000000000, 0x10000000000000000, 0x7f800000000000001000000000000000000000, 0x81000100000200000000000000000000000000],
  [0x100000300000000000000000000000000000000, 0x200000700000000000000000000000000000000, 0x400000f00000000000000000000000000000000, 0x800001700000000000000000000000000000000, 0x1000002700000000000000000000000000000000, 0x2000004700000000000000000000000000000000, 0x4000000700000000000000000000000000000000, 0x700000000000000000000000000000000000000],
  [0x1fe00010000000000000000000000000000000008, 0x10400010000000000000000000000000000000008, 0x30000000000000000000000000000000008, 0x70000000000000000000000000000000000, 0xf0000000000000000000000000000000000, 0xf0000000000000000000000000000000008, 0xf0000000000000000000000000000000008, 0xf0000000000000000000000000000000008],
  [0x8]
]

private def inclusionRow36 : List (List ℕ) := [
  [0, 0, 0x1000fe01be0060104490, 0, 0xfe01f0200020020104480, 0, 0, 0x7f003f010e0060006006030cd20],
  [0x818000, 0, 0x3f8047c0072000e000e00e070c920, 0x100e08000, 0x1003000000, 0x400002200004000040010000000000, 0xfc000b800070000e002e00e0708908, 0x1007c0610000],
  [0xb01c01000, 0x80012801c03000000, 0x1100038000b000e004002000, 0xe0000300000e000100010010000008, 0x10000070005e005e01e0618800, 0x9000fc01c0c11000, 0x104001f00780821200, 0x48009600f01020200],
  [0x800175001f803c02002008, 0x618000c2007e007804040008, 0x8000b00004c0007800e008080000, 0x400003e0000f8000c0018010000008, 0x3800000000100000000000008, 0x200000f000be003e01c1e79000, 0x8001fc007c0383c61200, 0x3f001f80303862000],
  [0x40033e003f00603022000, 0x800bac00fe00c01040008, 0x6b50037f001f8038000c0000, 0x80005a2006fc003f007004000000, 0x41000018400378003e00e00c000000, 0xb00001180003e000f801c010000008, 0x700007c000f0010008000008, 0x600003b000060001c0010000000000],
  [0x800003800008000000000000000008, 0x400001f0007e003c0bc3ef3200, 0x20000fe000fc00787f8f822200, 0x2f8001f800f05f0f0e0000, 0x2f0007f005e0260d080000, 0x2e003fe003c00c05000000, 0x2c00bfc00f800c0a000000, 0x20006bf003ff001f001014000000],
  [0x1000019fe007fe007e002004000008, 0x400002af8005fc00dc00a000000008, 0x20002ce0001f800f8012000000008, 0x180000fc000fe00170000000000000, 0x1780007c00160008000000000, 0x158000b8000c0008000000000, 0x300003c00006000180000000000008, 0x400002800006000000000000000008],
  [0x3000000000000000000000008, 0x840003f0007c003c53c4ce3200, 0x38000fe000f80079a7010a2000, 0x60001fc001f0b7f1a61d040000, 0xc0003f8003e007e1a41d082000, 0x18000ff0007c039c01c10000000, 0x300013e003f80d3806c00000000, 0x600033c00ff0003801000000000],
  [0x38007ff0003e0000002000000000, 0x106003ffe003fc0008002000000000, 0x21c0037fc00e780048002000000008, 0x4180026f8006f00118004000000000, 0x8300005f000fe00018000008000008, 0x7c0003fc0007c00000008000000008, 0x300001f80003800040000000000008, 0x600002f00007000040000000000008],
  [0x800001e0000e000040000000000008, 0xc0000380000c000000000000000008, 0x3800008000100000000000008, 0x3800000000000000000000008, 0x1040007e0003c00440388840200, 0x3f80007c0000000f00611082000, 0x7f0001f8001f000a00401002000, 0x60003f00012148800410080000],
  [0xc0007e00030008800010000000, 0x18000fc00470041802000000000, 0x30009f804af0112808000000000, 0x6000bf0093f00a4010000000000, 0x13f8000fe002200148000000000000, 0xfbf0008fc000200000000000000000, 0x3060018f8002200000000000000000, 0x20c0019f0000600000000000000000],
  [0x418003be0000e00000008000000000, 0x830003fc0000e00000008000000008, 0xfc0000f80000000000000000000000, 0xf80003f00002000040000000000008, 0x300001e00002000000010000000000, 0x600003c00006000000010000000000, 0x800003800006000000000000000008, 0x3000000000000000000000008],
  [0x2000000000000000000000008, 0x8, 0x200000020000000000200000000, 0x400000000, 0x7e0000000000000800000000000, 0x840001000010000000000000000, 0x1000003000000000000000000000, 0x2000007000000000000000000000],
  [0x400000f000000000000000000000, 0x8000017000000000000000000000, 0x10000007000000000000000000000, 0x7000000000000000000000000000, 0x1fe000040000000000000000000000, 0xc4000040000000000000000000000, 0x1800000c0000000000000000000000, 0x3000001c0000000000000000000000],
  [0x6000003c0000000000000000000000, 0xc000003c0000000000000000000000, 0xf80000000000000000000000000000, 0xf00000800000000000000000000000, 0x200000800000000000000000000000, 0x1800000000000000000000000, 0x3800000000000000000000000, 0x3800000000000000000000000]
]

private def inclusionRow38 : List (List ℕ) := [
  [0, 0, 0x201e0100490, 0, 0x7c0420104480, 0, 0, 0xf80782006030cd20],
  [0x818000, 0, 0x1f02180e00e070c920, 0x100e08000, 0x1003000000, 0x4000040010000000008, 0x1e004400e00e0708900, 0x1007c0610000],
  [0xb01c01000, 0x12801c03000000, 0x18000b000e004002008, 0xe000100010010000008, 0xe0008000e01e0608800, 0x10007c01c0c11000, 0x1700780821200, 0x1600f01020200],
  [0x40017803c02002000, 0x80007e007804040008, 0x4c0017800e008080000, 0x98000c0018010000008, 0x10000000000000000008, 0x100012001e01c0618008, 0x1c007c0380c61200, 0x3000f80303862000],
  [0x6001f00603062000, 0xc007e00c01002000, 0x7001f803800040000, 0x8c007f007004000000, 0x91800be00e00c000000, 0x12e000f801c010000008, 0x18000f0010008000008, 0x60001c0010000000000],
  [0x18000000000000000008, 0x22003c00c0a11200, 0x7c00380001822200, 0xf800f007010a0000, 0x3000e0060d082000, 0x6001c00c05082000, 0xc007805c0a040000, 0x9f001f01a01c080000],
  [0x1de005e002000000000, 0xd8c00dc00a000000000, 0x91801f8012000000008, 0xfe00170000000000000, 0x5c001e0008000000008, 0x98000c0008000000000, 0x1e000180000000000008, 0xc000000010000000008],
  [0x10000000000000000000, 0x4000040040000200, 0x20000, 0xf000000001000000, 0x12000800400000000, 0x20001800010000000, 0x40003800000000000, 0x80003800000000000],
  [0xe0000000000000000, 0xfc0008000010000000, 0x6680008000000000000, 0x14c00018000000000000, 0x9800018000000000008, 0x13c00000000000000000, 0x11800040000000000000, 0x7000140000000000000],
  [0xc000040000000000008, 0x1c000000000000000000, 0x8000100000000000000, 0x10000100000000000000, 0x8]
]

private def inclusionRow40 : List (List ℕ) := [
  [0, 0, 0x100010, 0, 0x600480, 0, 0, 0x381104d20],
  [0x818000, 0, 0x1c2070c920, 0x100e08000, 0x1003000000, 0x10000000008, 0x6060708900, 0x1c0610000],
  [0x301c01000, 0x1c03000000, 0xe004002000, 0x10000008, 0x80a0608800, 0x1c0401000, 0x380821200, 0x301020200],
  [0x1c02042000, 0x5804040000, 0xe008080000, 0x18010000008, 0x8, 0x10100200000, 0x8, 0x300000000],
  [0x601020000, 0x801002000, 0x1800000000, 0x7004082000, 0xe004000000, 0x1c000000000, 0x10008000008, 0x10010000008],
  [0x8]
]

private def inclusionRow42 : List (List ℕ) := [
  [0, 0, 0x10000, 0, 0x80, 0, 0, 0x10420],
  [0x18000, 0, 0x24020, 0x8000, 0, 0, 0x48000, 0x80000]
]

private def inclusionRow44 : List (List ℕ) := [
  [0, 0, 0x200],
  [0x200]
]

private def inclusionRows : ℕ → List (List ℕ)
  | 2 => inclusionRow2
  | 4 => inclusionRow4
  | 6 => inclusionRow6
  | 8 => inclusionRow8
  | 10 => inclusionRow10
  | 12 => inclusionRow12
  | 14 => inclusionRow14
  | 16 => inclusionRow16
  | 18 => inclusionRow18
  | 20 => inclusionRow20
  | 22 => inclusionRow22
  | 24 => inclusionRow24
  | 26 => inclusionRow26
  | 28 => inclusionRow28
  | 30 => inclusionRow30
  | 32 => inclusionRow32
  | 34 => inclusionRow34
  | 36 => inclusionRow36
  | 38 => inclusionRow38
  | 40 => inclusionRow40
  | 42 => inclusionRow42
  | 44 => inclusionRow44
  | _ => []

/- Each row records sum inclusions with a fixed carry. A witness refers to a
stronger sum inclusion from the preceding row. -/
private def coverRow0 : List (ℕ × ℕ) := [
  (0xc100c03080702014160a090482828080a0a048241c120909020241c1c09090481c101207070201c1c120404020101010020202, 0x0),
  (0x3010104404181703080440c04130805044280c1109080441c1411040702804100c010401804141603070780c2812030302, 0x0)
]

private def coverRow1 : List (ℕ × ℕ) := [
  (0x41c1412030c0400c100e0a0707028201e0c0b04030301008050582c24100b0b048241c10090707024241207040401c1c10040404, 0xc0201602a0400880f01e0500840f0240240480701e0340600602202c0600a81e0280580a01c0380900701802004806014018040060120100280300600c0280100c00c0200300a008010010060040100100200401000),
  (0x3030a0440c04130a08044300c1308050442c2811090804, 0x780881b0000500f01b0000780601900003c08019000070048180000280581800001804017)
]

private def coverRow2 : List (ℕ × ℕ) := [
  (0x3030120e0d0403838120a0707028201e0d0b04034341008050582c24100b0b048241c10090707024241207040401c1c10040404, 0x1c00005009000024000000180140280481a02003803014000038060000180000001602c0600400e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0xc0c3011030104c3028110e0304c2820110d0c04c2014110b0a04424201107050480c241e030e0400c281c030403, 0x70150000000000000000005013000034000000000580381100002400000000050028100000180000000000c000000000040000000001c060080000000700d0000000000600000000000)
]

private def coverRow3 : List (ℕ × ℕ) := [
  (0x303012100e0404040120a0707028201e0e0b04038381008050582c24100b0b048241c10090707024241207040401c1c10040404, 0x240000001c00005009000024000000180140280401a02003803014000038060000180000001602c0600400e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0xc2820110e0c04c2014110b0a04424201107050480c201e03110400c100c030808834241e0d0a04034281c0f0f048444010111104, 0x6c0381600002400000000064028150000180000000000c00000000004000000000480981100000009010000000000000000000000800001c060080000000500f00000000006000000000000240000700d00003400000),
  (0xc0c3c11030107c3c3011110304c302811100f04, 0x901c0000000001c0000000701a000040000000000740501800003400000)
]

private def coverRow4 : List (ℕ × ℕ) := [
  (0x343412120f0404848120a0707028201e0f0c0403c3c1008050583024100c0c048241c10090707024241207040401c1c10040404, 0x240000001c00005009000024000000180140280401e02003803014000038060000180000001602c0600400e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0xc341e03150400c100e0b080702c2022110d0404444101313048545010151504838241e0e0a04038281c1010048504810141404, 0x90000000c017000000000000000500a81300000000008000000070120000000000000000000000030000088100000400000002a01c060080300000500f01e02c05006000034000000220000700d00003400000),
  (0x40c04110b0307c4c40111503044382c13100d044504c130d0a0444840130a080443c3413080504430281109080441c1412030505, 0x220000000882200005c0000000105c00000000094070200000400000000008c0501e000034000000000840381c0000240000000007c0281b0000180000000000c00000000004000000000640c816),
  (0x40c1817031304, 0x240000000c024)
]

private def coverRow5 : List (ℕ × ℕ) := [
  (0x38381214100405050120b070702c201e100d04040401008050583428100d0d048281c100a0707028281207040401c1c10040404, 0x240000001c00005009000024000000180140280401e02003803014000038060000180000001602c0600400e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x6060121a190406868120c08070302022120e0404848101515048645c1019190483c281e0f0b0403c2c1c11110485c5010171704, 0x3c0000b816000058000000000500a8130000000000803c00007012000048000000000400000002e000088100000400000002a01c060080340000500f01e02c05006000034000000220000700d00003400000),
  (0xc2c2011100e04c2014110d0b04428201107050480c2c1c030b0a80c681003040300c301e09050504c381e130f048584410161604, 0xa00382300002400000000098028220000180000000000c00000000004000000000680e01f0000000000b0000000f01d00000000000000000000160000700e01b000000000090000000d0190000000881800000000000),
  (0x303180440c0411090605c6054111a0304430241f15110446460110f0c04c443811171504c382c11141104, 0xf02f000000000000000000002e0000000b82c000074000000000000002b0000c00882900005800000000058000000000b407027000040000000000a80502500003400000)
]

private def coverRow6 : List (ℕ × ℕ) := [
  (0x38381215110405454120b070702c201e110d04044441008050583428100d0d048281c100a0707028281207040401c1c10040404, 0x240000001c00005009000024000000180140280401e02003803014000038060000180000001602c0600400e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x6868121e1c0407878120c08070302022130e0404c4c1016160487064101c1c0483c281e0f0b0403c2c1c1212048645410191904, 0x580000003c0000b816000058000000520500a8130500a01200804200007012000048000000000400000002e000088100000400000002a01c060080340000500f01e02c05006000034000000220000700d00003400000),
  (0xc100e100b070402c28100c078604c1018180486c58101b1b0407474121f1e0407c7c12090505050381e140f0485c4810171704, 0x680e0230000000000b0000000001900000010820000000000000000000b81f000000000000000000000004e0000f01d000074000000000700e01b02404c0700904e0000d01904e0000881800006000000),
  (0x47874110c0907c5848111c1a0443c3013120e0446458130e0b0445448130b080444438130805044342c110a080441c1412031f04, 0x74000000000941e0340000e40883200005800000000064000000000d807030000040000000000cc0502e000034000000000c40382c000024000000000bc0282b0000180000000000c000000000040000000000013826),
  (0xc0c7411030104c4030131d1a0447c0c1109060545040131a1604, 0x1383b00000000000000000110380000000f0380000980000000000000037001098000000000f00b835)
]

private def coverRow7 : List (ℕ × ℕ) := [
  (0x38381215110405454120b070702c201c080505844341011110483428100d0d048281c100a0707028281207040401c1c10040404, 0x240000001c00005009000024000000180140280401e0200380301602c06004014000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x6c6c12211e0408484120c08070302022130e0404c4c1016160487868101e1e0483c281e0f0b0403c2c1c12120486854101a1a04, 0x580000003c0000b8160000580000005c0500a81305a0b41200804200007012000048000000000400000002e000088100000400000002a01c060080340000500f01e02c05006000034000000220000700d00003400000),
  (0x8402c1c100b0a040301e18130406060121c160407070101f1f0488c84102323048241416140d07050381e140f0485c4810171704, 0x680e0230000000000b0000000001906000010820000080000000600000b81f00007c000000000740000004c0000f01d000074000000000700e01b0380280a80b02404c070090560000d0190520000881800006000000),
  (0xc201411110e044342c110a080441c1412030e0780c901003040386450121d17040747412201b0408080102222048908c10242404, 0xd802832000024000000000180000000000c00000000004000000000841702c0000001802f000000000000000001582a00000014828000000000000000000f02700000000000000000000000600001302500009400000),
  (0xc4030131f1b0448c881109060545040131b16044847c110c0907c5848111e1b0443c3013120e0446858130e0b0445448130b0804, 0x1104100011c0f03f000094000000000000003e000094000000001100b83c000074000000000b02283b0001000883900005800000000064000000000f407037000040000000000e805035000034000000000e003833),
  (0xc0c8811030104c887c11240304, 0x1804600000000000000000130430000bc00000)
]

private def coverRow8 : List (ℕ × ℕ) := [
  (0x38381216110405858120b070702c201c080505844341011110483428100d0d048281c100a0707028281207040401c1c10040404, 0x200000001c00004808000020000000180140280401e0280380301602c06004012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x7070120c080703020222420040909012130e0404c4c101717048806c1020200483c281e0f0b0403c2c1c12120486c58101b1b04, 0x580000005e0500a81305c0b81280a03c0000b8160000580000004200007012000048000000000400000002e000088100000400000002a01c0600a0340000480f01e02c04806000034000000220000700d00003400000),
  (0x8402c1c100b0a040301e19130406464121d1704074741021210489c90102727048241416140d07050381e140f048604810181804, 0x740681202304606c0e00b0640b41101906c00010820000080000000680000b81f00007c000000000740000004e0000f01d000074000000000700e01b0380240a80b02404c070080580000d0190540000881800006000000),
  (0x88c741023230489884102626040a0a0122a29040a8a8121a140487860101e1e04888701022220409494122927040a4a412100a0a, 0x1a03300000000000000000138320000000000000000000000072000188300000c0000000720001602b072000150290000a4000000720000f0280000a00000000009800000062000138260000980000004a0540a80a),
  (0xc2c201308050444438110d0b04428201107050480c3428030e0a80c3c1c03100780ca810030403854381c15150487c64101f1f04, 0x1080383d0001000283c000020000000000180000000000c00000000004000000000701281b000000000130000b01d02d0000000002b0000001c838000000000000000841782d000000000000000001b03500000000000),
  (0x4a4a013100c04c8470112725044241815141004c705c110c0907490841317120448070110f0c04c4838111b1704c382c11161204, 0xc00000000014c1104b0001440f04900009800000000000000480000ac000000001380b8460000b4278450000740000000012808843000058000000000640000000011c07041000040000000001100483e00003400000),
  (0x303280440c0413151004ca094112a03044685413252104, 0x1c852000000000000000001b850000000188500000e0000000010e00000000014c1384d)
]

private def coverRow9 : List (ℕ × ℕ) := [
  (0x3838120b070702c201e17110405c5c10080505844341011110483428100d0d048281c100a0707028281207040401c1c10040404, 0x20000000180140280401e0280380301c000048080000200000001602c06004012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x7474120c0807030202227220409c9c12130e0404c4c1018180483c281e0f0b0403c2c1e221c0408888101212048705c101c1c04, 0x580000005e0500a81305c0b81800a0380000b8160000580000004200007012000048000000000400000002a01c0600a0340000480f01e02c0480602e0000881000004000000000034000000220000700d00003400000),
  (0x8402c1c100b0a040301e1a130406868121e1804078781209050508c8c122b27040acac12140d07050381e140f048644810191904, 0x86068120230460740f00b0720b41101906e000108200000800000006a0000b81f00007c000000000780f01d00006c0000004e0000e01b00006c0000003c0240a80b02404c070080580000d0190540000881800006000000),
  (0x8a48c102929040b0b012302e040c0c0121b110706c481e1b140487c64101f1f0489074102424040a0a0122e2b040b8b812100a0a, 0x8a000138330000cc000000000c400000074000190310000c40000005e0380f01303008c0880d0820001602b07e000150290000a40000007a0000e0280000a00000000009800000064000138260000980000004a0540a80a),
  (0x8846c12261f0409898122a24040a8a8122d28040b4b4102f2f048c4c010313104854381c15150488068102020048947810252504, 0x208400000001f83e000000000000000001e83c000000000000000001903b000000000000000000000008a0001d0390000e4000000000841782d0000000000008a0001b8360000d80000008a0001a8340000d000000),
  (0xc201411110e044342c110a080441c1412030b0a00c2c2e030c0700c302a03310400c100e160d0a058382a160f078584010161007, 0x13c0284b000020000000000180000000000c000000000040000000010c248480000000001d000114238460000000002d00000022844000000000000000781281d000000000130000b02182d0000001c0420000000002b),
  (0xc403011090605c8c74112b280445040131d1804430241d272304c6048110f0c044887413120e0447060130e0b04c2c2011171204, 0x1901105a000000000580001800e057000098000000000ac000000001740b8550000b42f05400006c00000000164088520000640000000005800000000158070500000400000000014c0484d0001440384c00003400000),
  (0xc0cbc11030107cbcb011310304c5440132c28044c0bc111b1504ca08c112e2c04, 0x22865000000000650000001d062000110000000000001c0610001981905f0000e4000000000e40000000018c1385c0000c400000)
]

private def coverRow10 : List (ℕ × ℕ) := [
  (0x3838120b070702c201e1812040606010080505848341012120483428100d0d048281c100a0707028281207040401c1c10040404, 0x200000001c0140280401e02803803018000048080000200000001a03407004012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x830201c0c080807c7c122a24040a8a812140e04050501019190483c281e0f0b0403c2c1e241e04090901013130487860101e1e04, 0x5e0580b81505c0b81800a00004c000000380000a01300004c0000004200006012000048000000000400000002e01c0700a0340000480f01e03404806028000088100000400000000002c000000220000600b00002c00000),
  (0x40301e332f040cccc121b140406c6c12090505880641020200409494122f2a040bcbc12150d07054381e150f048684c101a1a04, 0x7a0b411019064000130250000940000006e00010820000080000000000780f01d06a0000a01f00007c0000000006c0000004c0000e01b00006c000000480240b80d024054060080580000d0190540000881800006000000),
  (0x8b094102c2c040c0c0123633040d8d8121c12070704c1e1c150488468102121048987c102626040acac12100a0a8402c1c100b0a, 0x94000130330000cc000000000c400000078000190310000c40000005e0301201503008c0880b0860001602b082000150290000a40000007e0000e02700009c000000000940000005005c0b80a08a068120230460740f00d),
  (0x88c70122821040a0a0122d26040b4b412312b040c4c4103434048e0d810383804858381c1616048886c1022220489c8010272704, 0xac000218420ac00020840000100000000ac0001f83e0000f8000000ac0001903d0000f4000000000ec0000008e0001e03b0000ec000000a40841d0390001080000009c0001b8360000d8000000980001a8340000d000000),
  (0x8a488102929048b89c102e2e048c8b0103232048d4c0103535040dcdc123938040e4e412170d0a05c382a170f0785c4010171007, 0x2704d000000000000000002604b0000000000000000025049000000000000000001e04800000000000000000000000ac00023846000118000000000781401d000000000150000b02282d0000001c0440000000002b),
  (0xc2c2011181304c201411120e044342c110a080441c141203080880ce41003040300c2422110b0a0442c2e110c0704430281d1d04, 0x1880385d00002c000000001840285c000020000000000180000000000c00000000004000000001682d0590000002b05500000000000000000000570001142a0530000000001d000144290500000000002d00000000000),
  (0xcac9413100c044ccc011090605c947c112f2b0445440110c0907c7c64112a2504c644c110f0c044907c13130e0447864130e0b04, 0x1d01306c0001d41106b0000c400000000000000690001c40e068000094000000000ac000000000b4378660001b40a06500006c000000001a8088630000640000000004c0000000019c06060000040000000001900485e),
  (0x3030907c0cdc110301044440c1f1d1604cdcd01139030445c4411231d04cd0c011383704c584013302b044d8d0111c1604, 0x2c0780000002b078000000000000000000007600000027876000000238760001540000000000000000001154000000001e41e073000118000000001e41c0720001dc190700000ec0000000010800000)
]

private def coverRow11 : List (ℕ × ℕ) := [
  (0x8080120b070702c201e191304064641008050584c381013130483828100e0e048281c100a0707028281207040401c1c10040404, 0x2c0000001c0140280401e02803803018000048080000200000001a03407004012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x830201c0c08080848412150f0405454122d26040b4b4101a1a04840281e100b040402c1e262004098981014140403c3c12201904, 0x620580b8150600c01900a00004c0000004200006012000048000000380000a01300004c000000000400000002e01c0700a0340000480f01e03404806028000088100000400000000002c00000000020000000220000600b),
  (0xb8b8123833040e0e0121c15040707012090505888681022220409c9c12160e070583c1e1610048ccb41033330486c50101b1b04, 0x940000005c000130250000940000006e00010820000080000000d007c0f81e06a0000a01d0000740000000006c000000480240b80d024054060080580000d01904c0000e01b00006c000000520000881800006000000),
  (0x8bc9c102f2f040d0d0123c38040f0f0121d1307074501e1d160488c6c102323048a08410282804844282a110b070442c28110c07, 0x94000130330000cc000000000b4000000780001702d0000b4000000620301201503008c0880b0860001602b082000148280000a00000007e0000e02700009c0000006405c0b80a08a068120230460780f80d0840bc11019),
  (0x89474122a23040a8a8123028040c0c012352e040d4d4103939048fcf0103f3f0485c3c1c17170489070102424048a48810292904, 0xbe000218420ba00020840000100000000b60001f83e0000f8000000b20001703d0000f4000000000ec0000008e0001e03b0000ec000000a40841d0390001080000009c0001b8360000d8000000980001a8340000d000000),
  (0xacac123129040c4c412362f040d8d8123a34040e8e8103d3d04904fc104141048603828180f0a860401e181104060441e251907, 0x134000000ce0002604b00012c000000ce00025049000124000000ce0001e04800012000000000118000000ac00023846000118000000a807c1901e05e0c0188150c40b02282f0ce0001c0440881401c02b08a04418823),
  (0xc8c8123730040dcdc123b35040ecec123e39040f8f81040400490904104242048482c28120b0b848301c120c0a07878122b2404, 0x2d85a000000000000000002c858000000000000000002385700000000000000000000000ce0002b055000154000000001142a0530000000001e000144290500000000002f000000000000ce0002704d),
  (0x464501308050444c3c110e0b04428201107050480c581c03170780d081003040383420200d090887c5c101f1f048b09412322a04, 0x2c000000001bc0286a000020000000000180000000000c000000000040000000010c31050000000000420000003386600000000000000190320630000000006100000027860000000000000000002f85e0000002e85c),
  (0xcb89c1138340442418172721044584411332e04430241f211a044b49c131a14044403011262104c503c130f0b0448068130b0804, 0x2081307a0000b400000000194470780001fc0e0760000ac00000000094000000000bc3f0740001ec0a07300006c000000001dc088710000640000000004c000000001d40606e0001c80486c000040000000001c00386b),
  (0xc34241f403d045080c11120d07c785c133d3904505001118120449478133934044fcf413171104cd0b8113c39044745c13110c04, 0x3108b0000002b088000198000000000000008700000027886000234238840001540000000016000000000154000000002241e081000118000000002281c0800002141707d0000ec000000001080000000020c11079),
  (0xc0d0011030104, 0x3388c00000000000)
]

private def coverRow12 : List (ℕ × ℕ) := [
  (0x8484120b070702c201e191304064641008050584c381013130483828100e0e048281c100a0707028281207040401c1c10040404, 0x2c0000001c0140280402202803803018000048080000200000001a03407004012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x86c50101b1b040888812150f0405454122f28040bcbc101a1a04840281e100b040402c1e2821040a0a01014140403c3c12211904, 0x52000080180000600000000004c0000004200006012000048000000340000a01300004c0000000003c0000002e01c0700a03800004811022034048060280000800f00003c0000000002c00000000020000000200000600b),
  (0xc0c01209050587054101c1c048f0d8103c3c0488c68102323040a4a412160e070583c1e1610048d8bc10363604830201c0c0808, 0x88000000ea07c0f81e06e000108200000800000005c000118220000880000006a0000a01d000074000000000640000004c0240b80d024054060080580000e01b0460000d019000064000000640580b8150620c41980a),
  (0x8c4a4103131040dcdc121d1307074501e1d1604904f0104141048906c102424048a888102a2a04844282a110b070442c28110c07, 0x940001182f0000bc000000000b400000074030130150300940800b0860001602b0780001702d0000b400000082000148280000a00000007e0000d02700009c0000006605c0b80a08a0701302504a0780f80d0880c01201b),
  (0x89874122c24040b0b012322a040c8c8123830040e0e0103d3d0485c3c1c171704915041045450489470102525048ac8c102b2b04, 0xc0000218420bc00020840000100000000b80001f83e0000f8000000b40001703d0000f4000000000ec000000a60841d0390001080000008e0001e03b0000ec0000009c0001b8360000d8000000980001a8340000d000000),
  (0xb4b412332b040cccc123931040e4e4123e37040f8f81042420492114104848048603828180f0a860401e181104060441e261907, 0x134000000dc0002604b00012c000000d800025049000124000000d40001e04800012000000000118000000ae00023846000118000000aa07c1981e0600c4190150c60b0228300e60001c0440881441c02b08a0401d025),
  (0xe8e8123f38040fcfc12433d0410d0c1046460492920104a4a048482c28120b0b848301c120c0a878501c1e1b0707878122d2504, 0x16c000000ee0002d059000164000000ee0002385800016000000000158000000ce0002b856000158000000001142a8540000000001e00014829851000000000300c60a4280300500c01481800017c000000e00002704d),
  (0x1010012443e04111101247420411d1c1049490492d28104b4b0483420200d090887c5c101f1f048b89812342c040d0d0123a3204, 0x35069000000000000000002b86800000000000000000000000ee0003386600019800000000194328640000000006200000027861000000000000ee0003005f0ee0002f05d000174000000ee0002e05b),
  (0x428201107050480c3c2a03110700c481e034b0400c100e2016070805c1e20180409c9c12352d040d4d4123b33040ecec12403904, 0xc000000000040000000014c328620001cc3c878000000000610000003b8760000000000000010c318510000000004200000039872000000000000000003806f000000000000000003706d000000000000000003606b),
  (0x4584411363004430241f221a044bca4131a14044403011282204c503c130f0b0448468130b0804464501308050444c3c110e0b04, 0xac00000000088000000000c0480850002300a084000064000000002200808100006c0000000004c000000002180607f00020c0487d00003c000000002080387c00002c000000002000287b0000200000000001800000),
  (0xc785c13423d04521181118120449878133d3704c5c4411454204cdcc0111d1704504f413110c04cc0a4110906054f0dc13292204, 0x2842789700027823895000158000000001840000000017c000000002681e09200026c1c091000118000000002581708e000108000000000ec000000002501208b00024c1188a0001d04f8890000b40000000023c0d087),
  (0xc0d2411030104c9c781349460452c0c130d09074b89c134642045292411120d07, 0x3b8a0000000000000000003889d0000003389d0001d8000000000003189c0001c8000000002842b8990001980000000000000098)
]

private def coverRow13 : List (ℕ × ℕ) := [
  (0x8888120b070702c201c0805058684c101a1a0484c381013130483828100e0e048281c100a0707028281207040401c1c10040404, 0x2c0000001c014028040220280380301a034070040180000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x8e4c41039390408c8c12150f040545412312a040c4c4101b1b04840281e100b040402c1c1414048a888102a2a0403c3c12221a04, 0x460000d0190000640000000004c0000003e00006012000048000000340000a01300004c0000000003c0000002e01c0700a038000048110220340480600002c000000280000800f00003c00000000020000000200000600b),
  (0x824141432320487454101d1d04900e4104040048906c10242404858381c160f0785840102b2b04830201c0c080887050101c1c04, 0xee084108200000880000006e0000f81e00007800000056000118220000880000006a0000a01d0000740000004c0240b80d0240540600805a0000e01b000064000000640580b8150620c41980a0520000801800006000000),
  (0x8ccac103333048784c1c1e140787858103a3a0491900104646048947010252504844282a110b070442c28110c078b08c102c2c04, 0x940001182f0000bc00000078030130150300940800b0860001682c0000a8000000720001582a0000a800000082000148280000a00000006605c0b80a08e0701302504a0801080d08c0c01201b07e0000d02700009c00000),
  (0x89c78122e25040b8b812342c040d0d0123b32040ecec12170f0705c5c1041410492d18104b4b0489874102626048b490102d2d04, 0xc0000218420bc00020840000100000000b80001f83e0000f8000000b40001583d0000f4000000c607c1e03b000108000000000e00000008a0001c8380000e00000009c0001b8360000d8000000980001a8340000d000000),
  (0xbcbc12352d040d4d4123c33040f0f012423a041090812180e0a0603c2a181007860441018110711d1c124f4b0413d3c12271a07, 0x134000000e00002604b00012c000000dc00025049000124000000d80001c848000120000000aa084198200600c4190150ca0b4238300ea0001d04608c1441d02c000110000000ae000228440001100000008e0401e025),
  (0xf4f412433b0410d0c1248410412120104c4c048482c28120b0b848301c120c0a9493c1052520487c501c1f1c0707c7c122f2604, 0x16c000000fc0002d059000164000000f800022858000160000000001580000011a11c2a8540ec1d83b820118148298510a2190298300d20002b856000158000000ca0a4280300500c01481800017c000000e40002704d),
  (0x92508104949049351c104d4d04141401254520415150120d080803424222015078805c102020048c09c12362e040d8d8123d3404, 0x1140003606b0001ac000001140002b86a0001a8000000001a0000000f2000348680001a00000000019c33866000000000641100dc3186211400027861000184000001080003005f1040002f05d000174000001000002e05b),
  (0x1393812514c0414544105353049555010555504884581c21170788460102828048dcbc103737048f8d4103e3e04910f010444404, 0x3487a00000000000000000000001140003c8780001e00000000010c32851000000000420000003a87400000000000114000390710001c4000001140003806f0001bc000001140003706d0001b400000),
  (0x41c141203550400c100e190f0a864441c1912078a47c102929048e0c0123f36040fcfc12453d0411514124a430412928124e4804, 0x400000000000450890000000000000014c338640001d4440870000000006b00000039885000000000000000004208300000041081000000000000000004007f000000000000000003f07d000000000000000003e07b),
  (0x430241d393204c8c6c11312b04c6c5011100c04c503c112a2304c3c2c11221b04c2c20130805044685011130f044382c110a0804, 0xc052099000088000000002800a098000064000000002700809500006c000000002680609300004c0000000025c0489100003c00000000258038900002500288f00002c00000000020000000000180000000000c00000),
  (0x460481347410453d3011271f04c5c4413413a0452d1c111e1704ce8c811464104c443011090605cc8ac11403a0445844132b2304, 0x1ac000000002c8228a80001580000000017c000000002bc1d0a60002b81c8a500011000000000108000000002a8158a10000e0000000002a41209f0001d85a09d00029c1189e0000a8000000000b00000000028c0d09b),
  (0x303530440c0413191204d4d40115503044846413281f04d413011545304c34241d302804d311c11120d0754940131f1704, 0x450b800000000000000000430b50000003c8b50002240000000000000000000000398b30002e4348b10001e000000000000328b00001d0000000002d82b8ad00022c5c8ac0001a0000000002dc278ab)
]

private def coverRow14 : List (ℕ × ℕ) := [
  (0x8888120b070702c201c0805058684c101a1a0484c381013130483828100e0e048281c100a0707028281207040401c1c10040404, 0x280000001c014028040220300380301a034070040160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x8eccc103b3b0408c8c12150f040545412332b040cccc12100a078402c10100b0706c6c101414048ac88102b2b0403c3c12221a04, 0x3e0000d01900006400000000048000000420000581400005000000034000098120000480000002e01c0700c038000048110220340480600003c00000000028000000260000800f00003c00000000020000000200000580a),
  (0xb4b4121d150407474103434048906c1024240490cec10434304858381c160f0785840102c2c04830201c0c080887050101c1c04, 0x900000006e0001082000008000000000078000000620000981d000074000000560000f81e0000780000004e0240b80d0280540580805a0000e01b000064000000680580b8150660cc1a80c0520000801800006000000),
  (0x8d4b0103535048784c1c1e140787858103c3c048947010252504844282a110b070442c28110c079290c104a4a0482414162d2304, 0x940000f82e0000b80000007a02c138150300980800a0860001682c0000a800000082000148280000a00000006a05c0b80c0900701382604c0881180d08e0c81281b0720001582a0000a8000000f008c1182207e0000d024),
  (0x15554122f25040bcbc12362d040d8d812170f0705c5c123d34040f4f410444404898741026260494128105050048b890102e2e04, 0x110000000bc00020840000100000000b80001f83e0000f8000000c60841e83c000108000000b40001583a0000e8000000000e00000009c0001b8360000d80000008a0001c8380000e000000098000188300000c000000),
  (0x8dcb8103737048f8d4103e3e048603828180f0a860401e181104060441e453c0411514104b4b0489c681c271b0789c7812555004, 0xe00002604b00012c000000dc00025049000124000000b008c1a8220640cc1a0150ec0b4240320ea0001d84708e1501d82c0d80001c84600011800000000110000000a00401e82603a0c80980f0c0000218420a400022844),
  (0x918f4104646048482c28120b0b848301c120c0a93110104c4c0414544121f140707c701c1f1f0496554105959048c09810303004, 0xfe0002d059000164000001381202c0570ee1dc3c0221361542b0540a81982b0320fa0002285300014c00000000144000000ce0a4280320500c81481800017c000000ca00029051000144000000e40002704d00013400000),
  (0x14948120d0808034242056560497164105c5c04880541e20170408080123122070c48c1e3127048e0bc103838048fcd8103f3f04, 0x1a8000000001a43486800000000066000190000000f400032864000190000001120dc3186213200027861000184000000ac04c280320480c80d01210a0003005f1060002f05d000174000001020002e05b00016c00000),
  (0x16968125e5c0417978122116070845c1e2118040a0a0123930040e4e4124037041010012473e0411d1c124d45041353412524b04, 0x1e4000001160003d0790001e40000013610c3b0540c22202784213c0003a8740001d00000012c000390710001c4000001280003806f0001bc000001240003706d0001b4000001200003606b0001ac0000011c0002906a),
  (0x8643c2a191107064481e291f040a4a4123a3104904e010414104920fc1048480493918104e4e0494d301053530495d4410575704, 0x158348660001d44488800000000074000000398860000000000013c0004288413c000418820002080000013c000408800002000000013c0003f87e0001f80000013c0003e87c0001f00000013c0003287b0001ec00000),
  (0xc8c812423904109081249400412524124f470413d3c12544d04151501258520416160125b560416d6c105d5d0497d78105f5f04, 0x4b095000000000000000004a0930000000000000000049091000000000000000004808f000000000000000004708d000000000000000003d08c000000000000000000000013c0004588a00022800000),
  (0xc503c112b2304c3c2c11221b04c2c20130805044685011130f044382c110a080441c1412031e0780d7c100304038a880102a2a04, 0x2ac058a3000048000000002a4048a200003c0000000029c038a1000294028a000002800000000020000000000180000000000c00000000004000000001804d8880000004f09d000000000000000004c89800000000000),
  (0x5412c111e1704cf0d013110c045291011090605cd0b011433c0445844132c2304430241d3b3404c8c6c11332c0444030131b1404, 0x11000000000108000000002e8158b20002ec128b10000e0000000001dc628af0002dc0f8ae0000a8000000000b0000000002cc0d0ac0000c85a8aa000078000000002c0098a80000640000000006c000000002b4080a6),
  (0x4846413281f04c34241f5651045716811312804448341f514b04c7c5c1159560446048134b440449c7c11555104c5c4413443c04, 0x23c00000000338398c4000000338c200032c328c10001e40000000021000000000268660bf00031c290bd000320278bc000190000000001d00000000030c228b900017c00000000144000000003001d8b80002f81c8b6),
  (0x3035d0440c0413322804d7568115f0304c6448113a3204d6958115e5d04, 0x4f0cd000000000000000004b8ca000000458ca00027400000000000438c9000260000000003383d0c600022800000)
]

private def coverRow15 : List (ℕ × ℕ) := [
  (0x8888120b070702c201c0805058684c101a1a0484c381013130483828100e0e048281c100a0707028281207040401c1c10040404, 0x280000001c014028040220300380301a034070040160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x8f4d4103d3d0408c8c12150f040545412100a078402c10100b0706c6c12352c040d4d4101414048b088102c2c0403c3c12221a04, 0x3e0000d0190000640000000004800000042000058140000500000003001c0700c038000048110220340480600003c000000340000981200004800000000028000000260000800f00003c00000000020000000200000580a),
  (0xb8b8121d150407474103636048906c10242404918f410464604858381c160f0785840120c080703020202d2d0487050101c1c04, 0x90000000720001082000008000000000078000000600000981d000074000000520000f81e0000780000004e0240c00d0280580580805c0000e01b06c05c0c01606a0d41b80c000064000000560000801500005400000),
  (0x8dcb4103737048784c1c1e140787858103e3e048947010252504844282a110b070442c28110c0782414164e460413938122e2304, 0x900000f82c0000b00000007a02c1381602a0980800a08a0001702d0000a0000000820001582a0000a80000006e0600c00c0940701382604c0881180d0920d01281b0fc08c11822066000148280000a00000007e0000d024),
  (0xc0c0125b550416d6c12382e040e0e012170f0705c5c123f36040fcfc12261d0409898104747048bc90102f2f049553810555504, 0x100000000a000021842000108000000ba0001f83e0000f8000000cc0841e83c000110000000ac0001483a0000e80000009c0001c8380000e0000000000c8000000980001802f0000bc00000086000198320000c800000),
  (0x8e4bc103939048603828180f0a860401e181104060441e4037041010012483e041212012271a0709c6c1e271e0413d3c12302504, 0xe20002604b00012c000000b608c1b8220680d41b0160f20b8250340f00001d84909215c1d82d0de0002404700011c000000d200019846000118000000a60401e82603a0d00980f0c200022844000108000000be00020840),
  (0x8482c28120b0b848301c120c0a924fc104949049411c1050500487c501c1f1c0707c7c105656048c498103131049816c10606004, 0x13e1282d85a0fa1f43f02213c1602c8570ae1a82c8341040002b0550001540000010000021854000150000000d60ac298520540d0158150001800000000013c000000e60002704d000134000000c60002804f00013c00000),
  (0x1454412574f0415d5c122015078805c10202004171701264600419190123222070c88c1e3227048e8c0103a3a04904e010414104, 0x1a0000001220002806700019c000001180e4330651380002886400019000000000188000000f600031862000188000000b204c298340480d00d0121100003086010c0002f85e000178000001080002e85c00017000000),
  (0x884581c211707884601267640419d9c12281b070a0a0123b31040ecec1242390410908124a400412928120d08080342422514804, 0x13c1143c8570c822c288441620003c07711c0003d87a0001e8000001180c03b0750001dc00000132000398720001c80000012e000388700001c00000012a0003786e0001b8000000001b43686c0000000006a12600034868),
  (0x8a4701c2925078a47c102929048f0c812433a0410d0c124b410412d2c12524904149481258500416160125d56041757410616104, 0x13c1043585708015c2082a1660003a0890002240000015c0004408715800043085000214000001540004208300020c00000150000410810002040000014c0004007f0001fc000001480003187c0001f0000000001e800000),
  (0x93108104c4c0494d281053530496544105959049795c105e5e04989701062620419594126967041a5a412190f0a864441c191207, 0x1660004b896000258000001660004a89400025000000166000498920002480000016600048890000240000001660003d88f00023c00000000234000001420004708d000234000000001643686a0001e04608b00000000077),
  (0x96948105a5a0497d60105f5f0498d741063630499984106666041a1a0126a69041a9a8122a20040a8a810333304910ec10444404, 0x540a700000000000000000530a500000000000000000520a300000000000000000470a20000000000000000000000166000508a0000280000000000004e09b00000000000000000000001660004c89800026000000),
  (0x428201107050480c502a03170700c801e036a0400c100e2b1e078ac84123428040d0d012453c049350c104d4d049512c10545404, 0xc00000000004000000001ac4f86a0002705a09d00000000064000000598b2000000000000001844f08b000000588b00000004d0af00000000000000000570ad000000560ab00000000000000000550a900000000000),
  (0x430241f2d23044f4d813231b0444030131b14044d4b413140f044b08c130f0b044886c130b0804c2014111a140444c3c110e0b04, 0xd0660c10003240d0c200007800000000318098be00006c0000000030c080bc00006400000000300058b9000048000000002fc048b800003c000000002f4038b70002ec028b6000028000000000200000000001800000),
  (0x581701118120449c7c134f470456d5813171104d1cf811554f044785c133e3604c4430110906055391c13362d04518f811161104, 0x188000000001dc0000000018000000000360218cf00013c0000000035c1d8ce000350198cb0001080000000011000000000340148c8000344128c70001f46e8c50000c8000000003340f8c40000a0000000000b400000),
  (0xccca0136561045a5a0131912044f0cc13615c044846411676504ca07c130d0907d7158116461044c8a011120d07c7c5c13564f04, 0x4d0e20003a0470e000028000000000000450df00026c000000003943d8db00026c00000000234000000003983a0da000000358d9000384318d60001e80000000021c00000000274718d5000378288d3000370280d2),
  (0xc0da011030104da194116a0304, 0x598e700000000000000000508e40002c800000)
]

private def coverRow16 : List (ℕ × ℕ) := [
  (0x2c201e231a0408c8c100805058684c101a1a0484c381013130483828100e0e048281c100a0707028281207040401c1c10040404, 0x22030038030200000580a0000280000001a034070040160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x900dc104040040909012150f040545412100a078402c10100b0706c6c12372d040dcdc101414048b48c102d2d0403c3c120b0707, 0x3e0000b0150000540000000004800000042000058140000500000003401c0700c038000048110220340480600003c0000002c0000981200004800000000028000000260000800f00003c000000000200000001c01402804),
  (0x14948121d150407474103838048946c10252504858381c160f0785840120c0807030202249400412524102e2e0487050101c1c04, 0xa0000000720001082000008000000000078000000600000981d0000740000004e0240d00d0280600580805c0000e01b06c0640d01806a0d41b80c0520000f81e00007800000000054000000560000801700005c00000),
  (0x8784c1c1e14078785812392e040e4e412090505844282a110b070442c28110c07898701026260410504122f24040bcbc12524904, 0x7a02c1381802e0980800a08c0001702d0900000f82c0000b0000001040901202306e0680d00c0940701382604c08c1200d0920d01281b0860001582a0000a8000000000a00000007e0000b0220000880000006400014828),
  (0xc4c412170f0705c5c12615a0418584123a2f040e8e8124238041090812271d0409c9c104a4a048c0941030300496948105a5a04, 0x108000000ce0841e83c0001140000009c00020840000100000000b00001f83e0000f8000000ac0001483a0000e8000000a00001c8380000e0000000000c4000000980001802f0000bc00000082000190310000c400000),
  (0x860401e181104060441e3b30040ecec1267610419d9c1243390410d0c12281a070a06c1e281e0492d04104b4b0414d4c12312604, 0xf80b8250340f60001d8490921641d82d0e20002604b00012c000000c20002704d000134000000d60002404700011c000000a80401e82603a0d00980f0c6000230450d20001904400011000000000100000000be00021842),
  (0x848301c120c0a910e81044440493108104c4c0487c501c1f1c0707c7c12544a0415150123227040c8c8105b5b048603828180f0a, 0x1421682d8590b21b02d8341080002c05700015c000001000002b055000154000001140ac2a0530540d015817000188000000fc00020851000144000000e60002804f00013c00000000134000000ba0901b8230680d41b018),
  (0x8805c102020049552c105555049714c105c5c048cc8c1c3324078cca0106262049b19c106c6c048f0c4103c3c048482c28120b0b, 0x13a0002906500019400000128000348680001a00000012400027064000190000000b604c2a0340440d00b01211000031862000180000000f0000308600001800000010c0002f85e000178000001441282e85c10220441023),
  (0x98d6c106363041a1a012291b070a4a412706c041c1c0123d32040f4f4120d08080342422453b0411514124d43041353412201507, 0x14e000308790001e4000000001dc0000011e0c03b0750001e8000001180003c0770001dc00000134000398720001c8000000001bc3786e0000000006c130000388700001c00000012c0003586a0001a80000013e0e433866),
  (0xa8981e2a1f040a8a8123e2d078f8cc12463c0411918124e44041393812564c0415958125d540417574122116070845c1e211804, 0x841642182a18c0003a089000224000000da0582d8341620004408715e000430850002140000015a0004208300020c000001560004007f0001fc000001520003f07d0001f4000001421183e0590ca238290451680003d87a),
  (0x15d5c125e55041797812645c0419190126962041a5a412190e0e8643c28190f0e864441c1912071b5b4127370041cdcc122a1c07, 0x2540000017a0004a09300024c0000017600049091000244000001720003c090000240000001041742e82319a16c3786c0d81b8378351981ec4788e1662804687a00022c000001480004608b00022c0000014210c45059),
  (0x9a98c106a6a049b9a0106e6e041c5c4127573041d5d4122b1d078ac80102b2b040d0d012473d0411d1c124f450413d3c12574d04, 0x194000538a600029800000194000460a50002940000000028c0000016c000520a300028c000001901404f89e1940004e89c00027000000000270000001860004d099000264000001820004c09700025c0000017e0004b095),
  (0x1d1d0127675041d9d8122c1e078b084123529040d4d412483e049411810505004961381058580497d58105f5f049957410656504, 0x1940005b0b50002d40000000018c5088e0000005a0b30000004d8b200000000000194000588b0194000578ae0002b800000194000568ac0002b000000194000558aa0002a800000194000548a80002a000000),
  (0xd8d8103f3f049451c105151049653c105959049815c1060600499978106666049ad90106b6b049bda4106f6f049c9b410727204, 0x618c200000000000000000608c0000000000000000005f8be000000000000000005e8bc000000000000000005d8ba000000000000000005c8b800000000000000000520b700000000000),
  (0xc2014111a140444c3c110e0b04428201107050480c4c3a03180700c641e03760400c100e22140a8885c1c2220070888812362a04, 0x350028cf00002800000000020000000000180000000000c00000000004000000001bc4106e0002d0660cb000000000a8000000650c9000000000000001b45106c000274640a00000000006500000000000000000630c5),
  (0x5492813382e0445844110c090752504132e2404500e013241b0444030131b14044dcb813140f044b490130f0b04c2c2011231b04, 0xc4000000003980f8dd0000b4000000000d0728db0000a0000000003880b0d900007800000000378098d700006c00000000370080d500005400000000368058d200004800000000360048d1000358038d000003c00000),
  (0x5b1a011120d07c7c5c135b530446048116762044a07c13534a04c5c4411615b04d2904115a53044785c11090605c443013413804, 0x1dc000000002807e0ee0003dc290ed0003d4270eb0001e80000000018000000000188000000003c0208e80003c41d8e7000134000000003b0190e300010000000000114000000002047b0df0003a8128e00003a4148e1),
  (0x4b08811483f04dc5b411757404cd0a413191204db5a0117371044f8d011211904da18813291f045c1b4130d09074cca413625b04, 0x3140000000040c520fd0002d40000000040c4d8fb00040c468f9000404460f800028c000000002c0000000002a0000000003f83c0f40003fc3a0f300022c00000000000368f200021c000000003e8308ef),
  (0xc0dd011030104c8864133f3404dd1c411760304, 0x651020000000000000000063900000000621000000005b10000032400000)
]

private def coverRow17 : List (ℕ × ℕ) := [
  (0x2c201e241a0409090100805058684c101a1a0484c381013130483828100e0e048281c100a0707028281207040401c1c10040404, 0x220300380301c0000580a0000280000001e03c080040160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x8543c10151504094941243390410d0c12100a078402c10100b0706c6c12392e040e4e4101414048b890102e2e0403c3c120b0707, 0x4200005814000050000000000480000003e0000b0150000540000003401c0800c0380000481102203c048060000340000002c0000981200004800000000028000000260000700d000034000000000200000002001402804),
  (0x15958121d150407474103a3a048986c10262604858381c160f0785840120c080703020224c430413130102f2f0487050101c1c04, 0x8c0000006a0001082000008000000000078000000640000981d000074000000520240d00f0280600580805c0000e01b0700640d01806e0dc1c80c0480000f81e00007800000000054000000560000701700005c00000),
  (0x87858125f560417d7c120905058ecbc103b3b04844282a110b070442c28110c0789c701027270411110123025040c0c012564c04, 0x8c0001702d0820001802f0000bc0000010c098130250900000f82c0000b0000000720680d00c09c070148280500941300f09a0d81381b0860001582a0000a80000000008c000000780000b0220000880000006000012023),
  (0x15d5c12170f0705c5c123c30040f0f012675f0419d9c12453a041151412281d040a0a0104d4d048c498103131048784c1c1e1407, 0x100000000d20841f83e000114000000b00001e03b0000ec0000009800020840000100000000a6000120330000cc000000a00001a8340000d0000000000bc00000094000190310000c40000007e02c1481802e0a00700a),
  (0x860441018110718180123d31040f4f4126e67041b9b812463b041191812291a070a46c1e291e0493910104e4e048c89c10323204, 0xfe0001e84d09a1741e82d00012c000000da00025049000124000000b40002604b00012c000000d60002404700011c000000ac0381f82803a0f80980d0c8000230450cc00018044000110000000b80002184200010800000),
  (0x9d1b81074740491cf01047470487c501c1f1c0707c7c124f450413d3c12584d0416160123328040cccc12180e0a0603c2a181007, 0xea0002d059000164000001040002c05700015c000001180ac2b0550540d81581700018c000000fa00029852000148000000f600020851000144000000e60002804f00013c000000c20981c82506c0dc1c0181000b827036),
  (0x8805c1020200496538105959049855c106161048d0901c3425078d0a412120b0a0482c2e120c0704830286868048f8c8103e3e04, 0x13c0002a06700019c00000128000330650001940000011e00026062000188000000f204c2b03e0440d80b0121100003206314e1383086014c2985402514a1782f85d0ba1b82f836000164000001080002e05b00016c00000),
  (0xa8981c2a2a049a580106969041bdbc120d080803424223f33040fcfc127974041e5e412483d0412120125046041414012201507, 0x621741901d0001f8000001540002d0760001d8000000001d0000000001c4388700000000006e134000398720001c8000001140003a8740001d0000001300003686c0001b00000012c0003586a0001a8000001400d434868),
  (0x900b81e403404924f8104949049451c105151048844c2821140a884581c21170788460125a4f04169681262580418988122a1b07, 0xde0583c836168000440871640004208300020c0000016000041081000204000000e20e03083706c180270281701184005d0ce2442a04516e0003f87e15c0003e87c0001f0000001580003d87a0001e8000001240c83c878),
  (0x864383a190f0a0643c3a191107064481e6a61041a9a8127068041c1c0122b1c070ac9c1e2b1f040acac107575049f5e4107d7d04, 0x10c184308251c817c3886e0dc1c0388371c61fc490911802904807e17e0004788e0002380000017a0003a88d0002340000014a10c4605d0841742182a1940003b88b00022c00000000224000001440004508900022400000),
  (0xa01f4108080048b0741e2c20040b0b0123525070d4c01c353504928fc104a4a04949201052520496d40105b5b0498d6410636304, 0x174000510a1000284000001981405009f1c00004f09d0002740000014a0f04e05d0761741e0220002740000018e0004d0990002640000018a0004c09700025c000001860004b095000254000001820004a09300024c00000),
  (0x8d8a81036360492d001253490414d4c125c51041717012645a0419190126b62041adac127169041c5c412766f041d9d8107a7a04, 0x1cc0004d8b50002d4000001ba0005a0b31b6000590b10002c4000001b2000580af0002bc000001ae000570ad0002b4000001aa000560ab0002ac000001a6000550a90002a4000001a2000450a300028c0000000028400000),
  (0x1757412655b0419594126c63041b1b012726a041c9c8127770041dddc127b75041edec107e7e04a0a00108282048b4781e2d2104, 0x310000001cc000618c2000308000001cc000608c0000300000001cc0005f8be0002f8000001cc0005e8bc0002f0000001cc000510bb0002ec000000002e40000019c0005d0b90002e4000001c61905c0911cc0005b8b6),
  (0x1f1f0127f7a041fdfc10818104a0e0810838304888502a221707088801c2222048dcac103737041050412544a0415150125d5204, 0x5d0cf00000000000000000000001cc000670cd000334000000001bc5386e000278660a40000000006700000000000000000650c900000000000000000000001cc000638c6000318000001cc000628c4),
  (0x8e0b010383804908d4104242049552c125e53041797812665c0419998126d64041b5b412736b041cdcc127871041e1e0127c7604, 0x700df00000000000000000640de000000000000000006e8dc0000006d8da000000000000000006c8d8000000000000000006b8d6000000000000000006a8d400000000000000000698d200000000000000000688d0),
  (0x4685011130f044382c110a080441c1412030f0e00c3c3e03100a00c442a03120780e0c1003040388c4c3a23180788c6410231907, 0x2800000000020000000000180000000000c000000000040000000039074885000000000700001bc5386e0000000005d000398740e7000000730e5000000000000001c4430700002dc718e2000000658e1000000000b5),
  (0xce8bc11161104430241d4c4404cbc9413251b0450ce811100c04c6c5011392f04c503c112e2504c3c2c130b08044906c13080504, 0x4000f8f90000b4000000000d8808f700008c000000003f80b0f50003e8098f30000780000000006c000000003e0070f0000054000000003d8058ee000048000000003d0048ed0003c8038ec000034000000003c4028eb),
  (0x5d1bc131f170446048136057045b9a011291f04d5d341317110459d80134d44044785c115f57044241817110c04d10e811564d04, 0x1d0000000004502a1090001f800000000440261060001640000000018c00000000430209040004341e90300012c00000000420180ff0001140000000010000000000214890fc00041c138fd000414120fb0000bc00000),
  (0x52d04137a7504601f813352a04c644813756f045f5e81140350448464132a1f04dbda0130d09075e5d411342a04448341f686004, 0x32400000000484511180002e4000000004884d91700048c4811600047445113000284000000002cc000000002d40000000046c3b9110004643a90f0000003790e0002240000000021c000000002908d10b0004542d10a),
  (0x303810440c041f817e0460c0c13221904d04d4137e7a0460a04112d2204, 0x731240000000012400000067120000394000000000006591f0000006411e0004945d11c0003340000000035000000)
]

private def coverRow18 : List (ℕ × ℕ) := [
  (0x2c201e251b04094941008050586c4c101b1b0484c381013130483828100e0e048281c100a0707028281207040401c1c10040404, 0x220300380301c0000580a0000280000001e03c080040160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x8543c101515040989812463b041191812100a078402c10100b0707070123b2f040ecec1014140403c3c122f25040bcbc120b0707, 0x420000581400005000000000048000000380000b0150000540000003401c0800c03e0000481102203c048060000340000002c000098120000480000000002800000000020000000260000700d0000340000002001402804),
  (0x7878125a500416968103c3c04830201c0c080889c7010272704858381c160f078584012504604141401030300487450101d1d04, 0x80000000600001202300008c0000000006c000000700640d01806e0dc1c80c0640000981d000074000000520240d00f0280600580805c0000f81e0480000e01b00006c00000000054000000560000701700005c00000),
  (0x7c501e1f16048f4c0103d3d04844282a110b070442c28110c0799168106464048a0741028280411d1c123126040c4c4121e1504, 0x2e0a00700a08c0001702d0900000e02c0000b0000000720680d00c09c07c148280500941300f09a0d81381e07c0001802f0000bc000000860001582a0000a80000000008c000000760000b0220000880000006a00010820),
  (0x85c3c1c17170416d6c123e31040f8f8126d64041b5b412291e040a4a412483c0412120123227040c8c81051510482414161f1307, 0xd608420840000114000000000f4000000b00001d83a0000e8000000940001f03d0000f4000000a20001a8340000d0000000a6000120330000cc00000098000190310000c4000000000bc000001140981302508202c14818),
  (0x97144105c5c048fcc8103f3f041959412493d041252412756d041d5d4122a1b070a8701e2a1f049491c105252048cca010333304, 0xf60001f04f00013c000000da0002604b00012c00000000124000000d00002404700011c000000b400025049000124000000ac0382082803a1000980d0c8000230450cc00018044000110000000b80002184200010800000),
  (0x928f8104a4a04880501c201d0708080127c75041f1f01253480414d4c123429040d0d012180e0a0603c2a1810078604410181107, 0x1040002c05700015c000001200ac2b0550540d81581700018c000000de0002d059000164000000fa00029852000148000000e200028850000140000000c40981c82506c0dc1c0181000b8270360fe0001f84d09a1781f82d),
  (0x951241054540497548105d5d048d4941c3526078d4a812120b0a0482c2e120c07048302a665b04199981240330410100106e6e04, 0x1280003406700019c0000012400033065000194000000f204c2b0400440d80b0121100003206315c1383106115a2b45782515817c3005e0bc1cc3003611a0002505d000174000001080002e05b00016c0000000016400000),
  (0x99d701067670483420200d09089bd94106f6f04904d0104141041d9d8124b3f0412d2c122115078845c10212104a09f010828204, 0x1540003d87a0001e8000000001d83b075000000000731500002d0720001c80000013a000388700001c0000000001b8000001360003686c0001b00000014c0d43586a1480002a0690001a40000010c0003786e0001b800000),
  (0x93100104c4c04a1e08108787048884c2822140a888581c2217078886012554a0415554125e530417978122b1c070ac9c1c2b2b04, 0x16a0004208300020c0000014200043085000214000000ec0e03103706c1842702817a1184005e0d22582a0451780003f87e16600041081000204000001620003e87c0001f0000001740c83c8780621781901d0001f800000),
  (0x64481e5f540417d7c12685d041a1a0122c1d070b0a01e2c20040b0b0127066041c1c012776e041dddc12422f07908d4107d7d04, 0x19c2ac4a87e1900004a09300024c0000018c000490910002440000015810c4808f0841782182a19e0003b88e000238000001880004688c000230000001840003788b00022c000000e80583c83616e0004408700021400000),
  (0x9f9d8107e7e0420e0c123626070d8c41c363604a2e1c108b8b0493504104d4d049592c10565604864383a190f0a0643c3a191107, 0x1ac000430a200028800000000280000001580ec4f85e0741781d82200028c0000017e000508a0000280000001980004e89c000270000001940004d89a00026800000114188310251d21804c8980e61d43b0371d01fc4b896),
  (0x8dcac103737049390812574c0415d5c126055041818012695e041a5a4127167041c5c412786f041e1e0122d1e078b484102d2d04, 0x1fa0004f0b80002e0000001c40005b8b61c00005a8b40002d0000001bc000598b20002c8000001b8000588b00002c0000001b4000550a90002a4000001b0000540a700029c000001a2144530a51ca000520a300028c00000),
  (0x9a97c106a6a049c9a0107272049e5c0107979049fddc107f7f04a11f41084840422220122e1f078b888128e8b0423a3812372707, 0x1ec000640c700031c000001e8000630c5000314000001e4000620c300030c000001e0000610c1000304000001dc000508c0000300000000002f8000001d01905e8961fe0005e0bb1a60005f8be0002f8000001a21305d0b9),
  (0x22624108c8c04a42381090900488c502a23170708c841c2323048e0a01e382c040e0e01043430496134105858049855810616104, 0x35000000000348000001d6000698d2000348000000001d057073000290688ab00000000069000000000001d01705609620a000678ce00033800000000338000001f4000660cb00032c000001f0000650c900032400000),
  (0x910d810444404965381262570418988126b60041adac127369041cdcc127a71041e9e8128078042020012857e042161412898304, 0x668e30000000000020a000710e120a000700df00037c0000020a0006f0dd0003740000020a0006e0db00036c0000020a0006d0d90003640000020a0006c0d700035c0000020a0006b0d50003540000020a0005f8d4),
  (0x2060412867f0421a18128a840422a28128d880423634108f8f04a4640109191048904c3a24180789064102419078e4b410393904, 0x780ef00000000000000000770ed00000000000000000698ec000000000000000000000020a000758ea0003a8000000001d8450750002f0740e7000000680e6000000000bb000000728e400000000000),
  (0x86840281a110a868481e3a2e04914dc1045450413d3c1263580418d8c126c61041b1b012746a041d1d0127b72041edec12817904, 0x1d0570730000000005e000404811000000007f8fe0000007e8fc00000000000000000000000000007d0f9000000000000000007c0f7000000000000000007b0f5000000000000000007a0f300000000000000000790f1),
  (0xc2c2011251c04c2014111b140444c3c110e0b04428201107050480c2c2e030c0a00c302c030d0a80e44100304038683c381a0f0f, 0x44c0390d000034000000004480290c00002800000000020000000000180000000000c0000000000400000000428851090002b08410700000000089000000000ab00000082904000000000000003a48188900000000075),
  (0x5916c13473c0456944133c3004430241d1611045411c13302604c987011463c0444030131c14044ecc013140f04c3c2c112f2604, 0xf4000000004981211c0000bc000000004840e1190000d8911180000b40000000008c0000000047c0b11600046c0991400006c0000000007800000000468071110000540000000045c0590f0004540490e00004800000),
  (0x4d4ac11120d07db994132017045f1d811181204d956c11756e044a88013171104d6d44116d6504d451c1109060547c5c13110c04, 0x21c000000002ac9d92d0004d42d12b0004d82a12a0001b8000000001f8000000004c0251270001640000000018c000000004b81f9250004b01f124000124000000004a4181200002249a11d000114000000004a01391e),
  (0xe220c112e230463a30114e4304e0df413362b0462e2013191204508d8137d760461e0c11221904cac80130d0907dd9b811827d04, 0x5185f93d0003900000000034800000000384000000005085093900050c4f1380002f8000000005104a9370002d8000000004f843133000280000000002ec000000004f03b9320000003a1310004e83792f00021400000),
  (0x3030d07c0e3c110301044680c1f4f4304e3e30119103044906811594f04e322011908f04c8c6413433604, 0x831470000008294700000000000000000001450000007d9450000007594500041000000000000000000003f000000000520699410003a800000000000681400005206693f)
]

private def coverRow19 : List (ℕ × ℕ) := [
  (0x2c201c080505898701026260487050101c1c04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x260300380301e03c0800401c0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x8583c1016160409c9c12493d041252412100a078402c10100b0707474123d31040f4f41015150403c3c123126040c4c4120b0707, 0x420000581400005000000000044000000380000b0150000540000003401c0800c03e0000481302603c048060000340000002c000090110000440000000002800000000020000000240000700d0000340000002001402804),
  (0x7c7c125e540417978120c080703020203e3e048a0741028280485c381c170f0785c40121e150407878103232049512410545404, 0x800000005c0001202300008c000000740640d0180720e41d80c00006c000000640000901d0000740000004e0240d00f028060058080600000f81e0520000701700005c00000000054000000480000e01b00006c00000),
  (0x80541e201704844282a110b070442c28110c078fcc8103f3f048a478102929049a5781069690412928123327040cccc121f1604, 0x2e0980700a0900001802f0760680d00c09e07c1382604c0a81380f09c0e01281e08c0000e02c0000b000000088000148280000a00000006e0001702d0000b40000000008c0000007a0000b0220000880000006a00010820),
  (0x8603c1c18180417d7c1240330410100122a1f040a8a8124b3e0412d2c127369041cdcc120905058d0a0103434041555412201407, 0xda0842003f00011c000000000d8000000b40001e83c0000f0000000a20001a8340000d0000000a6000120330000cc000000940001b8360000d80000011a0ac1582a098000190310000c4000000000b40000008002c13818),
  (0x9815410606004904d0104141041a9a8124c3f0413130122b1c070ac741e2b20049f1cc107c7c0495928105656048d4a410353504, 0xe80001b84d000134000000de0002604b00012c00000000124000000d000023045000114000000ac0382002603a0fc0900d0cc000240470b000025049000124000000be00017042000108000000ba0002204300010c00000),
  (0x84781c2121041d1d0124d40041353412847c042121012574b0415d5c12190e0a0643c2a19100786444101911078d8a810363604, 0x500e0148170001940000000015c000000fe0002d059000164000000d40002c05700015c000000fa00029852000148000000c809c1d82a0700e41d0181080c0278381060001f04e09c1801f02f0e40002885000014000000),
  (0xa2e10108b8b048482c28120b0b848301c120c0a8dc981c3727078dcac12615604185841242350410908126b5f041adac12211507, 0x102000350690001a40000016413c320631622c45982a160184310600c01d4310380f60482b03f0440e00b0111120003306511e0002f85e0001780000010c0002e85c000170000001160002505b00016c000001240a42b055),
  (0xb0a01c2c2c049b180106c6c0490cd8104343049d5a810757504888581e22180408888124e410413938107d7d049613010585804, 0x621801901d0002080000014c0003a0730001cc0000013e000390710001c4000001480002c0700001c0000001540d43686c1500002a06b0001ac0000012c0003786e0001b8000000001a4000001280003406700019c00000),
  (0x13d3c1223140a08c542a23170708c601e2319042161412594d041656412918b04246441262570418988120d080803424222c1d07, 0x214000000f00e83203907018c27826184120420600d62602a047182000418820002000000015c0003f87e0001f80000013a00040880000200000001580003e87c0001f00000024e1e03c077248494930751780c83d87a),
  (0x98d60106363048b4781c2d29078b484102d2d049b584106d6d049d9ac10767604910c41c443207910dc127e74041f9f8124f4204, 0x1900004a09300024c000001a0110490910861802202819e0003c8900002400000018c0004788e000238000001880004588a000228000001440583d8380581800e01516e0004488817e0003508700021c0000016a00043085),
  (0xe0cc1c383804a19f410868604232301250430414140121a0e0e8683c281a0f0e868441c1a1207a5a441096960496938105a5a04, 0x781801e82200029c000001ae000408a000028000000000270000001980004f89e0002780000011a1903202a1d61884d89a0ea1dc3c0391d420c4c8981b82bc4b8821720004e89c000270000001940004b09500025400000),
  (0x144f81e51440496d3c105b5b0499164106464049b988106e6e048b87c1e2e22040b8b812776c041dddc127f75041fdfc12382707, 0x661801201b1c60005b8b61c20005a8b40002d0000001be000570ad0002b4000001ba000560ab0002ac000001ce144550a91cc000540a700029c000001b6000530a5000294000001b2000520a300028c000001600f451060),
  (0x1e1e01280760420200122f20078bc8c12877e0421e1c128d850423634123928078e4b01039390424a48129a960426a6812513d07, 0x314000001e8000620c300030c000001d419861098202000608c01e40005f8be0002f8000001e00004e8bd0002f4000001a81305e0bb1fe000508ba0002e8000000002e0000001a40005c8b80002e00000013207051060),
  (0x90881c24240425e5c129d9a0427674123a29078e8b4103a3a0411514125c50041717012655a0419594126f63041bdbc12786d04, 0x14e2bc5406b0003a000000000344000001da000690d1000344000001d417468098236000678ce00033800000000338000001f8000660cb00032c000001f4000650c9000324000001f0000640c700031c000001ec000630c5),
  (0x9996c106666049c190107070049e5b810797904a05dc10818104a21fc10888804a3a18108e8e04a4e3010939304890542a241807, 0x22c000708e0000380000002280006f8de000378000002240006e8dc000370000002200006d8da0003680000021c0006c8d8000360000002180006b8d6000358000002140005c8d50003540000024c1d85907523a2a06a0af),
  (0x252501298920426260109b9b04a7e74109f9f04894503a2519078946810251a078eca81e3b2e040ecec1246380411918125d5104, 0x3bc00000246000690ee0003b8000000003b00000020e000768ec0003b0000000001e046877000304750e9000000698e8000000000c02081c8738af246000730e500039400000246000668e400039000000230000718e2),
  (0x91ce4104747041494812675c0419d9c127165041c5c4127a6f041e9e81282780420a081289800422624128f870423e3c12948d04, 0x7f8fe00000000000000000000002460007e0fb0003ec000002460007d0f90003e4000002460007c0f70003dc000002460007b0f50003d4000002460007a0f30003cc00000246000790f10003c400000246000780ef),
  (0x2424012958e04256541299930426664129c970427270109e9e04a827c10a0a00486c3c381b0f0f86c40281b110a86c481e3c2f04, 0x8610b00000000000000000851090000000000000000076908000000000000000000000024600083906000418000000003ac8288c000000000770001d8590750000000006000040c8210200000080900),
  (0x8c07428303004920e81048480494d14105353049a174127266041c9c8127b70041edec1283790420e0c128a810422a2812908804, 0x2647588c000000000000000008d91a000000000000000007e919000000000000000008c1170000008b115000000000000000008a1130000000000000000089111000000000000000008810f000000000000000008710d),
  (0xc2c201308050449874111c15044503c110e0b04428201107050480c881c032e0780e801003040384c2c2e130c0a04c302c130d0a, 0x4c40392a0004bc029290000340000000002800000000020000000000180000000000c00000000004000000003988e902000000000a70000009192200000000000000484909200002c08f91e0000000008c000000000af),
  (0x5a57c134a3e0457954110c0907cf8c811171104cc89c11544a04c9c7411493e0444030131d15044f4c813150f04c3c2c11312704, 0xd80000000050c121390000b4000000000e0a01350004f80e1360000bc000000004f00b13300008c000000004e00913000006c00000000078000000004dc0712e000054000000004d00592c0004c80492b00004400000),
  (0x448341d372c04c846013746a04611f411191204da97c112b21045f1d013181104d7d5411736a044241817554a044806013110c04, 0x2bcac14a0002200000000054c2a1470005442c1480001a40000000020800000000534251440001940000000015c000000005301f1410005241b93f00012400000000230a913b0005141713d00011c000000005181293a),
  (0x4bc9013928c0466a5c11514504ce0b0138c8504c684811969204510e011231a04e15f411918c04c34241f2c2104df5d0118b8504, 0x3a00000000058c5c95900034400000000388000000005805095700057c4e9550005844b9540002e0000000002d8000000003000000000056c40950000270000000005b03b14e0005683c94f0005583514b00020000000),
  (0x40c0413130d07cc090139e9b046800c111b13074f0c013524504e6e5c119f9e044946c115d5204c9068139792046766c13453804, 0x8e9690000008e166000000839660004880000000000000165000000000000000007e9640005ac7696200041800000000000000000003f8000000005ac6995e00059c6915d0003b0000000005a06695c),
  (0x3039e04, 0x9196a)
]

private def coverRow20 : List (ℕ × ℕ) := [
  (0x2c201c080505898701026260487050101c1c04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x260380380301e03c0800401a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x8583c1016160409c9c12100a078402c10100b0792cf8104b4b0407474123e32040f8f81015150403c3c123226040c8c8120b0707, 0x4800005814000050000000000440000003401c0800e03e0000481302603c048060380000b015000054000000000300000002c000090110000440000000002800000000020000000240000680c0000300000002001402804),
  (0x7c7c120c080703020226257041898812170e0705c3c1e1710040fcfc12281d040a0a0121e1504078781033330495d2c10575704, 0x8c000000780640d0180760ec1e80e05c000108200000800000004e0240d00f028060058080600000f81e00006c000000640000901d000074000000520000681700005c00000000054000000420000e01b00006c00000),
  (0x8805c10585804844282a110b070442c28110c07900cc104040048a478102929049b588106d6d0413130123427040d0d0121f1604, 0x940001802f0000b40000007a0680d00e09e07c1382604c0ac1380f09c0e81281e0900000e02a0000a800000086000148280000a00000006a0001702d0000b400000000080000000720000b0220000880000006e00012023),
  (0x9653010595904904d01041410418d8c122a1f040a8a8124d3f0413534120905059e1b4107878048d4a010353504880501c201507, 0xbe00017041000104000000b40001c8380000e0000000000d0000000a20001b8360000d8000000a6000108330000cc000001240b01602b08c0001a8340000d000000098000190310000c40000008002c1381802e0980680a),
  (0x9916010646404908d4104242041b9b8122b1c070ac741e2b200493900104e4e048603c1c1818048d8a410363604a09e010828204, 0xe40001a84d000134000000d80002604b00012c00000000114000000b00342002603a0fc0900c0c2000250490d00002404700011c000000e00902003f000124000000ba00021842000108000000aa0002304500011400000),
  (0x84781c21210493d04104f4f041e5e412190e0a0643c2a191007864441019110796934105a5a048dca810373704a2e08108b8b04, 0x500e814817000180000001020002d05900016400000000150000000cc09c1e82b0740ec1e01810e0c02783a10c0001f04e09c1881f02f0ec00029852000148000000e800028850000140000000d40002a85400015000000),
  (0x848301c120c0a96d38105b5b048e0981c3827078e0ac12938b0424e4c12655904195941243360410d0c126f63041bdbc12211507, 0x16a18c320620c41e83203a1280003406700019c000000f20482c03f0440e80b011116000308600fe000350690001a40000011a0002f85e000178000001080002e85c000170000001120002305b00016c000001200a42c057),
  (0x99968106666049c19010707004910dc10444404888581e22180408888127a6e041e9e81250420414140108383048482c28120b0b, 0x1520003b0750001d40000014e000390710001c4000001400003a0730001cc0000015a0dc3806f1560002b06e0001b8000001440002a86d0001b4000001300003606b0001ac000000001a40000016e13c3306516c2d85c02b),
  (0x8c601e2319049450c10515104a11e41084840423230125c4f0417170120d080803424222c1d070b0a01c2c2c04a6a4c109a9a04, 0xdc26c2b04918c000430851620004208300020c0000017a00035082000208000000001f80000015e00040880000200000002861f43e87c280504a107a1800c83c8780621881901d0002280000012c0003f87e0001f800000),
  (0x8b4781c2d29078b484102d2d0499d6c106767049c59410717104914c81c453307914e0127b6f041edec1223140a08c542a231707, 0x1ac10c4808f084188218281aa0003b88e000238000001920004a09300024c000001880004688c0002300000014a0583c83a0541880e0151740004588a18400044888000220000000fa0f03303b0741942782618e12843862),
  (0xa15e810858504868383a1a0f0a0683c3a1a1107068481e52440414948128d8304236341094940497540105d5d04a826810a0a004, 0x1b4000510a1000284000001241983302b1e21904f09d0f41f03e83b1e02184e09b1ce2d04d08519a0005009f00027c000001b00003f89900026400000000254000001960004c09700025c000001660004b09500025400000),
  (0x97944105e5e04a968010a5a5049a170106868048b87c1e2e22040b8b8127266041c9c8127c70041f1f0123927070e4d01c393904, 0x1c8000588b00002c0000001a4000598b20002c8000001c4000578ae0002b8000001d4144568ac1d2000558aa0002a8000001c0000548a80002a0000001bc000538a60002980000016a0e4528a40701881c8220002a800000),
  (0x9f5c4107d7d04a19ec108686048e8a01c3a35078e8b0103a3a04a3a10108e8e04a56301095950494cf81c533f0794d14109b9b04, 0x1f2000620c300030c000001ee000610c1000304000001b8130600bf09626c26031204000518be0002f8000001ea0005e8bc0002f0000001e60004b0bb0002ec00000138070528620661881081b1cc0005d0b90002c800000),
  (0x2727010a1a104918cc1c464604aa69410a9a90497d48105f5f049a574106969049cd9c107373048bc702a2f20070bc841e2f2304, 0x34c00000000344000001b8120680cf000350000001d8000690d1000344000001fe000668cc000330000001fa000658ca000328000001f6000648c80003200000016e13c3e86520a1846389b11c2d03b860208000630c5),
  (0x9f9c8107e7e04890542a241807090881c242404a1df010878704a3e14108f8f04a5a34109696048eca41e3b2d040ecec129c9404, 0x22c000700df00037c0000027e1ec5b87a2422ac6e0b41542d05586e0003b8000002280006f0dd000374000002240006d0d9000364000002200006c0d700035c000001e01746b09b23e0006a8d40003500000021c000598d3),
  (0xa8a6c10a2a20429a98123c2a078f0b8103c3c04ab2a410acac0491cd01e47390411d1c126053049a978106a6a049d1a010747404, 0x254000690ed0003b4000000003ac000002101d0750b427a000748e80003a000000216000760eb0003ac000001e01685a89b276000670e700039c00000238000730e5234000720e300038c00000230000710e100038400000),
  (0x9d5a4107575049fdcc107f7f04a21f410888804a421810909004a5e3810979704894503a2519078946810251a07a7654109d9d04, 0x26c0007e8fc0003f0000002680007d8fa0003e8000002640007c8f80003e0000002600007b8f60003d80000025c0007a8f40003d0000002121f44907c28e318780ef28a0006d8ee1dc4186d8c5258000798f20003c800000),
  (0x2aaa812aeac042bab8121b0f0e06c3c3e1b100a06c442a1b12078f4ac1c3d2c078f4bc12483a0412120105454049ad7c106b6b04, 0x4280000024e0008590a000428000000003c4848910000000007c0001ec5b87a0000000006200041c8410624222c828b417c3bc5188528a0008210328a0008110100040400000000404000002700007f8fe0003f800000),
  (0x9d9a810767604a01d010808004a25f810898904a461c10919104a623c10989804a7a58109e9e04a8e7010a3a304a9e8410a7a704, 0x28a0008d1190004640000028a0008c11700045c0000028a0008b1150004540000028a0008a11300044c0000028a000891110004440000028a0008810f00043c0000028a0008710d0004340000028a0007610c00043000000),
  (0xaae9810abab042b6b412afae042bebc12130b0b84c3028130c0b04c342a301d0a0c0c012493b04125241255460415554126c6004, 0x85928000000000000000000000028a0009392600049800000000494929240002d49192200000000091000000000b400027078891000000000000000008f91e000000000000000008011d0000000000028a0008e11b),
  (0x9ddac10777704a05d410818104a29fc108a8a04a4a2010929204a664010999904a7e5c109f9f04a927410a4a404aa28810a8a804, 0x9c137000000000000000009b135000000000000000009a1330000000000000000099131000000000000000009812f000000000000000009712d000000000000000009612b000000000000000009512900000000000),
  (0x4382c110a080441c141203230700c901e03af0400c100e3122070c4b81e3124040c4c4124a3c0412928125647041595810616104, 0x180000000000c0000000000400000000410a3946000000000ee000000a2944000000000000003a490906000000000aa0000009013e000000000000000009e93c000000000000000009d93a0000000000000000000000),
  (0xcfccc1333270455d3013271d0444030114b3f04c7454113e3304c543c130f0b044c89c130b0804c201411261d044705411140f04, 0x5780e15600056c0b15300008000000000564091500000780000000006c0000000055c0694d000054000000005500594c0005480494b000044000000005440394a00053c02949000030000000000280000000002000000),
  (0x62e0c136e63044ac8413181104609e4136358044241815786e044806013584c04c4430116d6304d30fc110c09075896011171104, 0x1a4000000005b023164000180000000005b41f161000150000000005a41a95f000244b995c00011400000000124000000005941715d0005981295a0000d000000000588109580000e8b01550000b4000000000bc00000),
  (0xc684813948c046826c1145390448c68138c8304c34241f2c210466a5013837904448341d382c0464e3013211804de5b811191204, 0x60c4d1760005f84b1740002c8000000002e400000000314000000005e83f9700006383d96f0005ec3b96e000254000000005d43516b0002d0bc96a000228000000001f8000000005c82b1680005c42a96700021400000),
  (0x46c4c1d3d3004d511811251b04e9a8411acaa045815013241a04e866c134639046a698112f240454d18139b94046968413392c04, 0x1850004bc00000000640801840004a400000000630761810004280000000046c000000006346d97f00061c6917d0006206717c0003ac000000004040000000039400000000608599780003440000000060051977),
  (0xc0eb411030104d855013adaa046bc0c13130d07cc090116c6104eaa9811aead04, 0xa298f000000000000000009c98b0000009398b000510000000000009098a000000901890004e8000000006408598600049800000)
]

private def coverRow21 : List (ℕ × ℕ) := [
  (0xcccc10080505898701026260487050101c1c04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x300000001e03c0800401a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x8583c1016160409c9c12100a078402c10100b07934fc104d4d0407474101515048fccc103f3f0403c3c120b070702c201e332604, 0x4800005814000050000000000440000003801c0800e03e0000481302603c048060320000b01500005400000000030000000000280000002c00009011000044000000000200000002001402804026038038030240000680c),
  (0x7c7c120c08070302022170e0705c3c1e1710048a074102828041010012665a0419998121e1504078781034340496934105a5a04, 0x8c0000007806c0e01a0760ec1e80e0540240e00f028068058080600000f81e0640000901d0000740000000006000000058000108200000800000004c0000681700005c00000000054000000420000c81800006000000),
  (0x8805c12110a0a8442c1c110b0a044301c5b5b04904d0104141048a478102929049c5981071710413938123527040d4d4121f1604, 0x940001802f07a0700e00e0aa07c150290520b41500f0a80e81401e0000ac000000900000c82700009c00000086000130250000940000006a0001602b0000ac00000000080000000720000b0220000880000006e00012023),
  (0xa21f410888804908d41042420419d9c122a1f040a8a81209050593d00104f4f048d8a0103636049f5c4107d7d04880501c201507, 0xa200022844000110000000ae0001c8380000e0000000000d0000000a60001b8360000d80000012c0b81702d09e000108330000cc0000009a000190310000c40000008a0001a8340000d00000008202c1501a02e0a40680a),
  (0x90cd8104343049a16c106868048ac701c2b1d078ac801250410414140107272048603c1c1818048dca41037370497138105c5c04, 0xda0002684c000130000000e40001a84b00012c000000b40342082903a1000900c0c6000250490ca0002404700011c00000000110000000e009020840000124000000ba00021842000108000000be0001603e0000f800000),
  (0x9cd9c1073730494508105151048643828190f0a864401e191104064441c7e7e049753c105d5d048e0a810383804a4a2010929204, 0x10c0002285b00016c000000fa0002b856000158000000d40a81e82d0740ec1e01a1120c02a83a1100001f8540a81981f82f000140000000ec0002784e000138000000e800029852000148000000c20002885000014000000),
  (0x48302a5e500417978108989048e4981c3927078e4ac12695c041a5a4129b920426e6c124437041111012211507084781c212104, 0xcc1f83403a11e0003286400019000000000180000000f60482d0400440e80b0111160003186211a0002f85e000178000000f000030860000180000001080002e85c000170000001280982d05904a0e81301700018800000),
  (0xa8e6c10a3a304914e0104545049d1a010747404888581e221804088881252430414948127f72041fdfc12120b0a0482c2e120c07, 0x1220003c0770001dc0000013a0003a0730001cc00000148000390710001c40000015e0dc3806f15a0002c06e0001b8000001300003686c0001b0000001360002886b0001ac00000178154350691762ec5e82d17419c34066),
  (0xa01cc1080800494d101053530483420200d0908a29f8108a8a0497d44105f5f048b0741c2c28070b0b0109393049a974106a6a04, 0x17e00043085000214000001660004208300020c000002942044088028e520a487e16c00030882000208000001560003e87c0001f0000001840c83d87a0621981901d000228000000001dc000001520003b0750001d400000),
  (0xb4b4109c9c049ad78106b6b04aaa8c10aaaa049d5a410757504918cc1c463407918e41223140a08c542a23170708c601e231904, 0x248000000002400000018c0004788e0002380000016200048890000240000001880004688c0002300000014e0583d83a04e1980c8151700004588a1020f03503b0741a42a829192128448660dc27c2c04919000044087),
  (0x868383a1a0f0a0683c3a1a1107068481e8b7f0422e2c125445041515012948904252501260520418180122d1e070b4a41e2d2104, 0x17a1a83502d1fa1a0510a10fc2004083b1f82205009f1e22e44f0871ae0004d89a0002680000019e0004e89c000270000001aa0003c099000264000001960004c09700025c000001b610c4a093084198218251b20003c892),
  (0x1858410a4a4048b87c1e2e22040b8b8126c5f041b1b012b0aa042c2c012766a041d9d8123a27070e8d41c3a3a04a05d010818104, 0x2c8000000002c0000001e614c578ae1e4000568ac0002b0000001ca000558aa0002a80000019a000588b00002c0000001be000548a80002a0000001da0e4538a60701981c8220002b0000001ba000520a300028c00000),
  (0xa09d4108282048eca01c3b36078ecb0103b3b04a3200108c8c04a562810959504954fc1c55400795518129d93042767412615304, 0x1f2000620c300030c0000020e134610c109827c2683120c000528c0000300000001ee0005f8be0002f8000001ea0005b0b50002d40000014006453866066198108181d20005c0b71e0000488b40002d0000001ce000598b2),
  (0x11d1c12a59c0429694126254041898810abab049b580106d6d04ad6c010b5b5048bc702a2f20070bc841e2f23049ddac10777704, 0x3600000021e000588d000034000000206000678ce0003380000000033000000202000658ca000328000001d6000668cc000330000001781544086921818c6489f1242e43c862216000640c71fe000630c500031400000),
  (0x890601c242207090901283760420e0c128d810423634123c29070f0dc1e3c2d040f0f012968b0425a58129e940427a7812473407, 0x2502b4710e11582e45686e0003e8000002360006f8de000378000002320006e8dc000370000001f81746d8da0b827c2e8422480006c8d80003600000022e0006b8d6000358000002220006a8d4000350000001c4120698d2),
  (0x29a9812483507920e810484804ab29010acac042c6c412b9b5042e6e412634d0798d54126e61041b9b812786c041e1e01224150a, 0x3bc000001f815c7689f284000688ec0003b000000262000668ee0003b8000000003a800000212000758ea0003a80000017408450066242000748e823e000738e60003980000023a000728e40003900000028c1fc7187e),
  (0xa11dc10848404894503a2519078946810251a07a3a08108e8e04a5e30109797048f4a81e3d2e040f4f4129f950427e7c12a69d04, 0x2760007f8fe0003f80000022a2045e8802d03207e0fb2cc000700fa1f4448700c72720007c8f80003e00000026e0007b8f60003d8000002281d0798b9288000790f10003c40000026a0007a8f40003d000000266000780ef),
  (0xacaac10b2b2048f8ac1c3e2c078f8bc10b6b604af2e410bcbc04924d81e493b0412524105656049bd88106f6f049e5b410797904, 0x29e0007590d0004340000025022c860b91803ec528872c80008590a0004200000025c00084908000420000002281b4838b92c400083105000414000000004140000027e000819020004080000027a0008090000040000000),
  (0x21614128f830423e3c12988d042626012a0960428280121b0f0e06c3c3e1b100a06c442a1b1207a9e7810a7a704ab69410adad04, 0x470000002b20008d91a000468000002ae0008c918000460000002aa0008b916000458000000003f48a895000000000800001fc5e07e0000000006600044c8a1122a600088910000440000002a20008790e00043800000),
  (0x2faf812130b0b84c3028130c0b04c342a301d0a8c0841c303004928f0104a4a0495d1c105757049c18c127a6e041e9e812857804, 0x4b4000000004b09612b0002e89512900000000095000000000b90002807e89500036493926000000000002d40009212300048c000002d400082122000488000002be000909202ba0008f91e000478000002b60008e91c),
  (0xa421010909004a663810999904a865c10a1a104aa27c10a8a804aba9810aeae04aceb010b3b304adec410b7b7042eae812bebc04, 0x2d40009d93a0004e8000002d40009c9380004e0000002d40009b9360004d8000002d40009a9340004d0000002d4000999320004c8000002d4000989300004c0000002d40008492f0004bc000000004b4000002980009712d),
  (0x2eeec10bdbd04afef8123122070c4b81e3124040c4c4124b3d0412d2c1258480416160106464049edbc107b7b04a19e410868604, 0x2d4000a614b0003c894112000000000ac0000009294500000000000000000a214300000000000000000a114100000000000000000000002d40009f93e0004f8000002d40009e93c0004f000000),
  (0x21e1c1291850424644129a8f0426a6812a2980428a8812a9a0042a6a412afa7042bebc12b4ad042d2d012b8b2042e2e012bbb604, 0xad95a00000000000000000ac95800000000000000000ab95600000000000000000aa95400000000000000000a995200000000000000000a895000000000000000000a794e000000000000000009714d),
  (0x80c9c2a031a0700c6c1e034a0480dec100304038c88c1c3224078c894124c3e04965241059590499558106565049f1c012877a04, 0x2e8a3129000598b616b00000000138000000b5169000000b51690000000000000042cb4167000000000fa000000b3165000000b2163000000b116100000000000000000a016000000000000000000af95e000000ae95c),
  (0x44030114d4004c745413150f044fcd0130f0b04c2c2011332704c201411261d044705411140f044382c110a080441c141203150e, 0x7800000000060000000005f0069720005e405971000054000000005dc049700005d80396f000044000000005d00296e0000300000000002800000000020000000000180000000000c000000000040000000051896095),
  (0x621f813675b0442418157d72044806013110c04d6d3811716704d3900110c090745c44134034045996c133427045693813271d04, 0x140000000006381a984000254cc982000110000000001240000000063014180000628161810000d0000000006181097d0000e8c297b0000bc0000000060c0c97a0000ac000000005fc0b178000080000000005f809175),
  (0x48c68130d0907cb0841393890468e7011120d07e25f811392c0466e4c1321180446448137e720464a24112b2104dc99c13181104, 0x31c000000006d03f9950006803c9940006783c193000240000000002e4cf9900006683098f000228000000001dc000000006602c18d00021c000000006582898b0001800000000018800000000644229880006481f987),
  (0xec6ac11b9b60458d5813241a04d1ce813aba4046d6c4112f24045551c13a49c046c2ac133a2c04c6848139c93046aa9011463a04, 0x6c4759a500042000000000480000000006cc701a40006b4689a30006ac669a10003a800000000428000000003a00000000069c5899d000330000000006985299c0006a04f19b000688489970002c0000000002dc00000),
  (0x303bd04ef6e811bf0304d915813bab6046faf413130d07cc0901170640446c4c1d3e3004edac411bcba04d591c11251b04, 0xb51b8000000a61b50005a400000000000a01b20006e4971b000052c00000000000941af000000929ae00050400000000000001ac00050c000000006d8849aa0004b4000000006dc821a90004e000000)
]

private def coverRow22 : List (ℕ × ℕ) := [
  (0xd0d01008050589c701027270487050101c1c04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x30000000220440900401a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x8583c101616040a0a012100a078402c10100b0793d04104f4f040747410151504904d01041410403c3c120b070702c201e342704, 0x48000058160000580000000003c0000003801c0900e03e00004813026044048060320000a81400005000000000030000000000280000002a0000800f00003c000000000200000002401402804026038038030200000680c),
  (0xd8d8120c08070302022170e0705c3c1e1710048a4741029290410908126a5d041a9a8121e150407878103535049753c105d5d04, 0x880000007a06c0e01a0780f01f00e0580240e01102c068058080600000f81e0640000801d000074000000000600000004c00010820000080000000520000681700005c00000000050000000420000c81800006000000),
  (0x8442c1c110b0a044301e82760420a08105e5e0490cd4104343048a878102a2a049d9a81076760487c58101f1f041414012362804, 0xaa07c1602b0560b4160110a80ec1501e0860001a8340000d0000000000940000008e0000c82700009c0000008a000148280000a00000006a000130250000940000006e0001202300008c00000000080000000720000a822),
  (0xa3a08108e8e04910d81044440482414162b1f040acac106b6b0494508105151048dca410373704880501c2015078805c12110a0a, 0x9e00021842000108000000b00001c8380000e0000001360b81702d0a60001b8360000d8000000000d0000000a2000108330000cc0000009a000190310000c40000008202c1601a02e0ac0680a0940001802f07c0700e00e),
  (0xa6638109999049b178106c6c048b0701c2c1d078b080125243041494812180f0706060107777048e0a81038380497d40105f5f04, 0xc20002784e000138000000de0001a84b00012c000000b60342082b03a1000800c0c6000250490ca00023846000118000000e40902084000012400000000108000000be00022844000110000000ba0001303a0000e800000),
  (0x9e1ac1078780494d10105353048643828190f0a864401e191104064441e392b040e4e4108383049814410606004914dc10454504, 0x10800021856000158000000fc0002c05700015c000000d60b01f02d0760f01e81a1120c02a83b1100001f8540a819c1f82f0e80002985200014800000000138000000f000028850000140000000da0002684c00013000000),
  (0x212101261520418584123a27070e8a01e3a2c0423e3c126d5f041b5b4124638041191812211507084781c212104a8e6410a3a304, 0x1980000012200032864000190000000f60402d8400441680a80f11a00031862000180000001160002e85c0001700000010c0002f85e0001780000012a0a42d85a0500ec14817000188000000ec0003086000018000000),
  (0x888581e221804088881247390411d1c12aca3042b2b012796c041e5e412120b0a0482c2e120c07048302a5445041515012847704, 0x1640dc390711600002c8700001c00000013a0003a0730001cc0000011e0003b0750001d40000013e0003786e0001b80000017c1543586a17a2f45f82d1781a0348670ce1fc3483b12e0003686c0001b00000013200027866),
  (0x83420200d09089551810555504a15e010858504a420c109090048b4741c2d29070b4b41262530418988109a9a049b980106e6e04, 0x29c20841081296530a687f16800043085000214000001740004208300020c0000016c0003087c0001f0000001880c83d87a06219c1901d0002300000015a0003f07d0001f4000000001d4000001520003c0770001dc00000),
  (0x26e6c126f61041bdbc10a4a40488c502823150a88c5c1c23180788c6412483407120d41e483a049e9b4107a7a04ad2b010b4b404, 0x2480000018c0004889000024000000000238000001040f43583c0761a82a82b19a128448670e02842c8491980004408714e0543d85a04e1e80c8141700004688c1820004588a000228000001560004788e00023800000),
  (0x68481ebbb4042eeec1286790421a1812564704159581291840424644122e1e070b8a81e2e21040b8b81263540418d8c129b8f04, 0x1fa2ec50087190000558aa0002a8000001b20004f89e000278000001a00004e89c000270000001ae0004c898000260000001ba1144a89408819c228281b60003c89300024c000001940004b896000258000001a40003b092),
  (0x8bc88102f2f04a966810a5a5049c188107070042b6b4127b6e041edec123b28070ecd81c3b3b04868383a1a0f0a0683c3a1a1107, 0x1ec000580af0002bc000001dc000478ae0002b8000001c2000568ac0002b0000000002a8000001be000548a80002a0000001e00e4538a607019c1c8220002dc0000017e1ac3582d2001a4520a30fe2044103c1fe220510a1),
  (0x8f0a41c3c37078f0b4103c3c04a1de810878704a4a141092920495d041c57420795d20129c9004272701264550419190122f1f07, 0x21c134620c30982842683121a000528c2000308000001f4000608c0000300000001e80005d0b90002e4000001aa0645387a06619c108181d80005c0b71e40005b0b50002d4000001d20005a0b30002cc000001f014c590b1),
  (0x29a98126556041959412301c0a8c0801c3021078c08c12aea4042bab8127163041c5c410b5b5049f1bc107c7c04b06ec10c1c104, 0x34400000208000680cf00033c0000017c1544106a22a18c668a11262ec3c862228000660cb216000558ce00033800000204000650c90003240000000031c000001f8000630c5000314000001ce000640c700031c00000),
  (0x9f5c0107d7d04a21ec108888048f4a81c3d38078f4b8103d3d04a4e1810939304924d41c49430712524129d91042767412a69b04, 0x23e000708e0000380000002320006f8de0003780000024e17c6e8dc0bc2842f84424c0006d8da0003680000022e0006c8d8000360000001c811c6a8d408c28423827000368000002240006b8d600035800000220000690d1),
  (0x29e9c12afa5042bebc12664f079995c12b6ad042dad810bcbc04890542a241807090881c2424049c99010727204b1b0410c6c604, 0x3c400000262000770ed0003b4000001780846a867246000760eb25e000640ea0003a800000000398000002942007287f2922c0720e315e2ec580700003f400000242000748e80003a000000210000738e600039800000),
  (0x94681e7e71041f9f812897c04226241294870425250123e2b078f8bc103e3e04a7a48109e9e04928d81e4a3b041292812a79c04, 0x1fa468710cb280000811010004040000027c0007e0fb0003ec000002780007d0f90003e4000002381d07c0f728e0007b0f50003d4000002740007a0f30003cc000001fe160780a128a000698ef0003bc00000266000790f1),
  (0x92cf0104b4b04adeb810b7b704af6d410bdbd04961081c58580430b0812cac60432b28127365041cdcc1225140e894641e251a04, 0x2cc0008690c000430000002aa0008590a000428000002a600073909000424000001fe144830a10004300000000041c000002520008410700041c000002840008210300040c0000023a2085f8812d83307f8fe2d4000710fd),
  (0x86c40281b110a86c481e95880425654129f930427e7c103f280a8fcb01c3f2d078fcc012a89d042a2a012b0a6042c2c0124b3707, 0x29a2005f07f1422685106731c46c8e11a2ba0008c918000460000002b60008b916000458000000ce1fc4003b2682348a8bb1843f8528872d00008a1132b200089111000444000002ae0008810f00043c000002381b4870bb),
  (0xb0ef010c3c30431f1c124c3807930f4104c4c04b37281259490416564127466049fdc8107f7f04a29f4108a8a0486c3c381b0f0f, 0x2e00008412a0004a8000000004a000000268218938bb30a00093125000494000002a00009492830600082924000490000002c6000919222c200090920000480000002be0008f91e000478000003204008e89a298530a7081),
  (0x2828012a99e042a6a412130b0b84c3028130c0b04c342ab1a7042c6c412b8af042e2e012beb6042faf812311d0a8c4841c313104, 0x4ec000002f00009d1390004e4000000004e09c1370002f09b1350000000009a000000000bb2ec000999320004c8000002e8000989300004c0000002e40009792e0004b80000031e2888009a31236c9692c00052000000),
  (0x8c8881c322f078c89010323204934f8104d4d0496928105a5a0419d9c1280730420200128b7e0422e2c1296890425a5812a09404, 0x3d8a491a000000000af0000009594800000000000318000a394600051800000318000a29440005100000000051000000300000a1141000504000002fc000a013f0004fc000002f80009f13d0004f4000002f40009e13b),
  (0x25e5c12a195042868412aa9f042aaa812b2a8042cac812b9b0042e6e412bfb7042fefc12c4bd043131012c8c2043232010cbcb04, 0x57800000316000ae95c00057000000316000ad95a00056800000316000ac95800056000000316000ab95600055800000316000aa95400055000000316000a995200054800000316000949510005440000000053c00000),
  (0xb270c10c9c904b331c10cccc048cc8c1c3324078cc94124e3f0496d2c105b5b049a16010686804a05d0128c7f042323012978a04, 0xb816f00000000000000000a816e00000000000000450b616b000000000fd000000b5169000000b4167000000b316500000000000000000a196400000000000316000b1962316000b096000058000000316000af95e),
  (0xa3600108d8d04a622c10989804a8a5810a2a204aae8010abab04acea410b3b304aeac410baba04b02e010c0c004b16f810c5c504, 0xc017f00000000000000000bf17d00000000000000000be17b00000000000000000bd17900000000000000000bc17700000000000000000bb17500000000000000000ba17300000000000000000b917100000000000),
  (0x4382c110a080441c1412034d0480e0410030403898543a261a070986c1e40280a10100125c4c0417170126959041a5a410757504, 0x180000000000c0000000000400000000000c618a000000c598a000000000000005289c09a0005a8c4988000000001460002f0a513500000000000000000c298400000000000000000c19820000000000000000000000),
  (0x5a978133528045754013281d0444030114f4204c745413150f04504d4130f0b04c2c2011342804c201411271d044705411140f04, 0x94000000006900a99b00008000000000688081980000780000000006000000000680069960006740599500005000000000670049940006680399300003c0000000066402992000030000000000280000000002000000),
  (0x6663c112c2104c604413776b0463a0c11090605dad7811201804c443011827704d794011766b04d4108110c090745c4413423504, 0x18000000000188000000006d81f9ab0006d0219ac00013800000000268df1a60006c41a9a8000124000000006c0151a5000108000000006b8131a30000d0000000006a4109a10000ecd519f0000bc0000000069c0c99e),
  (0x6eed413a49a0448c6811483b046d2b4130d0907cb484139a8f046b29011120d074e8b4138f8304c846011a39a044644813837704, 0x31c00000000718479bb00032c000000002dc000000002a800000000760401ba0007103c9b80007083b1b7000238000000002ece19b5000230000000006f0309b30006f42c9b20001d40000000021c000000006e4279af),
  (0xd612413c2bc0472b1c11251b045996013bcb504c906811c6c204d24ec11302404ed6b411c1bc0455d2413ada404cecb4131a1204, 0x76c829cd000768841ce0004a000000000518000000004880000000074c739c900075c711c800041c00000000744699c700044c0000000073c641c5000398000000003ac00000000728559c100072c529c0000730501bf),
  (0xc986c13403104dd59c13cecb044cc98114e4004605d413cbc704d9d6013130d07cc49013c7c2047372c1174670446c4c1d3f3104, 0xc39dc000000c31dc000000c09dc000000b69dc000000000000000000000000060800000000778a81d9000778a19d60000009a1d5000778959d4000774949d200053c0000000058800000000634ef1d000052000000),
  (0x1030104, 0x0)
]

private def coverRow23 : List (ℕ × ℕ) := [
  (0xd0d01008050589c701027270487050101c1c04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x30000000220440900401a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x97d40105f5f040a0a012100a078402c10100b0707474125042041414010151504908d01042420403c3c120b070702c201e342704, 0x420000c8180000600000000003c0000003801c0900e03e0000481302604404806000030000000320000a814000050000000000280000002a0000800f00003c000000000200000002401402804026038038030200000680c),
  (0x14544120c08070302022170e0705c3c1e1710048a4741029290410d0c126d5f041b5b4121e150407878103535048583c10161604, 0x800000007e06c0e01a07c0f82000e0580240e01102c068058080660000f81e0600000801d000074000000000600000004c00010820000080000000520000681700005c00000000050000000480000581600005800000),
  (0x880501c2015078805c12867a0421a1810606004910d4104444048a878102a2a0487c58101f1f048d8a0103636049e9b4107a7a04, 0x8602c1601a02e0ac0680a094000198320780001a8340000d0000000000940000008e0000c82700009c0000008a000148280000a00000006e0001202300008c000000720000a8220000880000006a0001302500009400000),
  (0x1858412453604115141293860424e4c122b1f040acac106e6e049490c105252048dca410373704844282a110b070442c28110c07, 0xe8000000b00001c8380000e00000009e0001e03b0000ec000000a60001b8360000d8000000000d0000000a2000108310000c40000009a0001802f0000bc000000800700e00e0ac07c1602b0560b4160110aa0f41501e),
  (0x9bd80106f6f048b0701c2c1d078b080129f930427e7c12180f07060601253440414d4c107b7b048e0a8103838048241416615104, 0xde0001a848000120000000b60342182b03a1080800c0cc000250490be0002784e000138000000e809021842000124000000c600023846000118000000000ec000000c2000228440001100000013e0b81702d0ba0001303a),
  (0x864401e191104064441eaa9f042aaa81254450415150127c6e041f1f012392b040e4e4126252041898810878704918dc10464604, 0x11e0cc2b03d11c000208550aa19c208320e20002f85e000178000000fc0002c05700015c000001000001e054000150000000ec00029852000148000000f00002885000014000000000138000000da0002684c00013000000),
  (0x22220123a27070e8a01e3a2c0498d4c10636304252501247380411d1c12211507084781c2121049c184107070048643828190f0a, 0x190000000f80402d8420441680a80f11800033065122000318620001880000000017800000104000308600001800000012e0a42d85a0500f414817000194000001100002e85c000170000000d60b02002d07a0f81f81a),
  (0x8886010222204920e4104848042828012120b0a0482c2e120c07048302a7d6f041f5f4125546041555412b4aa042d2d012887b04, 0x1680002c8720001c80000013a0003b0750001d4000000001c0000001841583586a1823046182d1801a0348670ce20c3483d1360003786e0001b8000001280003686c0001b000000114000388700001c00000013200027864),
  (0x9591c10565604af6d010bdbd04a25f0108989048b4741c2d29070b4b412645404191901295870425654127162041c5c412221607, 0x164000410810002040000014200045089000224000001700004007f0001fc0000018c0c03e07b05e1cc1801d00022c0000015c0003f07d0001f4000001600002f8790001e4000001460003c0770001dc0000016c0dc3a073),
  (0x28684127263041c9c81223140a08c542a23170708c601e23190483420200d0908924d01c493507924e810abab049f9c0107e7e04, 0x2480000019000048890000240000001560fc3583e07a1a82b02b1a0128478670e42a02c84919e0004708d2b8218430852b2568ad88314c0543e05a04e1ec0c8141740004608b000224000001780004408700021c00000),
  (0x2d6d412c5bd0431714128a7d0422a281257480415d5c122e1e070b8a81e2e21040b8b81296880425a58126555041959412a19404, 0x2800000017c000508a0000280000001b20004d89a000268000001a40004e89c000270000001be1144b89608819c228281ba0003d095000254000001a80004c898000260000001960004a09300024c0000019a00038892),
  (0xa8a5410a2a2049cd9010737304ab28010acac04868383a1a0f0a0683c3a1a1107068481e3b28070ecd81c3b3b049fdc4107f7f04, 0x1e0000580af0002bc000001c6000570ad0002b4000001d0000450ac0002b0000001861ac3582d20e1a4558aa1062144303e20c238548a82082fc5388d1ea0e4530a507019c1c8220002e4000001b6000518a200028800000),
  (0x2020010bebe04a2df8108b8b04b331410cccc04961081c584307961241297890425e5c122f1f078bc88102f2f049995810666604, 0x31c000000002f4000001ee0005e0bb0002ec000001c20005f0bd0002f4000001ae0645307b06219c108181dc0005d0b91e40005c0b70002dc000001f614c5b0b51f20005a0b30002cc000001cc000590b10002c400000),
  (0x8c0801c3021078c08c1267570419d9c12ada1042b6b4127465041d1d012b6ab042dad8123c29070f0dc1e3c2d040f0f012807204, 0x230198680a812a2fc3d06522e000678ce206000690d10003440000021c000668cc000330000001fe000658ca00032800000214000508c900032400000226134630c50982a02682f224000520c4000310000001fa000640c7),
  (0x8f4a81c3d38078f4b8103d3d04b4b3010d2d204a31fc108c8c04a622810989804928d41c4a44071292812a3960428e8c12301c0a, 0x2601846f8de0c02a03084425e0006e8dc00037000000202000708e0000380000002340006d8da0003680000022a0006c8d80003600000025211c6b8d608c2a023827000370000002200006a0d300034c000001841585586a),
  (0x2bab8126850079a1601224150a890601c2422070909012b7ac042dedc127566041d5d412bfb5042fefc128173042060410c6c604, 0x3bc000001800846b867248000770ed2a4210760832a22d0758ea1662fc5a0720004100000025a000740e700039c0000023c000730e5000394000002560005f0e400039000000238000718e20003880000000038000000),
  (0x20a0812d7d2048f8ac1e3e2f040f8f8128d80042363412998b0426664124b360712d141e4b3b0412d2c12a497042929012aea204, 0x3f80000024c000809002981d87d8fa2960007c8f80003e0000002780007e8fc0003f0000002740007b8f60003d80000020c1607a8f40ae2a02c0382900006a8f30003cc00000268000790f10003c400000264000780ef),
  (0x2e2e0125943071656412c0b6043030012c7be0431f1c1225140e094543a2519078946810251a079d99c107676043373412827404, 0x4340000020c144860a8000444000002a8000851090004240000029e0007090800042000000244218618851062786106a2de33c831052da0007490420847c748ce28a0008190200040800000000400000002860007f8fe),
  (0x23a38123f270a0fca02a3f2c070fcb41e3f3004a6a30109a9a04a966010a5a504930dc1e4c3c041313012afa3042bebc12b8ad04, 0x46c0000020e1a4610830ce20c4203d27a2308c0bf1884145208b2d60008b9162c00008d119000464000002bc0008a914000450000002421b4898bf2d200089111000444000002b00008810f00043c000002ac0008710d),
  (0x32320125a440796928105a5a04b3b1810cece0434f4c1277680486c3c381b0f0f86c40281b110a86c481e83750420e0c128e8104, 0x4a80000024218c948bf30a000859280004a0000002e40008092700049c00000000494000002cc0009212335241c9109e2b4568ae0852b621061083150278548673504809091f2c80008f11d000474000002c40008e11b),
  (0x26e6c12a6990429a9812311d0a8c4841c313104ac29010b0b004ae6b810b9b904934e01e4d3d041353412c1b7043070412c8bf04, 0x4ec000002f80009d1390004e40000034c2a4839383163749b936000540000002f40009a1330004cc000002f0000991310004c40000027a208980bf30e0009792e0004b8000002ec0009692c0004b0000002e80009592a),
  (0x35350124e3907938f8104e4e0496d2c105b5b041a5a41284760421210128f820423e3c12130b0b84c3028130c0b04c342a9b8d04, 0x534000002de274a6105348000a594a00052800000344000a414700051c0000000051c00000304000a294400051000000300000a194200050800000000504a09400003009f93e0000000009e000000000bf2fc0009e13b),
  (0x29e9c12b1a5042c6c412baaf042eae812c2b80430b0812c9c00432724123222070c8bc1e3224040c8c812cfc70433f3c12d4cd04, 0x57c0000032e000af15d0005740000032a000ac15700055c00000326000ab15500055400000322000aa15300054c000003503e4a891f1f047c7c8b33560009a9500005400000031e000a794e0005380000031a0009314d),
  (0x8cc8c1c3324078cc94124f3a0713cec1e4f3f0497130105c5c049a964106a6a04a15dc1290830424240129c8e042727012a79a04, 0x45cb796e00000000104000000b696c3162e89e91f1e647c6a8b3358000b596a358000b49680005a000000356000a316700059c0000033e000b316533a000b216300058c00000336000b116100058400000332000b015f),
  (0x2767412a89b042a2a012b2a6042cac812bbb0042eeec12c3b90430f0c12cac10432b2812d0c8043434012d5ce043575412d9d304, 0x5fc00000356000bf17d0005f400000356000be17b0005ec00000356000bd1790005e400000356000bc1770005dc00000356000bb1750005d400000356000ba1730005cc00000356000b91710005c400000356000a4970),
  (0xb5b3c10d6d604b6b501226150e898681c261b07900a02840400497534105d5d049ad68106b6b041e1e01291840424644129d8f04, 0xc798e00000000000000000c698c000548a089e0005b4c598a00000000150000300a913e00000000000000000c398600000000000000000c29840000000000000000000000356000c118100060400000356000c017f),
  (0x1e5e412928504a7a40109e9e04aa67010a9a904ace9c10b3b304af2c410bcbc04b12e810c4c404b2f0810cbcb04b472410d1d104, 0xcf99e000000ce99c00000000000000000cd99a00000000000000000cc99800000000000000000cb99600000000000000000ca99400000000000000000c999200000000000000000c899000000000000),
  (0x4705411140f044382c110a080441c1412032f0780d3c1203910400c100e41310410504125e4e0417978126c5b041b1b012796904, 0x2800000000020000000000180000000000c000000000040000000052cd418a000000d61aa000000d59aa00000000000000000c41a500000000000000000d21a300000000000000000d11a100000000000000000c19a0),
  (0x45c44134335045b5801335280457d4413281d0444030131d15045410c13150f04508d4130f0b04c2c2011342804c201411271d04, 0xc80000000070c0c9ba000094000000007000a9b7000080000000006f8081b4000078000000006f0069b2000060000000006e4059b1000050000000006e0049b00006d8039af00003c000000006d4029ae00003000000),
  (0x6aa8013877b044b084119f9404c6044137b6e044241815938704db98013110c044806011867b04d8144117a6e04d450c110c0907, 0x1c000000000750279cb000194000000001780000000074c209c80007401e1c6000278ed1c2000138000000007301a9c4000734151c1000124000000000ec00000000724131bf0000d000000000714109bd0000f4e39bb),
  (0xcecb413b5ab04716f811231a04c34241d493b04eae8011bdb504cb48413a09404448341db4ab044e8b413948704c846011191204, 0x79c521dc000794509db0002f400000000338000000007d8421d60002e400000000788451d7000280000000007843d1d5000778389d20002fcf01d10002240000000022c000000007602f9cf0007642c9ce00023400000),
  (0x46c4c1d3f3104d652811251b04f371811d7d3045a16413241a04f1af811d2cd04d28ec11302404efad411ccc60456128131a1204, 0x69cff9ec0005a0000000007dc859eb000540000000007d0809e80004940000000048c000000007d4749e60007b8709e4000400000000007bc6a9e3000458000000007a85f1df000380000000003b4000000007a4539dd),
  (0x303780440c0411920304c986c13403104de1a41133260453d0011857804f634c13695904c4c341f312404f4f3411776904, 0xd5a000000000000000000000000000000c49fb000000c41fa000000c19f90000000000000065000000000610000000007f0a49f30007f4a31f20000009e9f10007f89a9f00007e0931ed00059400000)
]

private def coverRow24 : List (ℕ × ℕ) := [
  (0x8d09c1034340489c701027270487050101c1c04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x200000680c0000300000001a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x98544106161040a0a012100a078402c10100b070747412514304145441015150403c3c1243340410d0c120b070702c201c080505, 0x3e0000c01700005c0000000003c0000003801c0900e0420000481302604404806000030000000300000a81400005000000000028000000000200000002a0000800f00003c00000024014028040260380380302204409004),
  (0x14948127e70041f9f812170e0705c3c1e1710048a4741029290411110127061041c1c0121e150407878103535048583c10161604, 0x780000006200013025000094000000580240e01102c0680580806a000108200660000801d0000740000000005c0000004c0000f81e000078000000520000681900006400000000050000000480000581600005800000),
  (0x880501c2015078805c128b7e0422e2c106262048a878102a2a04914d41045450487c58101f1f04830201c0c08088d8a010363604, 0x7e02c1601a0320ac0680a0940001a834078000188300000c0000000000940000008a000148280000a00000008e0000c02700009c0000006e0001202300008c0000008406c0e01a0821042180e0720000a82200008800000),
  (0x18d8c1246360411918122b1f040acac12988b042626010717104844282a110b070442c28110c0794d10105353048dca410373704, 0xe8000000ac0001c8380000e0000000a60001b8360000d8000000980001e03b0000ec000000000c0000000860700e00e0b00841602b0560b4160110ae100150200a00000f82f0000bc0000009c000198320000c800000),
  (0x8b0701c2c1d078b080127262041c9c812180f070606012a5980429694125445041515012382a040e0e0120905051fdfc12635204, 0xba0341f82b03a0f80800c0cc000250490d000018848000120000000ec0901f83e000124000000b40002604b00012c000000c800023846000118000000c2000228440001100000014e0b81702d0000ec000000be0001303a),
  (0x864401e191104064441e55460415554128071042020012b1a5042c6c412392b040e4e41264530419190108c8c0491cdc10474704, 0x1200d42c04011e0001e8570ae1b41e8340f60002b055000154000001000001e054000150000000d80002d059000164000000f000029852000148000000e60002804f00013c0000000012c000000d40002704d00013400000),
  (0xe8a01e3a2c04a35fc108d8d049955010656504884541c211e07084841248380412120109999049cd8c107373048643828190f0a, 0x441700a80f11a0003306512800026062000188000001240003206300018c000001320a42e85c050100148190001940000010800030860000180000000001640000010c0002f85e000178000000e20b02182d07c1041f81a),
  (0x9d190107474048482c28120b0b848301c120c0a924e41049490429a981281720420604125647041595812bcb1042f2f0123a2707, 0x142000398720001c8000001901603887018e31c6482d18c1b83786d0da21c3784013e0003c0770001dc000000001ac000001360003406700019c0000012c000350690001a4000001040003606b0001ac000000fc0402e83e),
  (0x95d20105757048b4741c2d29070b4b4128e800423a3812c6bc0431b181266550419998129a8c0426a68122216078886010222204, 0x1640004208300020c000001880cc3f07d0641d41981d000230000001680004007f0001fc0000013a000410810002040000015c0003d87a0001e8000001600002d0790001e4000001700dc3b07516c0002d8740001d000000),
  (0x8c542a23170708c601e23190483420200d09089d59410757504a9e6410a7a704928d01c4a3507928e81282730420a0810b2b204, 0x801c02c02b1a81284806d0e82a42d8491a60004788e2c8228450892c2588b188718200049091000244000001960003608b00022c0000014a0543f05c04e1f40c0141740004688c178000430850002140000000020400000),
  (0x2f6f41258490416160128f810423e3c122e1e070b8a81e2e21040b8b812cfc60433f3c1267560419d9c129b8d0426e6c1223140a, 0x270000001a20004f89e000278000001ac0004d89a000268000001c81144c8980881b4228281c40003e09700025c0000017c0004e89c0002700000019a0004b0950002540000019e0004a09300024c000001580fc38841),
  (0xaa26810a8a804868383a1a0f0a0683c3a1a1107068481e7666041d9d8123b28070ecd81c3b3b04ace9810b3b304a0dd010838304, 0x1d4000580af0002bc000001921c43882d2181bc560ab10e2244504121623c550a92123145408e1c0000570ad0002b4000001ea0e4528a40701b41c8220002e4000001cc000410a2000288000001ba000508a000028000000),
  (0x2121010c7c704a4208109090049650c1c59440796528122f1f078bc88102f2f04b5f3c10d7d704a7238109c9c049a15c10686804, 0x300000000002f4000001ee0005e0bb0002ec000001b20605287d05e1b40f8171d80005d0b91fe14c5c0b71fa0005b0b50002d4000001b60005f0bd0002f4000001e40005a0b30002cc000001d0000590b10002c400000),
  (0x8c08c126958041a5a412a99b042a6a412b4a7042d2d0127767041dddc123c29070f0dc1e3c2d040f0f012beb2042faf812847504, 0x238000698d220c000688d000034000000220000678ce00033800000210000658ca00032800000204000668cc0003300000022c138620c309a2a427032228000518c2000308000002080004e8bf0002fc000001f2000608c0),
  (0xa15d810858504b22f410c8c804343401291830424644124b350712d141c4b4b04b7b5c129d8f042767412301c0a8c0801c302107, 0x234000700df00037c000002540005f0de00037800000000368000002300006e8dc0003700000025c11c6c8d808c2a4238270003ac000001f60006d8da2240006b0d5000354000001901605607023a1986a0a912e3143e065),
  (0x890601c24220709090126a51071a9481e6a5904ad6a010b5b5049e1a010787804afecc10bfbf048f4a81c3d38078f4b8103d3d04, 0x2b62d8778ee16a3145b0740004240000021c07c6c86d0742a41301e246000760eb260000750e90003a400000240000740e700039c00000258000730e50003940000026a184720e30c02a430844268000710e100038400000),
  (0x8f8bc103e3e04a19dc10868604363601292840424a48124c3607131181e4c3b0413130129e900427a7812aa9c042aaa81224150a, 0x2a80007e8fc0003f00000028000081101000404000000003e8000002720007c8f80003e00000029c1587a8f40aa2a42b03829a0006b8f30003cc0000026e0007b8f60003d800000264000790f10003c4000002b822078087),
  (0x969101c5a5a04894503825150e894641e251a04094681ec0b40430300127969041e5e412c9be043272412d1c70434744123e2b07, 0x216140870a900044c000002502286488910e298640702ec34c8590a2e800076909212490768d22a40008410700041c0000028400083105000414000002a00008210300040c000002960006d900000400000002aa1e07f8fe),
  (0x8fc9c283f280a8fcb01c3f2d078fcc01293850424e4c129f910427e7c124d3707934f0104d4d04aae7410abab04adaa410b6b604, 0x2181bc640870da21c440402dc2348e8c51844285188c2da0008e11b2c00008d119000464000002bc0008c11700045c0000024c1a88b1152d60008a11300044c000002b200089111000444000002ae0008810f00043c00000),
  (0x16d6c12cabf0432b28121b0f0e06c3c3e1b100a06c442a1b1207b4b2010d2d2049e9841e7a6a04b674010d9d904a1de010878704, 0x4b4000002f00009612b0004ac00000358430941272c4588b20892c6220640871522985506d356494931242e4000951290004a4000001de098870a92d0000919222e00007d921000484000002cc0009011f00047c00000),
  (0xc4b81c313104a824810a0a004ab27810acac04938e01c4e4807938f4104e4e04adea810b7b704b06d410c1c10496d141e5b4b04, 0x1c249071097000568000003000009c9380004e0000002fc0009b9360004d8000002862109a8c5106314420603120009a1330004cc000002f8000991310004c4000002f40009812f0004bc0000024c190970c530e0008692d),
  (0x97130105c5c04b6b4410dada04b8360106b6b0484c2c2e130c0a04c302c130d0aa21e410888804a5218109494048c4742a312107, 0x34a000a694c00053000000324000a594a000528000003200008f1490005300000000051ca3946000318a2944000000000a6000000000c5308000a114100050400000304000a013f0004fc000003522a89f13d31e3889e13b),
  (0x8c8881c322f078c89010323204ae2ac10b8b804b0ad810c2c20493ce41e4f3e0413d3c12cbc00432f2c12d3c90434f4c125c4607, 0x3563f4ad9241f84907e8b538c0009d15a00056800000334000ac95800056000000330000ab956000558000002ec27caa90a34e000aa15300054c0000032c000a915100054400000328000a814f00053c000002861eca70c5),
  (0x36f6c12e1d904940e81c503b07940fc125d4d0417574126c5a041b1b012897a04a561c10959504a864c10a1a104ab67c10adad04, 0x5c40000035a000b816f31e2e8b71241e64906b8b5388000b696c384000b596a0005a800000380000a41690005a400000344000b4167340000b31650005940000033c000b015f00057c00000338000af15d00057400000),
  (0xa8a5010a2a204aba8010aeae04ae6b010b9b904b0edc10c3c304b330410cccc04b532810d4d4048cc8c1c3324078cc9412dbd204, 0x376000c118100060400000372000c017f0005fc0000036e000bf17d0005f40000036a000be17b0005ec00000366000bd1790005e400000362000bc1770005dc00000394470bb1752b46389d109390000ba17335e000b9171),
  (0x3737012e2da04898543a261a070986c1e40280a900b41c403c0710100125e4e0417978126d5b041b5b4107b7b04a5a2010969604, 0x64c00000390000c9191000570a38a60005d0c798e0000000015a000318ae144000450c618b000000000c200000000000392000c498800062000000392000c3986000618000000006180000037a000c218300060c00000),
  (0x9f1ac107c7c04a5e2412a3950428e8c12afa1042bebc12baad042eae812c4b8043131012cdc2043373412d5cb043575412dcd304, 0xc29a300000000000390000d11a1390000d019f00067c00000390000cf19d00067400000390000ce19b00066c00000390000cd19900066400000390000cc19700065c00000390000cb19500065400000390000ca193),
  (0x2eeec12c5b9043171412cec30433b3812d6cc0435b5812ddd4043777412e3db04904c41041410497d3c105f5f049b970106e6e04, 0xdb9b600000000000000000da9b400000000000000000d99b200000000000000000d89b000000000000000000d79ae000000c51a800000000000000000d39a600000000000000000d29a400000000000),
  (0x80e5c10030403908bc1e42320410908126050049bd74106f6f049f5b0107d7d0422a2812a496042929012b0a2042c2c012bbae04, 0xe41c700000000000000550d598e000000e31c500000000000000000e21c3000000e11c100000000000000000e01bf0000000000000000000000000000de9bc00000000000000000dd9ba00000000000000000dc9b8),
  (0xc543c130f0b0450cd4130b0804c20141134280449c74111c15044503c110e0b04428201107050480cd42a03300700cc41e035e04, 0x760059cf000758049ce00005000000000750039cd00074c029cc00003c000000000300000000002800000000020000000000180000000000c00000000004000000003bcd49610005b4e51aa0000000015a000000e49c7),
  (0xc44301120180462dfc13625204430241f5244045f9c411171104d10d411706204cd4a011615204ca07411100c04c745411514404, 0x7ac151df000124000000000ec0000000079c131dd000100f31d900078c0f9db0000c0000000000d0000000007840c1d7000094000000007780a9d500007800000000770081d200008000000000768069d000005c00000),
  (0x448341fa699046f2c8113a2d04c846013998c044644811b1a604e31fc112c2104c604411a5990442418177f71046623013716204, 0x315001f00007e4361ef00020400000000230000000007dc2d9ed0007d82d1ec000238000000001ac000000007c8261e8000194000000007c41e9e500016400000000298fd9e00007b81e1e400012c000000007a8189e2),
  (0xd2cec11ded8044c09013c7bd045652c11d7d004c6848133b2d04ef6c811cfc70448c68130d0907528ec13b2a604cb48411c6bd04, 0x8346ba010003e80000000046c0000000081c5f1fd0003ac0000000036800000000820541fc000814519fa00080c4e9f80002f4000000003480000000084c441f50002e4000000007f8411f40007fc3e1f300027000000),
  (0x4cc9811504004625ec136b5a04c4c341f31240446c4c1d7a6b04f7f60113f3104d692c11251b04f634013241a045a96813d0c704, 0x6a0000000006980000000068400000000864a4210000000a1a0f0008689d20e0006a90da0c00059c000000008548f20a0005b00000000085086a09000568000000008447da0600084876a040004880000000082c6da02),
  (0xc0d00110301045800c138a7b0465e2813261b04d00c4137b6b04, 0xe4a1d0000000000000000000000000000df21c0006fc00000000000c6a18000000c5217000878c2a16)
]

private def coverRow25 : List (ℕ × ℕ) := [
  (0x8d09c1034340489c701027270487050101c1c04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x1e0000680c0000300000001a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x98d4c106363040a0a012100a078402c10100b07074741253440414d4c1015150403c3c1244340411110120b070702c201c080505, 0x3e0000c01700005c000000000380000003801c090100420000481502a04404806000030000000300000a01300004c0000000002800000000020000000280000780e000038000000240140280402a0400380302204409004),
  (0x151501282730420a0812170e0705c3c1e1710048a4741029290411514121e150407878127363041cdcc103535048583c10161604, 0x780000005c00013025000094000000580240e01102c0680580806a000108200620000781d0000740000000005c00000052000068190000640000004c0000f81e0000780000000004c000000480000581600005800000),
  (0x880501c2015078805c122a1e040a8a81246350411918129082042424010646404830201c0c080887c58101f1f048d8a010363604, 0x7e02c1601a0320ac0680a0980001a834082000148280000a0000000860000c02700009c000000780001702d0000b4000000000940000008c06c0e01a08a114238100720001202300008c0000006e0000a02200008800000),
  (0x195941247360411d1c122b1f040acac129d90042767412110a0a8442c1c110b0a044301c74740495514105555048dca410373704, 0xe8000000ac0001b8360000d8000000a80001c8380000e0000000940001e03b0000ec0000008e0700e0100b40841602b0560c8160110b2110150200000b4000000a00000f82f0000bc0000009c000188300000c000000),
  (0x8b0701c2c1d078b08012180f0706060127564041d5d4125646041595812090505aae7410abab048e0a81038380420e0c12655404, 0xbe0341f82b03a0f80780c0cc0002604b0f20901f83e00012c000000d400017048000120000000c800021842000108000001560cc198320b000025049000124000000c200020840000100000000000ec000000b80001303a),
  (0x9d9941076760427a781257470415d5c128474042121012392b040e4e412b8ab042e2e01266550419998124837041212010919104, 0x10c0002e05b00016c0000000015c000000f60002b055000154000000fa0001e051000144000000ec0002a05300014c000000d00002c05700015c000000e60002804f00013c000000d80002704d0001340000000012400000),
  (0xb12e010c4c40499d5810676704a4a0c10929204884541c211e0708484124938041252412190e0a0643c2a1910078644410191107, 0x1040003406700019c0000011e0003206300018c00000128000250620001880000013a0a42f85e050110148190001940000010800030860000180000000e20b02383207c1141f81a1240d42d0441220001e8590b21b41e834),
  (0x848301c120c0aa7e44109f9f04928e4104a4a049dd98107777042b2b012584804161601285750421614123a27070e8a01e3a2c04, 0x1941b83786d0da2283784414e0002c0740001d00000013e0003b0750001d400000144000398720001c80000000019c0000012c0003606b0001ac00000134000350690001a40000010003c2f83e0441780a00e11200033065),
  (0x1656410b9b9048b4741c2d29070b4b41293840424e4c126857041a1a012cfc40433f3c1222160788860102222048482c28120b0b, 0x20c000000002040000018c0c44007f0601e01881d000220000001640003e87c0001f0000001520003d87a0001e80000013000041081000204000001740e43c8781700002e8770001dc000001981683887019632c66832),
  (0x8c601e231904b673c10d9d904a824810a0a0049e19c1078780492cd01c4b350792ce812ad9e042b6b41286760421a1812594904, 0xee2b42e84b1ae0004889016c0004c09700025c0000019e0004a09300024c000001820004788e0002380000014a0504005e04e1fc0c01317c000448881860003408700021c00000178000430850002140000016800042083),
  (0x96928105a5a048b8781c2e2a078b884102e2e04317141294850425250126958041a5a4120d0808034242223140a08c542a231707, 0x1a20004f89e000278000001cc1044e89c0801b4208281c80003f09b00026c0000000025c000001a60004d099000264000001900004b095000254000002d22344688c2cc59cb408a1600fc388450881c02d02b1b01304906d),
  (0x8683c281a0f0e868441c1a1207b8b6412ae9f042bab8127968041e5e4123b28070ecd81c3b3b04aeab010baba04a1ddc10878704, 0x2201bc580af1142304684521e244570ad21a324560901aa0005b0b51d4000538a6000298000001c0000548a80002a0000001f00dc528a406c1b41b8220002f4000001c4000410a0000280000001ba000510a100028400000),
  (0xb1ae410c6c6048bc7c1e2f22040bcbc125b440716d141e5b4b04a56181095950434340126a59041a9a812a1930428684121a0e0e, 0x1fa0004c0bf0002fc000002061505d0b92020005c0b70002dc000001b60605287f05e1b40f8171dc0005f0bd1e80005e0bb0002ec000000002d4000001d00005a0b30002cc000001d8000590b10002c40000019a1c438832),
  (0xa8a5010a2a2049ad68106b6b04abe8010afaf048f0a41c3c37078f0b4103c3c049e9a4107a7a04aeeb410bbbb04a21e010888804, 0x224000698d20003480000020e000688d000034000000212000678ce00033800000230138630c509a2b42703022c000518c4000310000001fe000640c700031c0000020a000618c2000308000001f4000608c000030000000),
  (0xb1ee810c7c704a25e410898904b471410d1d104a5a1c10969604930d41c4c46071313012301c0a8c0801c3021078c08c10dada04, 0x248000710e100038400000234000700df00037c000002440005b0de000378000002280006e8dc0003700000025e10c6d8da0842b4218270003b400000198168580702401986c0ad1363243f06523e0006b8d600035000000),
  (0x909012a3950428e8c12b0a1042c2c0126c53071b1501e6c5b04af2b810bcbc049eda8107b7b048f4a81c3d38078f4b8103d3d04, 0x434000002660007a0f30003cc00000262000760eb0003ac0000021807c6d86d0742b41301e24c000770ed250000750e90003a40000023a000740e700039c0000026c184730e50c02b43084026a000720e300038c00000),
  (0xf8f812d2c60434b48128a7a0422a2812dbd00436f6c1297880425e5c124d36071351c1e4d3b04135341224150a890601c242207, 0x4000000028e0007e8fc0003f0000002740007f8fe0003f8000002860006a8fb0003ec000002700007d0f90003e4000002a21587c0f70aa2b42b0362a00006c8f60003d8000002c222c7908a2c02e0788f016e3245c077),
  (0x894641e251a04094681eb1a2042c6c4125c4507171541c5c5c04af6bc10bdbd04b22ec10c8c8049f1ac107c7c048f8ac1e3e2f04, 0x2fe35c8790e2fa0007790d21a4a4778d62aa000891110004440000021e1408610b09e2b42802f000454000002a6000849080004200000029c000829040004100000028200083906000418000002b21d8819022ae00080900),
  (0xfca02a3f2c070fcb41e3f3004a2dec108b8b04b93681298890426260124e3707938f0104e4e04a925810a4a404894503825150e, 0xda228458442ee224900c9188438518882ec0008f91e2c60008e91c000470000002d60007a91b2ba0008d119000464000002e01b08c1172de0008b115000454000002b60008a11300044c0000025a2346688c1142a866070),
  (0x17574121b0f0e06c3c3e1b100a06c442a1b1207b26f010c9c904b4f1c10d3d3049f58c1c7d64079f5b012dcd10437370123f270a, 0x4b80000035a4409692c2ce59cb488c2d022c6608a15a2a85706d3584a8959292e80009412700049c000002e40009212300048c000001e2098860ad0902b4170252ca000931252da00091121000484000002201bc6608a),
  (0xc4b81c313104a662810999904a965c10a5a50493ce01c4f490793cf4104f4f04aca8c10b2b204afac010bebe04975181e5d4c04, 0x1c64a47209b000578000003060009d1390004e4000003020009c1370004dc000002902109b0c9106324420603140009a9340004d0000002f6000999320004c8000002f2000989300004c000000256190978c93100008512e),
  (0x1797812d4c8043535012130b0b84c3028130c0b04c342addd20437774126d54071b5b412e5db04a31f0108c8c048c4742a312107, 0x53c0000032a000a714d00053400000000530a614b000328a5149000000000aa000000000c9320000a394600051800000256170a28c900053c0000031c000a194230a000a0940000500000003542b89f93e3523909e93c),
  (0xc8bc1e3224040c8c812a6980429a9812b3a4042cecc12503907940f810505004afec410bfbf04b2af410caca049791c1e5e4d04, 0x2004a4808b738a0009d95e0005780000033a000ae95c00057000000336000ad95a000568000002fe27cac95834c000ab95600055800000332000aa9540005500000032e000a9952000548000002901eca88c9348000a814f),
  (0x144ec1e513f04b572410d5d504b7b4c10dede0497d201e5f4e0417d7c12e6dc049b970106e6e04a35f4129a8b0426a6812322207, 0x1ec4a46c8b7386000bb175364000ba1730005cc00000360000b91710005c4000002fe258b810e382000b796e0005b80000035c000b696c37e000a216a0005a800000342000b296433e000b196200058800000358404b015f),
  (0x1f9f8129b8c0426e6c12a7990429e9c12b4a5042d2d0123323070cc901e332504b02c810c0c004b2ef810cbcb04144d42a513a07, 0x61c00000378000c298400061000000374000c198200060800000370000c0980000600000003ba47cbf97e2bc6489d90d3b8000be97c36c000bd97a0005e800000368000bc9780005e00000015a2a85706d3262f8bb929),
  (0x35b5812dfd40437f7c1226150e898681c261b07b9f741240280a900b41c403c0710100126049079813c106060049bd74106f6f04, 0x65800000390000ca99400065000000000584a60aa0005f4c99920000000017538c000c818f3c6328b09493ba458c698c22a5f88b0c400069c000003262d0a41293b2000c5189000624000003ae000c418700061c00000),
  (0x98540106161049c178107070049fdb4107f7f04a723412a89a042a2a012b5a6042d6d412c1b3043070412ccbf043333012d6ca04, 0x3c0000d31a5000694000003c0000d21a300068c000003be000c31a2000688000003a8000d09a03a4000cf99e000678000003a0000ce99c0006700000039c000cd99a00066800000398000cc99800066000000394000cb996),
  (0xaa66c10a9a904ada9c10b6b604b0ad010c2c204b370010cdcd04b5f2c10d7d704b835410e0e004ba37812412e07904c410414104, 0x3be000de1bb0006ec000003be000dd1b90006e4000003be000dc1b70006dc000003be000db1b50006d4000003be000da1b30006cc000003be000d91b10006c4000003be000d81af0004d4d49a8000000c59a700000000000),
  (0xb3b0410cece04b633010d8d804b875810e1e104ba77c12422f07908c8104242049894412715f041c5c412806e0420200108e8e04, 0xe71cd00000000000000000e61cb00000000000000000e51c900000000000000000e41c700055cd6192000000e29c400000000000000000e19c2000000e09c000000000000000000df9be0000000000000000000000),
  (0x90cc01c43310790ccc1252350a14948127260041c9c812816f0420604128f7e0423e3c12aa9c04adea010b7b704b0ed410c3c304, 0x5d8ee9ab0000000015e000000ee1db0003c4d516600000000000000000ec9d800000000000000000eb9d600000000000000000de9d500000000000000000ea1d3000000e91d100000000000000000e81cf00000000000),
  (0xc2c20130805044d0a011271d044705411140f044382c110a080441c1412031d0e80c782a03240700cc81e03610480ea410030403, 0x7b8039e60007b0029e5000038000000000300000000002800000000020000000000180000000000c00000000004000000006a8d68aa000328b0949000714f11e10000000015e000000f01de000000ef9de00000000000),
  (0xd9150110c0907d51141182740445c44134535045cd901335280458d5013281d0444030131d150454d1413150f04c3c2c11443504, 0x800131f6000110ff9f20007f00f9f40000b4000000000d0000000007e80c1f0000094000000007dc0a1ed000078000000007d4079ea000080000000007cc069e900005c000000007c4059e80007bc049e700004c00000),
  (0x712e41321180446448139e91046e2b0139183044b084131811044241815ab9e04e0dd0119d9104c4430137464044806011908304, 0x204000000008442ea06000240000000008382c20400019c00000000828252010001940000000082c1e9fe0002a90a1fb00015c0000000081c1e1fd00012400000000814151f8000808171f900012c000000000ec00000),
  (0x56d3013d0c504c684811e2da04cecb413c5b904c34241d231a0476740114b3b04ee6b0132d210473f1411120d07eb278113a2d04, 0x3b4000000008805b216000888562150003500000000087c51a130008704c2100008ac45a0f000358000000002d4000000002f40000000085c4120d0008603f20c00025c000000003250ca090008483420800022000000),
  (0x54500118d7e04c4c341f6d5c04cc490111b13075f5b4113f31044946c135c4c04f8f6813241a045b170134c3b044c09013dad004, 0x69c0000000068000000000000a42290008c0a22280008c49da260006ad19224000590000000005d4000000005d4000000008b08522100089c7aa1e0008a877a1d000494000000008946ca1b0004780000000088c6aa1a),
  (0xc0e38135240046a80c11625204e39f8119c8e04c986c13403104df9b411332604, 0xefa36000000ed2350000000000000000000000000000dea330006f800000000000c8a2f0008dcc5a2e0008d0c322d0006d400000)
]

private def coverRow26 : List (ℕ × ℕ) := [
  (0x8d49c1035350489c701027270487050101c1c04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x1e0000680c0000300000001a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x840281e100b040402c1c28280499554106565040747412554504155541015150403c3c1245350411514120b070702c201c080505, 0x3801c090100420000481502a044048060000380000003e0000c01700005c00000000030000000300000a01300004c0000000002800000000020000000280000780e000038000000240140280402a0400380302204409004),
  (0x1595812170e0705c3c1e171004a19d8108686048a4741029290411918121e150407878127665041d9d8103636048583c10161604, 0x78000000580240e01102c068058080660001082005c0001202300008c000000620000781d0000740000000005c0000005200006819000064000000480000f81e0000780000000004c0000004c0000581600005800000),
  (0xe0e01257460415d5c122a1e040a8a81247360411d1c10666604a561810959504830201c0c080887c58101f1f048dca010373704, 0xc0000000a00000f82f0000bc00000082000148280000a0000000860000c02700009c0000000008c000000700001702d0000b40000008e06c0e01a08c1182401007800013025000094000000740000a02200008800000),
  (0x19d9c1248370412120122b1f040acac12110a0a8442c1c110b0a044301ea3950428e8c12201407080541e2017041dddc12382904, 0xd8000000b00001d0390000e4000000a60001e03b0000ec000000900700e0100b80841602b0560d0160110b6114150200940001c0370000dc0000007e02c1601a0320ac0680a098000198320000b40000009c00018830),
  (0xb0741e2c200425a5812180f0706060120905059e198107878049611c105858048e4a810393904ac68c10b1b10421e1c12675604, 0x3a0f80780c0d00002604b000124000000f20981f83e00012c000001680d41a8340d400017044000110000000c800021842000108000000c400020840000100000000aa00025049000124000000000dc000000b400012036),
  (0x9e59c10797904292901259480416564123a2b040e8e8128877042222012bfb1042fefc126857041a1a01249380412524122c1c07, 0x1080002d05900016400000000150000000fa0002c05700015c000000ec00029852000148000000f60001c051000144000000cc0002a854000150000000de0002804f00013c000000d80002704d000134000000be0341f82b),
  (0x9a56010696904884541c211e07084841297870425e5c12ccbf043333012190e0a0643c2a1910078644410191107928e4104a4a04, 0x1120003206300018c0000013a0a42f85e0501141481900019c0000011a00025060000180000000fe00033065000194000000e80b02403407c1181f81a1280cc2e0451260001e85b0b61c01e83210c0003106100018400000),
  (0xb633010d8d80492ce8104b4b049e9a0107a7a04a965810a5a50496924105a5a04a25e0108989042cac8123b27070eca01e3b2c04, 0x12c0003f87e0001f8000001400003b0750001d4000001440003786e0001b8000001480002a86d0001b4000001300003606b0001ac00000134000350690001a4000000001940000010403c2f83e0441780a00e11600034067),
  (0x16d6c122d1d070b4a41c2d2d043030012988804262601222160788860102222049a964106a6a048482c28120b0b848301c120c0a, 0x2140000018c0c4410810601e01881d000228000000001f8000001560003d87a0001e80000017a0f03c8781760002e8770001dc000001520003e87c0001f00000019e1703a07319c3386803419a1c4390700e023839045),
  (0x33734126b5a041adac12a6970429a9812e3d8049eda4107b7b04930d41c4c3607930ec12b3a4042cecc128a790422a28125b4a04, 0x254000001900004c09700025c000001940004688c0002300000015a0004b095182000448880002200000014e0504105e04e2040c01317e0004588a1860003308700021c000001700004208300020c0000016c00043085),
  (0xb8a81e2e21040b8b812c1b20430704125c4b0417170120d08080342422998904266641223140a08c542a23170708c601e231904, 0x801c0208281ce0004009b00026c000001be0003f89e000278000001a80005009f00027c000002d8244488902d25a8b588e1a40004d099000264000001640fc3a04608a1cc2e02b1ba1304a0700ee2bc2e84b1b800049892),
  (0x68481e6c5b041b1b010d9d904a9e6010a7a7048f0a01c3c37070f0f0127c6a041f1f012b4a5042d2d0128b7a0422e2c122e1e07, 0x21e330570921ca0005b0b50002d4000000002b0000001d6000558aa0002a8000001ee0e8538a60721c01d0220002f8000001c2000548a80002a0000001c6000520a300028c000001ae000510a1000284000001d21044e89c),
  (0xa31ec108c8c048bc7c1e2f22040bcbc125d4507175181e5d4c04b3b0010cece04a6a28109a9a04868383a1a0f0a0683c3a1a1107, 0x1f2000608c00003000000020614c5e8bc2020005d8ba0002e8000001b40605388105e1c00f8171da0005f8be1f60004b0b90002e4000001de0005c0b70002dc000001a01d03a0342241c8590b111c2404884622224c580af),
  (0xb6b3410dada04aa26410a8a8049b570106d6d048f4a41c3d38078f4b4103d3d04ad69810b5b5049f5ac107d7d04b0acc10c2c204, 0x234000568d500035400000218000690d10003440000020a0006a0d300034c0000022c138630c509a2f027030228000528c40003100000020e000650c9000324000001fa000640c700031c000001fe000618c200030800000),
  (0xb0ed010c3c304a35f0108d8d04b3f0410cfcf04934d81c4d47071353412301c0a0c0742a3020070c0841e302304a6e2c109b9b04, 0x24a000718e200038800000230000708e00003800000023c0006f8de0003780000025410c6d0d90842bc218270003b0000001e8170590730e02383903e2421a06e8af1363c8400672400006e0db21c0006b8d600035800000),
  (0x90881c242404b976412a99a042a6a4126e55071b9581e6e5d04ada9c10b6b6048f8a81c3e39078f8b8103e3e049f9b0107e7e04, 0x1743305d87700043c00000272000658f0258000778ee0003b80000021407c6d07006c2bc1201e246000768ec24e000758ea0003a80000026c188748e80c22bc3104026a000738e600039800000238000728e400039000000),
  (0x9fdb4107f7f04b430810d0d004a39f4108e8e04b6f3810dbdb04938dc1c4e4807938f0104e4e04a7230109c9c04890542a241807, 0x276000829040004100000028e0007f8fe0003f8000002700007e8fc0003f0000002840007d8fa0003e8000002a21607b8f60ae2bc2c0392a00006c0f50003d4000002660007c8f80003e0000002c223c7a08e2c02ec798f2),
  (0x94543a2519078946810251a07aaa6c10aaaa04979181c5e57071797812b7a8042dedc12c4b50431310123f2b078fcbc103f3f04, 0x11c2cc67873300370889102fc0007890f21e4b4788db2aa0008710d000434000002cc1408510909e2bc2802f000488000002a60008610b00042c0000029200083906000418000002b21d8819022ae0008090000040000000),
  (0x100a02a402c07100b41e403004b733c10dcdc04a3df8108f8f04b9b68129d8d0427674124f380713d241e4f3d0413d3c1225140e, 0xe0238478452f022c908f21884405288a2ee0009011f2d00008f11d000474000002ba0008e11b00046c000002c80008d1192b60008c11700045c000002e21b08b1150d63303604d2e00008a11300044c0000026224468090),
  (0x86c40281b110a86c481eb8a9042e2e0125f470797d34105f5f04b16d810c5c504b470c10d1d104a01941c806607a01b81240270a, 0x2d623c6788e15e2cc580703564b89792d2ea0009612b0004ac0000025e1909512930a000841280004a0000002e600093926000498000002dc00092924000490000001e6090850af0882bc170232c6000919222241c87a08e),
  (0x8c4841c312e070c4c412e7db04a41fc10909004a7a38109e9e04940e41c504a07940f810505004aae7010abab0486c3c381b0f0f, 0x34e39c9f13d1cc4b47389b0005780000030c000a11413040009d93a0004e8000002f80009c1370004dc000003122189b0cc10a330430613100009a9340004d0000002f4000999320004c800000358448989302d45a8b6090),
  (0x31b1812130b0b84c3028130c0b04c342a604807181641e604e041818012d2c40434b48126f56071bdbc12ddd0043777412311d0a, 0x54800000000538a714d000334a614b000000000b3000000000cc2941f4a88cc0f83303e857342000a814f00053c0000031a000a49480005200000025e168a294400053c00000316000a3946000518000003502c0a013f),
  (0xa45d81e9180048c8881c322f078c89010323204a7e3c109f9f04ab27410acac04944e81e513f041454412b9aa042e6e412c6b704, 0x2220b8798af33c000b1962384404b015f2004b4808ba3820009e15e00057800000338000ae95c00057000000334000ad95a00056800000348280ac958346000ab9560005580000032a000aa95400055000000326000a9952),
  (0x948ec1c523c079490012c7b80431f1c12d3c50434f4c126149079853c10616104b7b4410dede04ba370127057079c17810707004, 0x3302fcbc13d1ea4b46c0ba37e000bb976364000ba9740005d000000360000b99720005c800000300260b891037a000b816f0005bc0000035c000b716d0005b400000352000b41672941bcb30cc376000a196500059400000),
  (0x98940106262049c57c107171042060412a0900428280123323070cc901e332504ab67810adad04aeaac10baba04948d42852360a, 0x3a8000c418700061c000003a4000c29840006100000000061000000370000c1181000604000003b0480c017f2bc65c9e10f3ae000bf17d36c000be17b0005ec00000368000bd1790005e4000002c223c8908e15e2cc58070),
  (0x98545226160a898681c261b07b22e410c8c804b531810d4d404904a02a412d07104f41c414104b7f4810dfdf04ba77412624a07, 0x166534a70b33ea2c0890b33e85f8cc1973a06a8cb17d392000ca9940006500000038e000c9992000648000003d8334b09913b0450c818f2265fc8a0c40006940000038a000c698c00063000000386000c598a3302d8c492d),
  (0x908c41042420498d2c1e63510418d8c127260041c9c812826f0420a0812a19104aba7c10aeae04aeeb010bbbb04898505226150e, 0x3e2000c71a500069400000356350d212d3d4000d19a2000688000003d0000d09a0000680000003cc000c199f00067c0000039e000cf19d39a000ce19b00066c00000396000cd199000664000002d84c4988903ec584a70b3),
  (0x1cdcc1283700420e0c10929204abe8010afaf04af2b410bcbc04b26e810c9c904b571c10d5d504b834c10e0e004bab7812422e07, 0x6f0000003e4000dd9ba0006e8000000006e8000003c6000dc1b70006dc000003c2000db1b50006d4000003be000da1b30006cc000003ba000d91b10006c4000003b6000d81af0006bc000003b2000d71ad3de4d4d39a6),
  (0xac28412bdae042f6f412cabb0432b2812d6c80435b5812e1d4043878412ebdf0490cbc1e43320410d0c1064460a9914812736104, 0x3e2000e79ce3e2000e69cc000730000003e2000e59ca000728000003e2000e49c8000720000003e2000e39c6000718000003e2000e29c400055ce1197000000e09c00000000000015e52c668703e4000df9be3e4000de9bc),
  (0xb5f2410d7d704b8b5410e2e204bb38012443007110c41e44330494cd8285353049d18810747404a11c410848404a4e0410939304, 0xef9de00000000000000000ee9dc00000000000000000ed9da0005dcec1aa0000000015e000000eb9d60003ccd416900000000000000000ea1d300000000000000000e91d100000000000000000dc9d000000000000),
  (0x8d0901c3432070d0d01254410415150127563041d5d41285720421614129482042525010a2a204afabc10bebe04b2ef010cbcb04, 0x704f79ee0000000015e00000000000000000ea9eb00000000000000000f51e900000000000000000f41e700000000000000000f31e50000000000000000000000000000f19e200000000000000000f09e000000000000),
  (0xc20141135280449c74111c15044503c110e0b04428201107050480c705203250700c981e03640480ec0100304038d0743a341e0a, 0x7fc029f8000038000000000300000000002800000000020000000000180000000000c0000000000400000000538b614d00075cfa1f3000000001be000000f91f0000000f89f0000000000000006a0d60b3000334b094b),
  (0x430241f56460445c4411867704d18d811766604cd8a011100c04ca07411655604c745411554604c543c130f0b04514d8130b0804, 0x11509a0500083c0fa070000c8000000000b4000000008340c20300008c000000008280a20000008000000000820079fd00007800000000818069fc00005c00000000810059fb000808049fa00004c00000000804039f9),
  (0x7330011191204e925811bfb2044b08413968704c6044110906056c69013877704c443011a396044806013776604d995811958704, 0x1f800000000248000000008842aa160001940000000019c00000000870252140008781ea110002cd14a0e000150000000008681c2100008601520b0001240000000012c000000008541720c000848122090000dc00000),
  (0x57534131a1204f6734133c2d04c34241d231a04f370011e3d904530f0132d2104f02c811120d077633413b2a4044ecb413211804, 0x3b0000000008d0572280008c056a270008c852a260008f447a2200036c000000008b84b2230002b0000000002f8000000008ac402200008a83fa1f00033116a1d000254000000008943321b000228000000008902ea19),
  (0x4cc98115241046460413130d07dbd781331240446c4c1d806f04500c411251b04d793413241a045b978134d3c044c09013e4d904, 0x6f8000000006f00000000067400000000000a523a000904a1a390009089e2380006a921a37000588000000005d8000000005f4000000008f0842330008ec78a31000488000000008d86c22f00047c000000008d465a2c),
  (0x40c0413342604e8a4811443404d4d0411b0a2045914c139281046864813261b04d04c413816f04, 0xf6a47000000f224700000000000000000eaa460007940000000075800000000924dca4400073800000000924cb240000920c723f000914c1a3e)
]

private def coverRow27 : List (ℕ × ℕ) := [
  (0x8d89c1036360489c701027270487050101c1c04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x1e0000680c0000300000001a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x840281e100b040402c1c28280499d5c10676704074741015150495d181057570403c3c120b070702c201e4636041191810080505, 0x3e01c090100420000481502a04404806000038000000360000c01700005c0000000003000000000028000000300000a01300004c00000000020000000240140280402a040038030280000780e0000380000002204409004),
  (0x1616012170e0705c3c1e1710048a47410292904a29e4108a8a0411d1c121e150407878127967041e5e4103737048583c10161604, 0x680000005c0240f81102c07405808066000108200620000781c000070000000560001202300008c0000000005c0000005200006819000064000000480000d81a0000680000000004c0000004c0000581600005800000),
  (0xaa66810a9a9041e9e8122a1e040a8a8124837041212010686804830201c0c0808a6a28109a9a0487c58101f1f048e0a010383804, 0x8c0001b8360000d8000000000a800000080000148280000a00000007c0000c02700009c0000000008c000000920780f81d0901202501006e0001582a0000a80000007800013025000094000000740000a02200008800000),
  (0x1a5a41249380412524122b1f040acac12110a0a8442c1c110b0a044301e201407080541e2017048e4a4103939049651c10595904, 0xe0000000ae0001d0390000e4000000aa0001e03b0000ec0000009407c0f8100b80841702d05a0d0170110b611c1602008802c1701d0320b40680a0980001983209c000188300000c0000000a00000d82f0000bc00000),
  (0x8603c1c1818048b0701c2c1d078b080109b9b049eda0107b7b0496920105a5a048e8a8103a3a04adea410b7b70422e2c12695804, 0xfa0982204300012c000000c00342202d03810c0780c0d40002604b000114000000d000015841000104000000c80001f03d0000f4000000c40002003f0000fc000000a600023045000114000000000d8000000b200012038),
  (0x9f1a4107c7c0496d24105b5b042aaa8123b2b040ecec128c7a0423230126a59041a9a812c6b70431b18124a39041292812090505, 0x10a0002c858000160000000fe0002b85600015800000000148000000e20002a854000150000000f40001b851000144000000de0002804f00013c000000cc00029852000148000000d80002704d000134000001700d41a834),
  (0x884541c211e0708484126b5a041adac12190e0a0643c2a1910078644410191107a722c109c9c0492ce8104b4b04b531810d4d404, 0x13c0a43005f05011c148190001a4000001160003206300018c000000ec0b8250340861202201d1300cc2e04712e0002105b0b61c8210321120002305d0001740000010e00031061000184000000f00003306500019400000),
  (0x27674124c3b0413130127d6a041f5f412e1d404aae6c10abab0497128105c5c04a35ec108d8d048f09c1c3c28078f0b010b8b804, 0x1e400000140000388700001c0000001440003786e0001b80000011e0003c0771480002986d0001b40000012a0003606b0001ac000001340003406700019c0000010403c3004304417c0a00e11a0003506900019400000),
  (0x8b4741c2d29070b4b4128e7c0423a3812120b0a0482c2e120c07048302a22160788860102222049b16c106c6c0431f1c129d8c04, 0x1920c4410810601f01881c0002300000016c00042884000210000001a41703b0751a2344698341a01cc3a0720e42403a0471800f03e87c17c0002f07b0001ec000001520003f87e0001f8000000001dc000001580003d079),
  (0xa7a34109e9e049b570106d6d043575412ac9c042b2b0124d3607134dc1e4d3c049f9ac107e7e04ae6a810b9b9049752c105d5d04, 0x1960004d0990002640000018c0004a8940002500000000023800000188000448880002200000014e0504105f04e2040c0131740004688c1840004588a000228000001780003308300020c0000015c0004388600021800000),
  (0xb8a81e2e21040b8b8128f7d0423e3c125e4c0417978120d08080342422c8b804323201223140a08c542a23170708c601e231904, 0x7e1c8200281ce0004009c000270000001aa000510a10002840000019c0005009f00027c000002dc24c498922d65b0b68901ae0003c09b00026c000001681103b04808e1d42e02d1ba1304c0720f62c42f04b1b80004b896),
  (0xa7e38109f9f04b5b1c10d6d6049b974106e6e04ab67410adad048f4a01c3d38070f4f4127f6c041fdfc12baab042eae8122e1e07, 0x1da0005b0b50002d4000001de000478af0002bc000001c6000570ad0002b4000001ca000560ab0002ac000001f20e8538a60721c81d0220002e4000001be000548a80002a0000001c2000520a300028c000001d21004f09d),
  (0x2eeec122f1f078bc88102f2f04a41f810909004b26e410c9c90497d181c5f470797d34121a0e0e8683c281a0f0e868441c1a1207, 0x30c0000020a154600bf2060005f0bd0002f4000001e2000610c1000304000001f60005e0bb0002ec000001b40605388105e2980d8171d60005d0b91a61d83b0342221d05a0b31202484984822025c590b121c33c58096),
  (0xb5f2010d7d704a823c10a0a004b8f54126f5e041bdbc12ae9e042bab8123e29070f8e41e3e2d040f8f812806d042020012bbac04, 0x2320006b8d6000358000002180006a8d40003500000021a000550cc202000670cd0003340000020e000658ca0003280000022e138648c809a2fc2703022a000528c700031c000001fa000630c5000314000001fe000620c3),
  (0xaf2b410bcbc04a05b810818104b2ae810caca04a45fc109191048c07028301d0a8c0801c3021078c08c124e3707139201c4e4e04, 0x248000728e400039000000236000718e20003880000023a000708e0000380000002260006f8de000378000001ec1705a0750e42403a0432441a86e8b11383cc400692420006e0db2520f86d0d907a2c41f0270003a800000),
  (0x93ce01c4f490793cf4104f4f04a864010a1a104b935812af9f042bebc127057071c1601e705f048fca81c3f3a078fcb8103f3f04, 0x29415c7c8f80ac2c42b8392920006c0f70003dc00000256000788f00003c00000026e000778ee24c000768ec0003b00000021406c6d0a60703641201a23e000758ea268188748e80c22c43103f264000738e600039800000),
  (0x2f6f412402b07900bc10404004a09bc10828204b2eec10cbcb04a4a0010929204b632410d8d804890542a241807090881c242404, 0x418000002ae1c4829042aa0008190200040800000272000809000004000000028a0007f8fe0003f80000026c0007e8fc0003f0000002760007d8fa0003e8000002c02607b0f52be2f87a0f317a33c5f07b00043800000),
  (0x141281e503e04141401225140e094543a2519078946810251a07a8a4410a2a204ac28010b0b0049811c1c6059071818012bdae04, 0xd633c3604d2d00008a9140004500000026024c698921202dc690752fa3708810f2f60007910e21c4b0790db2a600089912000448000002980008610b00042c000002c81408510909e2c42802f0004780000028e00083906),
  (0x9049c2841280a904b01c412d07904c012ccbc04333301283670720da01e837004b672810d9d904a4e0410939304b975c12503907, 0x2221d07b0900e4240488472ea234910f318e43c5288c2e8000909202cc0009212300048c00000286090850d90822c4158232b60008f91e2c40008e91c000470000002b20008d91a000468000002b80008c9182d41b08b916),
  (0x1454412a3920428e8c121b0f0e06c3c3e1b100a06c40381b110a86c481eb1a1042c6c4126148079853810616104afabc10bebe04, 0x4c4000002ee0009b1350004d4000003604449812f35e6bcd889235c244690901202dc690751622dc5907235a4b49712c2e40009592a0004a800000304190949283020008412700049c000002e00009312500049400000),
  (0xb36f410cdcd049c5601c717104b6b2c10dada048c4742a3121070c4b81c313104b9b60129482042525012513a071452c1e513f04, 0x314000a39460005180000025c164a19420005200000030a000a29440005100000034e2c8a013f34c39c9f13d1cc4b07389c000574000003060009d93a2f20009c9380004e00000031021c9a13310c33c4386130e00099131),
  (0x2929012523b079490010525204aca8810b2b20484c2c2e130c0a04c302c130d0aafec010bfbf04989241c625b079893c10626204, 0x56000000340280ab95633e000aa95400055000000326000a995200054800000000544a8950000340a794e000000000b7000000000cf318000a614b00052c0000029a1fca50cf0fc33c3f85633a000a494800052000000),
  (0x18d8c12cebe0433b3812dbcc0436f6c127259079c98010727204b9f64123222070c8bc1e3224040c8c812957907a560c12a49304, 0x59c00000352000b816f0005bc00000346000b31650005940000029a1bcb20cf370000a096300058c00000342000b116138040caf95e2044b0818bd37e0009e15d000574000002200aca18b1334000ad95a32a000ac958),
  (0xcc901e332504a965010a5a504ace8c10b3b30494cd82853370a94cf01c533d0794d0412c0b1043030012634a0718d701e635004, 0x2ba65c9e10e3a8000bd97a36a000bc9780005e000000366000bb9760005d8000002c0244888901622dc5907237a2e8ba93d1ee4b06c0b9378000ba173356000b91710005c4000002fa254b516912843c4a86b374000b4167),
  (0x108f81c424204b3efc10cfcf04b733410dcdc049912c1e6451041919012e8da049cd681e7361041cdcc128468072121012332307, 0x2285f08a8c70006900000038a000c618b00062c00000386000c5189000624000003302b8c412c3a0000c398600061800000382000c29842fa22cc110f39c000c09800006000000029a1a0bf8cf000600000003aa484be97c),
  (0x1d1d0128571042161412a69504898505226150e098545226160a898681c261b07ad29010b4b404b06c810c1c104908a02a422d07, 0x670000003c2000bf19b00066c00000396000cd1992dc4c098092402580a88b716e540a88b74002c8888b73fe5eccc1973a66b0cb17a392000ca9940006500000038e000c9992000648000003ce340c89903aa454c798e),
  (0x2d6d412c2b30430b0812d0c0043434012ddce043777412432e0790cc410434304ba76c12654c0799548106565049d16c1e746204, 0x6d0000003b8000d99b20006c8000003b4000d59aa0006a8000003b0000d49a80006a0000003d44c8d31a53f8000c69a4000690000003ac000d19a235a338d012c3ca000cf99e000678000003302a4a692c3c6000ce99c),
  (0x3474412decf0437b7812eadc04910bc1e443204111101066470a999341e6653049d58c10757504a19c81086860425a5812b5a504, 0x718000003da000e29c4000710000003d6000e19c23fe554e0197406000df9be0006f800000162538680723aa3acde97c3f4000de1bb3f0000dd1b90006e4000003ec000dc1b70006dc000000006dc000003bc000da9b4),
  (0x914c01c453107914cc1254370a950f41c5454049d99010767604a1dcc10878704a5e1010979704ada9812c3b40430f0c12d1c104, 0x5d0ea9ac0000000015d000000ea1d30003d0d39d2000524d699700000000000408000e81cf00073c00000408000e71cd00073400000406000db1cc000730000003e6000e59ca3e2000e49c8000720000003de000e39c6),
  (0x95508105555049dd9410777704a21d010888804a62141098980429e9c12c4b5043131012d2c20434b4812dfd00437f7c12ebdd04, 0xe89e600000000000000000f29e400000000000000000f19e200000000000000000f09e00000000000000000000000406000ef1dd00077400000406000ee1db00076c00000406000ed1d900076400000406000ec1d7),
  (0x22624129986042666412a896042a2a012c5b604b4f0c10d3d304b834410e0e004bb37812341d0e8d0782a3424070d0c81c343404, 0xfb1f500000000000000000ef9f400000000000000000f99f2000000f89f000000000000000000f79ee00000000000000000f69ec00069cd80b7000340b014e0006fcf51e90000000015d00000000000),
  (0x80c545003151580d1c2a03170a80c6c1e03760480f10100304038d470523525078d498103526079590c105656049e19812897504, 0x8050396c00000000150000440f396b000340b694e00080d032050000010220200000101a0200000000000000544b7150000750ff9fe000000f41fd000000001be000000fe1fb00000000000000000fd1f9000000fc1f7),
  (0xca07411675804c745413150f0455d1c130f0b04c2c2011463704c20141136280449c74111c15044503c110e0b044282011070504, 0x86407a0e0000680000000085c06a0d00085405a0c00005c0000000084c04a0b00084803a0a00004c0000000084002a09000038000000000300000000002800000000020000000000180000000000c0000000000400000),
  (0x6dea8138b7a04c4430112018046a66c137a6804da160110c090766a2c1358470445c44118a7a04d1cdc11796804cdca011100c04, 0x148000000008a81ba200008a41621d00012c000000001140000000089815a1c0008881221a00011d12a180000d8000000008840da160000c8000000000a8000000008780c21400008c0000000086c0a21100008000000),
  (0x534f4132d2104448341fc7b80478754113c2d04ee2a8132118044644811d4c704eaa6c11c6b80442418171811044b084139b8b04, 0x2e4000000008f04023100033d1f22e0008e43c22f00023800000000230000000008d43322c0008d82f22b000258000000001dc000000008c829a27000194000000002dd1da1f0008c0212230001a4000000008b423224),
  (0x46c4c1d41310460dc411251b04d813813241a045c18011302404d38f4115f4e04c6848133d2d04f8b54130d090748c6813d5c704, 0x6b1292460005cc00000000568000000005e80000000092c842430009287924100047800000000480000000009146c23f0003a8000000009105823a00090852a370009005523800093048a3400036c000000008f447a33),
  (0xe9e5811453404d510811b6a704599501396840469a5813261b04d08c4138471044cc98115342046561013130d07dc58013312404, 0xefa5600000000000000000e8a550007800000000074c00000000964db25300072800000000968cb24f00095cc6a4e000950bf24d0006f8000000006ec0000000066400000000000a6a49000940a0a480009449e247),
  (0x3035404c0e9c110301077140c13342604, 0x10225b00000101a5b0000000025b00000000000000000f4258)
]

private def coverRow28 : List (ℕ × ℕ) := [
  (0x8dca0103737048a0701028280487050101c1c04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x1e0000680c0000300000001a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x840281e100b040402c1c2929049a964106a6a0407474101515049651c1059590403c3c120b070702c201e47370411d1c10080505, 0x3e01c0a0100420000481502a04c04806000038000000360000b81600005800000000030000000000280000002e0000901100004400000000020000000280140280402a040038030240000780e0000380000002604c0a004),
  (0x85c381c170f0785c40105a5a048a874102a2a04a39f0108e8e0412120121e150407878103838048583c101616049f1a8107c7c04, 0x5c0240f8130300740580806600010820000068000000620000781c000070000000520001202300008c000000000580000005600006819000064000000000440000004c00005818000060000000480000d81a00006800000),
  (0x1f5f412af9f042bebc122b1e040acac1249380412524120c080703020206b6b0487c58101f1f04a7e38109f9f048e4a410393904, 0xa00000007e0001a8340000d0000000860001582a0000a8000000820000b82700009c000000920780f81d0901202501000008c00000078000130250000940000006a000148280000a0000000740000902200008800000),
  (0x23e3c124a390412928126c5a041b1b012110a0a8442c1c110b0a044301e201407080541e2017048e8a8103a3a0496d20105b5b04, 0xd0000000ae0001d0390000e4000000b2000120380000e00000009407c0f8100be0841702d05a0d8170130bc11c1602008c02c1701d0320b40680a0980001983209c000188300000c0000000a00000d82f0000bc00000),
  (0x8b4701c2d1d078b48012cdbe043373410a0a0049f9ac107e7e0497124105c5c048ecac103b3b04afabc10bebe048b07c102c2c04, 0xba0342302d0381140780c0d40002604b0c800029852000148000000000f8000000d00001483d0000f4000000cc00020840000100000000c400021842000108000000a60001f83e0000f8000000aa0001e03b0000ec00000),
  (0x9fdb0107f7f0497528105d5d048f0b0103c3c042c2c012907d0424240120905059b56c106d6d0492ce8104b4b048603c1c181804, 0x10a0002c858000160000000f80002b856000158000000e60002a85400015000000000148000000ea0001a851000144000001700dc1b8360de0002804f00013c000000da0002704d000134000000fe0982304500012c00000),
  (0x884541c211e070848410bfbf048643828190f0a864401e191104064441e6e5c041b9b8124c3b041313012a18f042868412dccd04, 0x13e0ac2e85c05411c158190001a40000000018c000000f40b82503608a1202301d12c0cc2f84712a0002205e0bc1d822032118000330650001940000010e00031061000184000001120001f85a000168000000e200032063),
  (0xa8a4010a2a20433b38124d3c041353412806d042020012b1a0042c6c4125e4b0417978123d28070f4a41e3d2d04a45f810919104, 0x1540003a8740001d0000000001c000000142000398720001c8000001380003786e0001b8000001460002986b0001ac000001260003686c0001b00000010603c2e8450441700900e11c000350691200003406700019c00000),
  (0xb8b8125f4c0417d7c12927f0424a4812c0b0043030012120b0a0482c2e120c07048302a22160788860102222049bd74106f6f04, 0x2340000015a000438860002180000015e000428840002100000016c00032080000200000001a617c3d0791a43486a0361a21dc3c0760ec25c3c0471800f03f87e17c0002d87d0001f40000014a0003e07b0001ec00000),
  (0x88c6412cfbf0433f3c12a3910428e8c12705e041c1c0124e3707138e01e4e3d04a05b810818104aca8410b2b2048b8741c2e2a07, 0x1ba0004a89419a00038891000244000001920004808f00023c0000018800049892000248000001500484185c04e2080b8111740004708d1780004608b00022c00000184000448880002200000018e0c4418820601f81881c),
  (0x8bc781c2f2b078bc84102f2f0483420200d0908b06c410c1c104a4e0010939304981341060600488c502823150a88c5c1c231807, 0x1cc10c4f89e0841d82182a1c80004089d000274000002d22684d0992cc59cb40971b2000518a20002880000019e0004e09b00026c00000196000508a0000280000001681183d04808e1e42e82d1bc1304b0760fa2c42d84b),
  (0x185201e614e04b430010d0d004a924810a4a4049c57c10717104b7b38123e29070f8e41c3e3e04ace8810b3b304a09bc10828204, 0x5e29c0d8161d40005d0b91de0005b0b50002d4000001d0000578ae0002b8000001c4000568ac0002b0000001d6000450ab1e40e8540a70722781d0220002e4000001c0000550a90002a4000001b6000528a400029000000),
  (0x2d2d01283700420e0c12c2b20430b0812301f078c08810303004a520410949404868383a1a0f0a0683c3a1a1107068481e614707, 0x320000001f2000620c300030c000001f6000610c100030400000206154600bf2020005f0bd0002f4000001da0005e0bb0002ec000001a81e83d0362261e05a0b312e2644d048224254590b1220340580941ae05c54082),
  (0x347441295820425654124f380713d241c4f4f04b7f3c12a5930429694127260041c9c8123f2a070fce81e3f2e040fcfc12b4a304, 0x360000002160006d8da000368000002461046b8d6080318208270003a400000212000668cc210000678ce000338000001fa000658ca0003280000021e138638c609a2fc2703021a000530c5000314000001fe000648c8),
  (0x900ac1c403b07900bc10404004ad69010b5b504a11c410848404b0ecc10c3c3048c47028311d0a8c4801c3121078c48c12d1c104, 0x260188730e50c22c43104225c000720e300038c00000240000740e700039c0000022e000710e100038400000232000700df00037c000001ee1745a0790ec25c3c04523c1a86f0b113a3d04086923a0006e8dc22a0006c8d8),
  (0x890542a241807090881c242404940e41c504a07940f810505004a5a0c10969604b834012a6940429a98127359071cd681e736104, 0x2b22587b8f62b02f87a8f417a3405f07d0004400000028815c790f10ac2c42b8392860006a8f00003c00000024e0007c8f80003e000000262000778ee24a000768ec0003b00000020c06c6b8a70703581201a236000750e9),
  (0xa9e5410a7a704989201c625b071898812b6a5042dad812412c07904c010414104b12d010c4c404a15c810858504b4b0810d2d204, 0x28c0008590a000428000002ba1408310509e2c42802f000468000002820008410700041c000002a41cc819022a000080900000400000002740007f8fe0003f8000002660007e8fc0003f00000026a0007d8fa0003e800000),
  (0x219ac1e867304b4f0c10d3d304894503825150e894641e251a04094681ee1d104a5e1010979704944e81c514b07944fc10515104, 0x7a2c4148232a80008d91a2b60008c918000460000002582686a09912e348698792ec374891112e8000799102204a0798dc2aa0008a91429c0008b916000458000002c61b48790e0d83403684d2c20008690c00043000000),
  (0xaa25810a8a804ade9810b7b70498d241c635c0798d3c10636304908a02842290a908b41c422e07908c412c5b5043171412866a07, 0x2d600093926000498000002ca00092924000490000002f4198919220ca340330402f200082121000484000002261e07b8970ec25c4b0472dc2388f0f418a4445308d2da0008e91c2be0009011f00047c00000270090830d6),
  (0x3535012745a071d1d012e2d204a621410989804948ec1c524c07949001052520486c3c381b0f0f86c40281b100e06c442a1b1207, 0x4e4000003241649c13700054c000002ee0009a9342e0000999320004c80000030421c9812f10c340438613000009712d0004b40000035444c9612b3526a4d58993502586989712e2dc698791622dc5907634e4a495128),
  (0x4c342aa997042a6a412b8a7042e2e012644a07191741e6450041919012c6b60431b1812321d0a8c8841c322f070c8c812d4c404, 0xd0316000a714d00053400000308000a31450005140000032a1f0a20d00f63403e056328000a1942000508000002fc000a0940000500000003422c89f93e3403909e93c1c64a07209d000558000002f80009d139),
  (0xccc01e3324040cccc12755b071d5b41e7562041d5d412e3d304a65f01e99860494cf01e53410414d4c12130b0b84c3028130c0b, 0x2004a0808bd36e0009d9560005580000028e1bcae8d00dc3403784f35c0009b15c0005700000032c000ad95a2240a49c0b131a000aa153332284a9151330000a814f00053c00000000530a614b000344a514800000000149),
  (0x950dc2854380a950f41c543e079510812b9a8042e6e412654b07195781e6551041959412c7b70431f1c12d5c5043575412332207, 0x2b2258898971622dc590763682e8b713c1e04a06a8b9366000b696c346000b596a0005a80000036224cb19621244444986c360000b09600005800000033a000b296400059000000336000af95e00057800000370404ac157),
  (0x9994810666604b5b1810d6d604b935012765c079d98c107676040d0743a3423070d0901e342504a1dac1c878704aaa6010aaaa04, 0x38a000c017f0005fc00000374000bf17d0005f40000036a000be17b2ec230bd111386000bc9780005e00000016e2dc89897396474bb1752ac63c9d910394000ba17328e1a0b90d00005e00000034a000b816f0005bc00000),
  (0x898505226150e098545226160a898681c261b07aae641243290a90cb81c433f0710d0c12baa9042eae812c8b8043232012664c07, 0x2d24b0960993e8564a60b716e52ca60b73e62c8898b73e45d0c818f392698c7173380000c698c3b8344c49883b6434c39862185d4868c50006780000037c000c598a00062800000378000c218300060c000003202b4c1181),
  (0x910bc1c444007910c810444404b5f1c10d7d704b975412674d0799d4c106767049dd741e7764041dddc12886c07a21d010888804, 0x3be4b8d019f25a63c970e33de000c299e0006780000039c000ce99c00067000000398000cd99a34e32ccc9283b2000cc19700065c00000320294ca9283ae000ca19300064c000002ec214c91113aa000b899100064400000),
  (0x914c01e453304115141068480a9a1381e6854049e1781e7865041e1e01289750422624109a9a04aeea810bbbb04b26e410c9c904, 0x3e4540dc18f406000db9b60006d800000162520688763963a8da1753da000d99b234e310d89283d6000d81af0006bc000003d2000d71ad0006b4000000006b4000003a4000d29a4000690000003a0000d19a200068800000),
  (0x918d01255380a954f81c5555049e59810797904a29d8108a8a04a6e1c109b9b04af2ac12caba0432b2812d8c8043636012e6d604, 0x412000e51c941a3d4d09c83e450ce398f00072400000400000e29c4000710000003fc000e19c2000708000003f8000d61c1000704000003cc000e01bf3c8000df1bd0006f4000003c4000de1bb0006ec000003c0000dd1b9),
  (0x9590c105656049e99c107a7a04a2ddc108b8b04a7220109c9c042b2b012cbbb0432f2c12d9c9043676412e7d704918c41c463207, 0xe31da00000000000414000ec9d800076000000414000eb9d600075800000414000ea9d400075000000000750000003f2000e91d1000744000003ee000e81cf00073c000003ea000e71cd40c5b4e59a633c698c2956),
  (0xa31e0108c8c04a7624109d9d04ab66810adad04b32f012daca0436b6812e8d8048d4743a351e0a8d4901c3533070d4d412563f07, 0xf59ea00000000000000000f49e800000000000000000e99e700000000000412000f31e5412000f21e300078c00000412000f11e1000684d50b7000344ac9480006dcef9de0000000015600000000000000584ed9a6),
  (0x23634129e8a0427a7812ae9b042bab810bdbd04b6f2c10dbdb04ba76412361c148d8941e3626040d8981e57440415d5c127b6804, 0xff1fd00000000000000000fe1fb0000000000000000000000000000fc9f800000000000000000fb9f6000530b494b000728f91f1000000ee9f0000000001b6000000f79ee00000000000000000f69ec),
  (0xc403e03110a00c443803130780de81203cc0400c100e27151409c545627170a89c6c1e584504161601269480a1a5a4128d7904, 0x14b00044906166000000000b70000000019e0000010520800000104a08000000000000007d1039670000000014b000344b41480008150320400000101a0200000000000000448ee16600000000000000001001ff),
  (0xc745413150f0456520130f0b04c2c2011473804c2014113729044a074111c15044503c110e0b04428201107050480c3c3e03100e, 0x87c06a1500087405a140000580000000087004a1300086803a120000440000000086402a11000038000000000300000000002800000000020000000000180000000000c000000000040000000083d07a0e0005a0a60b7),
  (0xc443011201804df5ac11afa004430241f6b5a0467e3c11171104d6920118e7d04d20e0133829045f1ac11100c04ca474116a5a04, 0x8c81622500012c000000008b814a240000f80000000011d16a200008a8122220000d0000000000c8000000008a40da1e0000a0000000008980ba1b00088c0921800008c000000000800000000088407a1600006800000),
  (0xcb88411120d07f3afc113d2e04c846013bfb0044644811dcce04ec28011090605c6044112d2104736fc13a08f046fac0138f7d04, 0x91040a3a00034122a3700090038a36000234000000008f82da310008f032234000250000000001c0000000008e429a2f0002dd212280008e02222c0001a40000000018c000000008d41fa2b000148000000008c01aa27),
  (0x46c4c1d423204619d011251b04d893c13241a045cd8811312404d3cf8131a12045853c133e2e04c34241d231a04f7738114e3e04, 0x6992c24c0005b00000000054c000000005cc000000009448224900094079a48000468000000004700000000092c6aa46000928582410003a40000000091c5323f0009484c23d0003700000000090c4523b0002e400000),
  (0xeb26811463504d550c11bcac045a154139a8704c986c11ab9a04d0cc811342604e1dd0115443046661c13130d07cc89013746204, 0x98ce9a5c0007b800000000990e325b000794000000007240000000097cd6259000980c72550006fc00000000974c2a540006d800000000968b8a530006c80000000063000000000000a3a4f00095c9da4e0009589b24d),
  (0x303130740c0411270307da55413bdac044d89c117b6904732f413352604, 0x105a62000000000000000000026100000100a61000000fd26100000000000000000000000007ec00000000000eea5e)
]

private def coverRow29 : List (ℕ × ℕ) := [
  (0x8e0a4103838048a4741029290487450101d1d04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x1e0000680c0000300000001a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x840281e100b040402c1c2a2a049b56c106d6d04078781015150496d20105b5b0403c3c120b070702c201e4838041212010080505, 0x3e01c0a0100460000481502a04c04806000038000000360000b81600005800000000030000000000280000002e0000901100004400000000020000000280140280402a040038030240000780e0000380000002604c0a004),
  (0x85c381c170f0785c40105c5c048ac78102b2b04a49fc1092920412524121f150407c7c12160f0405858103939049fdb4107f7f04, 0x5e0240f8130300740580806a00011822000068000000620000781c00007000000052000108200000800000000005800000056000068190000640000004c0000581800006000000000044000000420000d81a00006800000),
  (0x2020012b5a4042d6d4122c1f040b0b0120c080703020224a390412928106e6e048805810202004a924810a4a4048e8a8103a3a04, 0xa00000007c000198320000c8000000860001582a0000a8000000920780f81d090120250100820000b82700009c00000000080000000780001302500009400000066000148280000a0000000740000902400009000000),
  (0x9bd70106f6f04844282a110b070442c28110c07b16d410c5c50424e4c12211407084541e2117048ecac103b3b0497524105d5d04, 0xb2000108360000d80000009407c0f8100c208c1782e05c0dc178130c011c168220a60001f03d0000f4000000000c80000008c02c1781d0320b80680a0a20001a83409c000188300000c0000000980000d82c0000b000000),
  (0x13130122e1d070b8781e2e2104b531410a5a504a05b81081810497928105e5e048f0b0103c3c048b480102d2d0492ce8104b4b04, 0x134000000be0342302e0381140780c0d6000288500b8000298520000f4000000d00001483f0000fc000000ca00020840000100000000c600021842000108000000aa0001e03b0000ec000000ae0001d0390000e400000),
  (0x29a9812826f0420a08125f4b0417d7c123d2d040f4f410b6b60482414169480042525012705d041c1c012180f0706060124c3b04, 0x168000001020002c858000160000000ec0002b856000158000000e80002a85400015000000000148000001760e01c0370e40001984f00013c000000de0002604b00012c000000fe09823045000140000000da0002704d),
  (0xa560410959504888541c221f070888812190e0a0643c2a19100786444101911079c5781071710431b18124d3c041353412a69304, 0x11e0003406700019c000001420ac2f85e05411c158190001a8000000f60bc2503708a1202301d1280d430847126000220600c01dc22034114000328640001900000000016c0000010c00031862000188000001100001f05a),
  (0x31f1c12725f041c9c812a7940429e9c124e3d04139381283700420e0c12b7a5042dedc12604c0418180123e29070f8a81e3e2e04, 0x1f00000014a0003b0750001d400000146000390710001c40000013c0003a0730001cc000001380003786e0001b800000134000298690001a4000001220003686c0001b00000010803c2f8450481780900e1180003586a),
  (0x2e2e0122f1e070bcac1c2f2f048482c28120b0b848301c120c0a985341061610488c581e23180408c8c1296820425a5812c7b604, 0x21c0000018c0c4420830601f81881c00022c000001a81843d87a1a634c6a8371a41e03c8770ee2543c847154000430850002140000017e0f03f87e17a0002e87d0001f400000158000408800002000000015c0002e07c),
  (0x1898812c8b704323201297830425e5c127360041cdcc12d6c604aa25410a8a80493ce01c4f390793cf8128471042121012b8a604, 0x2740000019a0004d099000264000001960004e09b00026c00000182000488900002400000018e0003808d1860004788e000238000001500484205e04e20c0b81116a0004608b16e000450890002240000017200044087),
  (0xae69c10b9b904a15c81085850483420200d09088c07c1c302c078c08810303004890502824150a8905c1c2418078906412624e04, 0x1b8000518a2000288000001ae000528a4000290000002c42604c0972be580b08951c810c508a00841dc2182a1c40004109f00027c000001661183d84808e1e82f82e1b41444a0770fa2c02e8501b2000498921920004f09d),
  (0x683c3a1a1107068481e988404262601263480718d241e634f04b5f1c12a996042a6a4127461041d1d0123f2a070fce81c3f3f04, 0x12a25c4c04821c24c588b0218344578921d00005b8b60002d8000001a005c5408305829c0d8161cc0005a8b41d2000570ad1c0000560ab0002ac000001bc000550a90002a4000001d80e8540a70722801d0240002d000000),
  (0x100ec1e402f0410100127562041d5d412baa8042eae81286730421a18123120078c48c10313104b26e010c9c904868383a1a0f0a, 0x9a2f827030212000530c4000310000001f2000648c8000320000001ee000618c2000308000001dc000608c0000300000001fe1545f8be1fa0005e8bc0002f0000001e00005c8b80002e0000001aa1ec3d83721e1e4598b2),
  (0x8c87428321e0a8c8841c3222078c89012cab90432b2812503907141281c505004a661410999904b632012aa97042aaa812402b07, 0x1ea17c5987a0ee2543c8452301ac6d0b013e3c84106a22e0006c8d82220006e0db00036c0000023a104680cf08031420827000394000002080006b8d60003580000020a000668cc1f6000658ca00032800000216138630c5),
  (0xb6724129a860426a6812ab98042aeac12412c07104f01e4130041050412765b071d9701e766304aeea410bbbb04a1dd010878704, 0x24c000780ef23e000770ed0003b400000234000740e700039c0000024618c720e30c42c031842242000710e10003840000020406c680a706c33c1081a226000730e522a000700df00037c0000020e0006f0dd00037400000),
  (0x908c410424204af2a810bcbc04b2ee810cbcb04a21d410888804894542a2518070948c1c252504944e81c514b07944fc10515104, 0x28e0007e8fc0003f0000002640007d8fa0003e80000025a0007b8f60003d80000024a0007c8f80003e0000002a82507a8f42a62f4798f21783445e87d0004300000027615c760eb0ac2c02b839272000670ea0003a800000),
  (0x898641e261a04098681edaca04948ec1c524c079490010525204a6e1c109b9b04ab26410acac04991241c645d071919012422d07, 0x2e03648710d2dc0007890c21849c788d8298000889102b41b48590a0d83443684d2b0000849080004200000027e000839060004180000027a0008210300040c0000029c130811010962c02602c000448000002921d07f8fe),
  (0x9954010656504af6ac10bdbd0490ca428432a0a90cb81c432f0790cc812ccbb043333012896d07225b81e897604898503826150e, 0x2d40008011b00046c000002ac0008d1190004640000026e1e47a8950ee2544a0472ca2308c0f21884d05308b2c80008b9162a00008a91400045000000260084810cf07e2c014820296000899122562606a89712a34c6a07a),
  (0x86c3c381b0f0f86c40281b100e06c442a1b120794cf01c534d0794d0410535304a7220109c9c04ab66810adad04995281c655e07, 0x33c43c9592a33a674cf8973382506a09512a2e86a07a1602e8588773364a0949272f02189192210a344430622ec00090920000480000002bc00092924000490000002b80008f91e000478000002d81948e91c0c834432840),
  (0x2bab812664b071997c1e6651041999812beac042faf812331e0a8cc881c3330070cccc12cdbc043373412775c071dddc12dbcb04, 0x4f8000003141d89d93a0ea3443b0563120009c9380004e0000002e80009e93c0004f0000003302c49b93632e3889a9341c249c7109f000544000002e4000991310004c4000003061649812f000528000002d00009692c),
  (0xb733012785d071e1c01e7864041e1e012130b0b84c3028130c0b04c342a543d079510810545404a75fc1c9d8007a762412ae9b04, 0x316000a814f3441bca70d10dc3443784b3420009714d00053400000422514a294441c348a194141a83d0814241857ca00d1320278a494831e000a3946000518000002ce0a4980b009e34419828302000a594a2f40009f93e),
  (0x154fc1e554304abe7010afaf04afeb410bfbf0499d301c67600799d4810676704b3af410cece048d08c1c3431078d09410343404, 0x1d449c670b434e000b2163328000af15d00057400000324000ae15b00056c0000034a244ad1591204344886c348000ac15700055c0000031a000ab1550005540000035e3f4a99521f849c7e8bc35a0009995100054400000),
  (0xb3ef810cfcf04b773410351e0e8d4901c3525078d49812795e071e5c41e7965041e5e4128a6e0722a281255380a154e42a553e07, 0x356000ba1730005cc00000352000b91711742e88789537e45cb816f2a26149990c37c000b716d2e0228b616b1124344506436c000b51690005a4000002801a0b38d10005a4000002a82509b8951604d8588773502d4b2934),
  (0x89c681c271b07a2dbc1e8b770422e2c12442a0a910bc1c4440071111012b09207ac27412c0ae043030012684d079a14c10686804, 0x3c65b8c318537a668c216d2e0204c190d38e000b31820006080000039c348bf97e39a424be97c2105bc848c4000654000002520ccb38d1366000c0980362000bd1790005e4000003722a8bc177370000bb1750005d400000),
  (0x1151412c1af043070412d0bf043434012694e079a55010696904b7b38127a5f079e998107a7a0489c505227150e09c545227160a, 0x65400000388000ca19300064c00000384000c919100064400000336324c8127396000c798e00063800000380000c698c30c294c5127392000c4988000620000002c44ac958973ca550a2987174510a28d33c82c487941),
  (0xb7f3c126a480a1a9242a6a4f071a9401e6a55049ed801e7b67041edec128c7007a31e0108c8c0427a7812453007115041e453304, 0x3a4000d59aa3302c4aa1361605046907737e398d417c236614800e13ba000d39a6336304d29273b6000d21a300068c0000030c270d11273b2000d09a000068000000000680000003c0484cb996240614908e13be000bd995),
  (0x958fc1c5656049f1841e7c68041f1f0128d790423634129f8a0427e7c12c2b004918c41c464207918d010464604b470010d1d104, 0x3c64e4dd9850006f40000037e378dc96f3de000dc1b70006dc000003da000db1b50006d4000003d6000cc9b40006d0000003ac000d99b23c651cd79ae28c614a38fc3e4000d69ac0006b0000003a8000d89b00006c000000),
  (0x15d5c127d62079f5a4107d7d04a39e8108e8e04a822c10a0a0042c6c412d2c10434b4812e0d00491cc81c47330791cd41256390a, 0x730000003a23e4cd985400000e59ca000728000003fc000e49c8000720000003f8000e39c600071800000000718000003d0000e21c300070c000003cc000e11c13ea590df99a32a668bd951408000df1bd4043cccc1bc),
  (0x9f9a8128f7b0423e3c12a18c042868412b29e042cac812d3c204b874412361e0e8d87c2a3625070d8d01c36360495d001e574404, 0x416000ee9dc416000ed9da00076800000416000ec9d800076000000414000e29d700075c000003f2000eb1d53ee000ea1d3000660cf0ba000348aa1410006b4e89d000000000151000000000003ea560e699a414000dd1cc),
  (0xa41f010909004a8a3410a2a204ace7c10b3b30430f0c12e2d20438b4c12371d148dc981e3727040dc9c1e5841079611410585804, 0xf79ee00000000000000000f69ec00000000000000000f59ea0000000000000000000000414000f41e73f0754001d5000514b11440006f8f19e2000000e79e1000000001bd0005d8f019a000000ef9de00000000000),
  (0x2464412a38e0428e8c12b4a0042d2d012c4b1043131012e3d3048a054502815158a05c2a281b0796518105959049ad24286b6b04, 0xff1fd00000000000000000fe1fb00000000000000000f49fa00000000000000000fc9f8000794fb16000000000144000348b09410007d0fa9f3000000f91f100000000000000438e715f00000000000),
  (0x80ccc1c03450780d5c12037e0400c100e1c0f0f87040381c100f87044281c110e0704c1c5a390e9691c126c56041b1b012917d04, 0x77d029f3000000001950000010520900000105a090000000000000082104207000584a28ba000000001440004390315f000000000ba00000000195000000000ba00000102203000000f820100000000000000001001ff),
  (0x5b570131e1504c543c115b4904c3c2c130b0804520e4130805044e0a811291e044745411140f044382c110a080441c1412032a0e, 0x680000000088406a1700087c05a160000580000000087804a1500087003a140000440000000086c02a13000038000000000300000000002800000000020000000000180000000000c0000000000400000000738f2a0d),
  (0x716d8139380044846013806e046d694110c0907db97011a4930445c44135c490464a0013493904ce4a8117f6e0444030132a1e04, 0x148000000008c819a29000140000000008c014a260000f40000000011d17a220008b410a230000c8000000000d0000000008a80da200000a00000000089c0ba1d0008940921a000080000000000880000000089007a18),
  (0x49068114f3f04cbc8811120d07f5718113e2f04c886011191204f1ad813b6a50442418171811044b88811d4c604e964c13110c04, 0x360000000002d0000000009104123c000345232390009043823800022c000000008fc2ea34000248000000008f42e2330008e829a310002e921a2b0008ec2222e0001a80000000016c000000008dc1f22c0008d416a28),
  (0x6762813332504ddd90111b130750ccc118977044986c13645004c9468117664044c89413503f04c684811635004cfcbc130d0907, 0x6000000000095c99a4e0009549724d0006692ca4c00058c00000000528000000005b4000000009408024900094478a48000448000000004580000000092c6724500092857a420003940000000091c532400009484b23e),
  (0x5f9ac11d3c304cd89c13b19e0451cd81356440470ac4116a5604e7a2813271b04d10cc11b09e044d49c138a77045551013130d07, 0x7c4000000007a800000000000e7a5e000990e2a5c00078400000000994dd25b000754000000006f40000000097ccca58000980c2256000974bda540006c8000000006f400000000968b3253000698000000009a0a024f),
  (0xc0f0c11030104c704c1de303044a0701f6b5604f0ec411372804, 0x1052670000000000000000102a660000000000000000000263000000f8262000000f4a6100000000000)
]

private def coverRow30 : List (ℕ × ℕ) := [
  (0x8e0a4103838048a4741029290487450101d1d04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x1e0000680c0000300000001a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x840281e100b040402c1c2a2a0407878126f5c041bdbc1015150403c3c125c490417170120b070702c201c080505924e010494904, 0x3e01c0a0100480000481502a04c0480600003800000000030000000360000b81600005800000000028000000000200000002e00009011000044000000280140280402a0400380302604c0a0040240000780e00003800000),
  (0x85c381c170f0785c40105d5d048ac78102b2b04129281295810425654121f150407c7c12160f040585810393904a05bc10818104, 0x5e0240f8130300740580806a00012023000068000000620000781c00007000000000058000000520001082000008000000056000068190000640000004c0000581800006000000000044000000420000d81a00006800000),
  (0x20a08122c1f040b0b0120c08070302022baa8042eae8124b390412d2c1070700488058102020048e8a8103a3a04aa25410a8a804, 0xa0000000860001582a0000a8000000980780f81d09612c2681007c000198320000c8000000820000b82700009c000000000800000007800013025000094000000700000902200008800000066000148280000a000000),
  (0x8442c1c110b0a044301e4c3a041313012715d041c5c410969604b2ee812211407084541e2117048ecac103b3b0497928105e5e04, 0xc40901782e05c0e4178130c2128168230ae0001c0370000dc000000b2000108360000d8000000000c8000000920001f03d08c02c1781d0320b80680a0a60001a8340a2000188300000c00000009e0000d82c0000b000000),
  (0x1c9c8124d3b0413534122e1d070b8781e2e21042a6a4123c2c040f0f0125f4b0417d7c1283700420e0c122d20040b4b412110a0a, 0x138000000d800028850000140000000bc0342302e0381140780c0d4000298520000f4000000c000021842000108000000c800020840000100000000cc0001483f0000fc000000aa0001e03b0000ec0000009a07c0f810),
  (0x1393812aa96042aaa8128471042121012604c0418180120905058f4b4103d3d042eeec12180f07060601297820425e5c12725e04, 0x17c0000010c0001f05a000168000000fe0002c858000160000000ea0002b856000158000001760e81d0390e40002a85400015000000000120000000fa09823045000148000000e00001984700011c000000dc0002784e),
  (0x8f8a41c3e2a078f8b812190e0a0643c2a1910078644410191107888541c221f0708888129883042626012735f041cdcc124e3c04, 0x10403c2f0450441740900e114000350690f40bc2683908a12c2301d12a0d43104a128000220610c21d82203413c0ac2f05d054128158190001a40000011800033065000194000001100003206300018c000001080003005f),
  (0x8c8c129984042666412cdbb049d1801074740493cf4104f4f04aae5c10abab04a15c8108585049853410616104af2a410bcbc04, 0x1ec0000014e0003f87e0001f8000001500002d8731440003a8740001d00000012e000390710001c4000001400003806f0001bc000001240003706d0001b40000011c0003606b0001ac00000120000248680001a000000),
  (0x940f81286730421a1812120b0a0482c2e120c07048302a2f1e070bcac1c2f2f04af6a810bdbd04989381062620488c581e231804, 0x160000450891580004408700021c000001a01883d07919e33c6883919c1dc3c0760ec2603c04a1840c4410810601f01881c0002240000015c00043085000214000001540004208300020c000001720f03e87c16e0002e07b),
  (0x890502824150a8905c1c2418078906412634f0418d8c129a850426a6812cebc049d58410757504ab26010acac04940e01c503907, 0x16a1183d04b0941e42f02e1ac14c4a8760f62c82e0521aa0004a0931880004b8960002580000018c000490910002440000018e0004808f17a0004708d0002340000017e0004608b00022c0000014a0484105d04e2040b811),
  (0x1d9d812ad99042b6b4123f2a070fce81c3f3f0483420200d09088c07c1c302c078c08810303004a1dd010878704afaac10bebe04, 0x2a4000001b4000538a6000298000001d00e0528a406e2741c0220002bc000002b426c4d89a2ae560ac8981c010c4f09d0841d82182a1bc0004009c00027000000198000510a1000284000001a60005009f00027c00000),
  (0x8c48c10313104a21d410888804868383a1a0f0a0683c3a1a1107068481ecfbd04a6e18109b9b04991241c644a079914012766204, 0x1f00005b8b60002d8000001ca0005e8bc0002f0000001a21e83d03920e1e05a8b41302684d84b20c250598b2208334588931c6000570ad1c4000560ab0002ac0000019405c528810582900d8161b8000580af1b0000550a9),
  (0x944e41c514b0714544129c87042727012ae9a042bab812402b07100ec1e402f0410100127763041dddc12bfac042fefc12312007, 0x226104650c90803042082700036c000001f8000660cb00032c000001e6000630c500031400000206144610c10a02e028830202000518c0000300000001e2000620c300030c000001d40005f8be0002f8000001f41545c8b8),
  (0x104f01e4130041050412785c071e1741e786404b02b410c0c0048c87428321e0a8c8841c3222078c890128976042262412d0be04, 0xbe2c8300422320006f0dd000374000001ec06c650a406c3241081a2120006e0db2160006d0d9000364000001de1785a8790ec2603c0452201a86b0b21383b04006921e0006a8d41fc0006c0d700035c000001fe000698d2),
  (0x894542a2518070948c1c252504a29dc108a8a04b46fc12523a07149301e523f0414948129d88042767412af9b042bebc12412c07, 0x290254778ee28e2dc768ec16c3345b87b0004100000022e000788f00003c000000238000750e926215c740e70ac2c82b83725e000640e60003980000022a000728e40003900000021a000710e100038400000236180700df),
  (0x94cec1c534d0794d0010535304a7a24109e9e04ac27010b0b004908b41e4231041090812654a07195781c656504b06b810c1c104, 0x29c1b0819020d63343605029800080900000400000002660007f0fd0003f40000025a0007e0fb0003ec000002721c87d0f926e0007c0f70003dc0000028413c7b0f509c2c82782c0004200000024c000798f20003c800000),
  (0x90ca428432a0a90cb81c432f0790cc812c2af0430b081226140e098543a2619078986810261a07b4b00128b6f0722dc01e8b7804, 0x2561e0778980ec2604a84a2ac228880ec1804a0518892aa0008790e2880008690c0004300000024226c6889a13033c680792c6354831052c200075904208474758d42800008590a2480847b0c907e2c81482026a00084908),
  (0x86c40281b100e06c442a1b1207950f01c544e079510410545404a7e28109f9f04ac67410b1b1049992c1c665f079994410666604, 0x320254680981302e8680791642e85987631e4788f91d2d22108d91a1063344205f2ce0008c918000460000002a00008b916000458000002940008a914000450000002bc190899120c6334320402b80007a11100044400000),
  (0x99d301c67600799d48106767048cc782a3322070ccc01c333304b0ec010c3c304b4f0412795d071e5c41c79790486c3c381b0f0f, 0x2f01d4989300e83343a8562ec0009792e0004b8000003142cc9592a312378949281ba4746f09c000514000002ca0009692c0004b0000002be000931252e8164921230b03342c8360004d00000032441c90920322644c989a),
  (0x9e9781c7a72079e994107a7a0484c2c2e130c0a04c302c130d0a954f41e5542041555412a08107282081ea08b04aca7810b2b204, 0x31a1b8a10cd0da3343704e31800091141000504000004144fc9f93e40e3389e93b40c8210493c40a55c9d0cd30425c9c9383020009b9360004d8000002a60a4920b208e334198282da0009a9342d6000999320004c800000),
  (0x958f81c563f079590c12b39f042cecc12684d071a1841e6853041a1a012c4b10431310123423070d0c41e3425040d0d012d4c204, 0x3342c0ab1281cc474640af332000aa954308000a814f00053c0000032c238a714d11a4144706b32a000a614b00052c000002fe000a5149000524000003443e0a39461ee4747c0b634000093945000514000002fa000a2143),
  (0xb570c12351d0e0d47838351f0a8d4901c3525078d498127b5f071edcc1e7b66041edec128c70072320c1c8c8c04958e02856390a, 0x32e000b296427e340908cf1742e8838980ec2604a84a36a43cb196228a5e893904366000b096034c220af15d10e4144406334a000ae15b00056c00000274198a99520ca3343303f0005b000000290254958981644a859876),
  (0xa35c41e8d79042363412442a0a910bc1c4440071111012b495072d2581eb4a0049a5381c6962079a55010696904b16c810c5c504, 0x2c61fcba105370000a89730005cc00000380338b917137e404b816f200588808c000061c0000023e0cca98cd0b43341f03233c000b696c3522a8b496815247455083350000b396600059800000338000b596a0005a800000),
  (0x2868412c6b30431b18126a4f079a954106a6a04b5b101227141489c543827151489c582a271a0709c6c1e7c60079f19c107c7c04, 0x62c00000362000c218300060c0000037a310c111d378000c09800006000000035e000bf97e2b44849089a3ac5209f97c1744f89f8cf3aa2cc8393b3a8584bd97a37c638bc9602f6288bc177374000bb1750005d400000),
  (0x1ad282a6b50071ad441e6b56049f5841c7d75079f5a0107d7d04a39c81e8e7a0423a3812453007115041e4533041151412a18207, 0x1644ec6707639c370cd16f2225e87a0db39a000cc99831e2f4cb11d1784745e88d396000ca994000650000002f6248c691d392000c618b00062c000003a2464c49882305e88c8dd3a0000b718700061c000002c61c0c3105),
  (0x15d5c127e62079f9a4107e7e04a3dcc1e8f7b0423e3c12a28c0428a8812463107119081e4634041191812c7b404b5f14126b490a, 0x6c80000036a360d49623bc000d41a700069c0000031e2b0d311d3b8000d29a4000690000003b4000c29a300068c000003c44dcd11a126c5e89b8f73c2000d019f00067c0000038c000cf19d388000ce19b3142cca412a),
  (0x9fd8c1e7f6a041fdfc12907c042424012a38d0428e8c10b5b50491cc81c47330791cd412d8c6043631c1257390a95cfc1c575207, 0x3863c4de97a3de000de1bb0006ec000003da000dd1b90006e4000003d6000dc1b70006dc000000006dc000003ca554da9b430e638b71453e6000d99b23ae000d89b038a6740019d3e23b4d71ad3a84bcd61ab25c5e8978e6),
  (0xa01ac12917d042464412a48e042929012b6a1042dad812d9c7048d8783a361f0a8d8941c3634070d8d8125840079611010585804, 0x400000e69cc3fc000e59ca000728000003f8000e49c8000720000003f4000db1c700071c000003d0000e31c5420628c90ba40e338a413b41e680e19c233e708d0145000748000003ca530df98e404000d51be0006f800000),
  (0xa49f810929204a963c10a5a504ade8810b7b7043232012371d148dc981e3727040dc9c1e5941079651410595904201742a806407, 0x418000ef1dd00077400000418000ee1db00076c00000418000ed1d900076400000000764000000004fcad13e0006ccea1d3000000e09d2000000001b23e859ce898e41a000e81cf00073c0000019a55c768b23a8424e717a),
  (0x24e4c12a6900429a9812b8a3042e2e012c9b50432724122815140a0545628170a8a06c1e5a420796918105a5a049b128286c6c04, 0xf69ec00000000000000000f59ea00000000000000000ec1e900000000000000758f31580000000013e000338ac93b000790f29e3000604f11c2000000f09e000000000000000418e015700000000000),
  (0x29e9c12b9a4042e6e412cab60432b28121c0f0f87040381c100f87044281c110e0704c1c5b390e96d1c126d57041b5b412937f04, 0xfe1fb00000000000000000fd1f9000000000000007dcfb9f60005649f8ba0000000013e000418fa957000000000ba00000000187000000000ba000000f99f2000000ef9f000000000000000000f79ee),
  (0x41c1412035d0a80cd01c03460780cd81203590480e4810030403920a83a483307121141c4848049b960106e6e04a520012a79104, 0x40000000047cf895700078507a0e0000000019f00000101a0b00000106a0b0000010620b00000000000000700eb204000740fa1e300000000187000000000000000010120100000000000000001001ff000000ff1fd),
  (0x44030132a1e04c7854116f5d04c543c130f0b0457128130b0804c2014114939044e0a811291e044745411140f044382c110a0804, 0x8c0000000088c07a1700088006a160000680000000087805a1500087404a140000580000000086c03a1300086802a1200004400000000038000000000300000000002800000000020000000000180000000000c00000),
  (0xea65813110c04e5a0811cbbb044846013827004430241dbaa904dc17411a8960445c44135d4a04d28e411958204ce4a811817004, 0x8d81f22b0008d016a270008c419a2800012000000000148000000008b814a25000129182210000f4000000008b010a220000c8000000000d0000000008a40da1f0008980ba1c0000a0000000008900921900008000000),
  (0xc684811645104cfcbc130d09074906811503f04448341f2f22044f8bc11191204c886013ccbb044241817bba904c6044112e2204, 0x91c58a3f00036c0000000091051a3e0009404ca3c000350000000002bc0000000033521a380009044023a0002240000000024c000000008f42e2330008ec2da320002e92022a0008dc24a2f0008e42222d0001a400000),
  (0x4d49c138c79045591013130d076823013332504de594111b130750ccc11261b0462de413655104c9468117865044c89413513f04, 0x6c80000000095ca8a4f000660000000009949d24c0005b00000000095493a4b0009489124a0006392b24900055000000000580000000004d0000000009347a24600093875a45000420000000004380000000092064242),
  (0x4a0701f6c5704f22d411372804601b011d9c804cd89c13b5a10451cd81357440471ed4116b5704e863013271b04d10cc11b4a104, 0x260000000efa5f00099cec25e000000000000007800000000079c0000000099ce0a5b000984db25900074800000000988d52580007140000000073000000000970c2a54000974bca53000968b725100067400000),
  (0xc0db0134836046500c13dac804c704c1d5b4804, 0x10626600000101a6400000000000000000fc264000000fa26300000000000)
]

private def coverRow31 : List (ℕ × ℕ) := [
  (0x8e0a4103838048a4741029290487450101d1d04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x1e0000680c0000300000001a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x402c1e84710421210102a2a040787812715d041c5c41015150403c3c125d4a0417574120b070702c201c080505928e0104a4a04, 0x2e04c048060420000d0190000640000000003800000000030000000340000b01500005400000000028000000000200000002c00008810000040000000280140280402e0480380302604c0a0040220000780e00003800000),
  (0x85c4012ac98042b2b0105e5e048ac78102b2b0487c54101f1f0412d2c129884042626012160f040585810393904840281e100b04, 0x6a000120230620001402700009c00000000064000000660000781c000070000000560000681b00006c0000000005400000050000108200000800000004c00005818000060000000000400000003e01c0a01204800004817),
  (0x17d7c10858504830201c0c08088b07c102c2c04afeb0124c3904131301220160408080107272048e8a8103a3a0485c381c170f07, 0xb00000000009c0000009e0780f81d09c138280120860001582a0000a800000074000188300820000b0290000a40000007c000130250000940000000008000000070000088220000880000005e0240f81303007405808),
  (0x8442c1c110b0a044301e2d20040b4b4124d3a041353412735e041cdcc10999904884501c2115078845c123b2b040ecec125f4b04, 0xc80901782e05c0ec178130c6134168230b00001f03d0000f4000000ac0001c0370000dc000000a8000108360000d8000000000c00000008c02c1781d0360b80680a0a40001a834098000198320000c8000000940000d02c),
  (0x26a6812745f041d1d0124e3b0413938122e1d070b8781e2e21048f0b0103c3c049813010606004a19c8108686042b6b412110a0a, 0x120000000d800025049000124000000d40002604b00012c000000b80342302e0381140780c0ce000290510bc00021842000108000000c000020840000100000000c40001403f0000fc000000000e4000000a007c0f812),
  (0x9d5801075750493cf0104f4f04aba6410aeae04824141687730421e1c12614d0418584123d2d040f4f412180f0706060129a8504, 0x10a0003005f00017c000001060002f05d000174000001020001d059000164000001720f01e03b0e80002a05300014c000000e40002b055000154000000e00002c05700015c000000ee09823045000144000000dc00018848),
  (0x98938106262048643828190f0a864401e191104064441e3e29070f8a81e3e2e04888541c221f070888812c1ad04a6e18109b9b04, 0x116000350690001a4000000f80bc2803b08a1382301d1220d43204d120000220630c61e0220340fe03c2e04504416c0880e112000338661300ac2e05b0541341581b000198000001180002386510e0003106100018400000),
  (0x88c581e23180408c8c12c2ae0498d3c10636304a721c109c9c049d98410767604940f410505004abe6810afaf04a21d010888804, 0x16e0f83b87616a0002d0750001d40000014c0004088014a00041882000208000001460003a0730001cc0000013c000390710001c4000001260003806f0001bc0000012a0003706d0001b40000011c0003606b0001ac00000),
  (0x9dd8810777704ac26c10b0b004944e01c513907944f812120b0a0482c2e120c07048302a89750422624122f1e070bcac1c2f2f04, 0x1660004588a0002280000016200043886000218000001420443f85b0521f80b010154000448881941903e07b1923246583b1901e43d0780f02643d04d15000042884000210000001780cc3f87e0641d81981c00022000000),
  (0x8c07c1c302c078c08810303004a29d8108a8a04b0ebc1224140a090542a241707090601e2419049914010646404a7620109d9d04, 0x1b010c4c0970841e02182a1ac0003e8960002580000018a0004f09d0002740000018c0004a89415e1183e04e09a1ec2e02e1a0148488780ea2b02d05119e0004808f180000498920002480000017c0004708d00023400000),
  (0xa2ddc108b8b04995281c654b0799544129e890427a78120d080803424223f2a070fce81c3f3f049e18c10787804ac67010b1b104, 0x1b8000598b20002c8000001860585087e0582800d0151a8000550a91b4000540a700029c000002962704e09b290524a50991be0e0508a006e25c1c0220002a40000019a000528a4000290000001a4000518a200028800000),
  (0x100ec1e402f041010012b29d042cac8127964041e5e4123120078c48c10313104868383a1a0f0a0683c3a1a1107068481ec4b004, 0x962d8260321ec0004f8ba0002e8000001d20005f0bd0002f4000001c4000600bf0002fc000001e01605b8b61dc0005a8b40002d0000001961f03e03b1fe1dc578ae13226c4e04e1fc240568ac1f831c5588f1c0000588b0),
  (0x1e9781e7a65048c87428321e0a8c8841c3222078c89012c5b104a31e0108c8c04948e41c524c0714948129f8a0427e7c12402b07, 0x6c308108191f60006a0d31ce1705787b0ec2643b84520e19c680ac12c3903e86620c000678ce1f2000690d11e8000668cc00033000000208104618c20802ec2082900034c000001e4000628c4000310000001f01305e0bb),
  (0xb1ac8128d79042363412533a0714d341e533f0414d4c12a08b042828012412c07104f01e4130041050412b39e042cecc127a5d07, 0x226000748e8216000710e1000384000002461586f8de0aa35c2b037242000608dd000374000002120006e0db00036c0000021e1786c0d70ba2b02f04221a0006b0d5000354000002020006d0d9000364000001d8068618a0),
  (0x9510010545404a863010a1a104908b41e4231041090812b49f042d2d012664b071997c1c666604894542a2518070948c1c252504, 0x27a0007b0f50003d40000024a0007a0f30003cc000002561c0780ef252000770ed0003b400000234000790f10003c400000268128760eb0922b02502c0003e800000276244738e62742d4728e416831c5a8750003f000000),
  (0x19d801e67520419d9c12b5a0042d6d41226140e098543a2619078986810261a07b1ecc128e7107239c81e8e7a04950ec1c544e07, 0xbe31c3004029a000751020004080000026e00084908000420000002302706589b1323246507b2a833c7f0fd2a4000718fc1f8450718ce26a00080900224084760c207e2b01402024e0007d8fa27e1a87c0f70d231c3504b),
  (0x86c481e7b5e071edcc1c7b7b04954f01c554f079550410555504a8a3410a2a20490ca428432a0a90cb81c432f0790cc812674c07, 0x3084548b1142c8150891110a631c2a036000498000002b420c8790e10431c4185d2b00008690c000430000002820008590a0004280000023e1dc738990f02644884d28e224838e41744704f88828c0008310529e18082103),
  (0x9a1341c6861079a14c10686804ada8410b6b6048cc782a3322070ccc01c333304b22d0121b0f0e06c3c3e1b100a06c40381b110a, 0x2d01c8919220e231c390552cc00090920000480000002ac00092924000490000002f82b48f91e2f63588e91c1aa4506b0960004e0000002a00008d11930e3fc8c11730c618c409b30a244650991322e06507b1582e056878),
  (0xd0d012c9b50484c2c2e130c0a04c302c130d0a9f17c1c7c74079f198107c7c04958f41e5642041595812a3840728e141ea38e04, 0x4e0000002de0009b9363f44c4989303ee3209792d3ec7e0fc92e3ea520960c72fe1b09a1330d631c360492fc000881320004c8000002ea24c9592a2e6000949280004a0000002880a0890ac09031c188272b800093926),
  (0x15ce42a573e0715cfc1e574304a3dc81c8f860723e3c12b7a2042dedc12694e071a5881e6954041a5a4123423070d0c41e342504, 0x158478568763182a8a391c1ba450608a9316000a3145320188a21430c231c3103f00056c000002e2000a09400005000000030422c9f93e1143f4458693020009e93c0004f0000003283b89d1391da450770b43240008d938),
  (0x9a93c1c6a63079a954106a6a048d47438351e0e0d47c2a3524070d4941e352604b2ad8127d60071f5d41e7d67041f5f41257380a, 0x336294ad15914845052882332000ac15700055c000002623288c0c91702e07f8990f02644884d34c418aa1532705a88d8fc348000a9151312000ab15532e214a794e1083f44285f32c000a694c000530000002762448f899),
  (0x89c681c271b079f9841e7e68041f9f812442a0a910bc1c44400711110129073072421c1e907b042424012b898072e2641eb8a304, 0x38a548b596a37660cb4951356278b4167354000b316500059400000364320b09603623d8af95e1ea54c7b0ba0005e4000002a81d0b21630e63f43a053350000a11620005880000022c0c4a20c70b231c1d03031c000ae15b),
  (0x2464412453007115041e4533041151412a4850729290126b50079ad58106b6b04b2edc10cbb80489c505227150e09c545227160a, 0x5f400000384434bd97a2185a8868d5382000ae9790005e4000002a81b8bc1770005f40000035c300ba97435a000b99720005c800000342000b897031a56c0015b2964608c09b38e4ecb716d1704c0988c938c2b47f96c),
  (0xa96181ea58f042969412ccac07b32e0126c4a0a1b12c2a6c51071b1481e6c57049fd881c7f77079fda4107f7f04a45d01e917c04, 0x2d621cc8114394000bb18f00063c000002580e88b0c7368000c718d2f82b49d91e1584b46407837e350c615e2045a8750d337c000c598a3082ccc11141644505988a378000c0980000600000002d6238bf914374000bf17d),
  (0x2e6e41258390a960fc1c5853071616012806307201e01e806a042020012927507a49f410929204918c41c464207918d010464604, 0x69c000003c2394d019f38a484cf19d2405a8908dd00068c0000034c334cd99a19854c668a439c000cc998000660000003082a0cb914398000cb195000654000003a84a4ca1932505a8948ed3a6000c919100064400000),
  (0xd8d01c363604965001e5944041656412816407a05ac10818104a4dd81e937e0424e4c12a6900429a981247320711ccc1e473504, 0x3226d8c913800070c000003ae4f4d89b03e4000ce1af0006bc0000036e388d716a3be000d69ac0006b00000034c314d59533ba000d51a90006a4000003b6000d41a700069c000003c8518d31a52f260cae9383c6000d21a3),
  (0x969041e5a45041696810825e0aa09941e826c04a51dc1e947f042525012a7910429e9c12baa4042eae812361e0e8d87c2a362507, 0x3ca560e1183406000e09c00007000000018e520728ac38a3ecdf96a3e0000df1bd36e370c216a3dc000de1bb0006ec000003d8000dd1b90006e4000003d4000d11b80006e00000040e5f0c38b83ee3209d92d40c648db9b6),
  (0x96d081e5b460416d6c126d4b0a9b5481c6d6d04a560010959504aa24810a8a804aee9410bbbb048dc74523726078dc9c10372707, 0x40c5ccea1b6414000e99d20007480000041c3f8d91d13ca534e818300074800000400000e71cd000734000003fc000e61cb00072c000003f8000e51c9000724000003b04c4a593041a690e29c4416000da9c3386754da9a3),
  (0x170e43a5c43079711c126e58041b9b81296810425a5812a993042a6a412bca6042f2f012ceb9048a054502815158a05c2a281b07, 0xb800062cf21c4000000f19e2000000e79e000000000000412000ef9de00077800000412000ee9dc00077000000412000ed9da00076800000412000e41d900071cec14900000000130000320a512d000758eb9d5),
  (0x121141c4848049bd64106f6f04a5e0812aa94042aaa812bda7042f6f412cfba048703c3e1c100e070403e1c110a07044381c1307, 0x17900000000000000000f91f100000000000000000f81ef000000f71ed00000000000000000f61eb00000000000000000f51e90007a0f41e7000528988b8000000001300003f8f3148000000000b800000000183),
  (0xc100e493407125181e4936041252412705a041c1c012835e0a20e0c12ab95042aeac12bea8042faf812d0bb04920a83a483307, 0x74d0320500000000191000000f9a040000000000000000101a0200000000000000458f094800000000000000001001ff00000000000000000ff1fd00000000000000000fe1fb0006c8e39f4000704f29d5),
  (0xc2c2013080504528e411382a044a478111d15044503c110e0b04428201107050400ca85203350700cd81e03370480d6c12039604, 0x86803a1100086002a1000004000000000038000000000300000000002800000000020000000000180000000000c0000000000400000000000000b800078d06a0c000000001c300000105a080000010520800000104a08),
  (0x6feb413725e0445c4411ac9904d792c134b39046621413392a044403011847204ca878131e15045c57813150f04c3c2c115d4b04, 0xe4000000008a810a200000d0000000000c00000000089c0d21c0008900b21900009c0000000088c08a1600008c000000000800000000088407a1500087806a140000640000000087405a1300086c04a1200005400000),
  (0x544fc11120d07cbc88111912044f8bc132218044241817181104f02b4112e2204eb66413110c04e661411211804e15c8110c0907, 0x2a40000000031d1fa360008f43ea3700023c00000000220000000008e02d2300002e11e2290008d42222b0008d023a2c000198000000008c81d2280008c416a250008bc18a26000144000000008b4142220001351721f),
  (0xccc94111b1307ded98114333044986c118e7b04d994813251a045e99811322504d48fc131a120459548130d0907cfcbc11241a04, 0x9448da4700060d29246000938882450005140000000054400000000498000000009247524200092871a410003e8000000004140000000091060a3e00090c55a3b00034c000000009304d2390009004fa3a00033800000),
  (0x609b41336270451cd813b9a404d611011ccb9045b16013a48f04c9c6c134433046e2901135270455d10138f7b04c4c341da38f04, 0x74800000000990daa5700070c00000000974d1255000978ce2540006cc000000006f400000000960bb250000964b4a4f000958aea4d0006340000000068c000000006280000000094ca124b0009849624800056c00000),
  (0x40c0413836d04d20d811978304c704c1d5c48044a0701f6d5804f36e411372804, 0x100a63000000f9a6000000000000000000f2a5f000000000000000000025c000994e7a5b000988e425a0007a400000)
]

private def coverRow32 : List (ℕ × ℕ) := [
  (0x8e0a4103838048a4741029290487450101d1d04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x1e0000680c0000300000001a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x402c1c2a2a04a1dcc108787040787812735e041cdcc1015150403c3c120b070702c201e5e4b04179781008050592ce0104b4b04, 0x2e04c048060000380000003c0000d01900006400000000030000000340000b0150000540000000002800000000020000000280140280402e0480380302c000088100000400000002604c0a0040220000780e00003800000),
  (0x5c3c1e171004ac26c105f5f048ac78102b2b0487c54101f1f0413130129b870426e6c12160f040585810393904840281e100b04, 0x3007c0580806c0001202305c00013025000064000000660000781c000070000000560000681b00006c000000000540000004c0000f01d0000740000005200005818000060000000000400000004201c0a01204800004817),
  (0xecec12604c0418180120c080703020208888048b07c102c2c04934e4104d4d0488058102020041d1d0123a2a040e8e812170e07, 0xc8000000900000d02c0000b00000009e0801081f09c13828012000094000000840001582a0000a8000000800000b02700009c00000076000148280000a00000000007400000070000088220000880000006202410813),
  (0x2262412110a0a8442c1c110b0a044301e2d20040b4b4124e3a041393812755f041d5d4109c9c04884501c2115078845c123b2b04, 0xf8000000a0084108120c4090188300600f0188130c2134178230ae0001d83a0000e8000000aa0001c0370000dc000000a60000f0340000d0000000000b40000008a02c1881f0360c00680a0980001b03509400019832),
  (0x8603c1c1818048b8741c2e1e078b884124f3b0413d3c127660041d9d8129d880427674123c2c040f0f012614d041858412897404, 0xea0a42284400012c000000b4034228300381100780c0c80002604b0cc00025049000124000000d00002404700011c000000d600017046000118000000b800021041000104000000bc0002003f0000fc000000c00001303e),
  (0xf8a81e3e2e04a7a24109e9e049dd8410777704940f0105050048241416b29c04a29d4108a8a0498938106262048f4b4103d3d04, 0x441640880e10a000320631060003005f00017c000001020002f05d000174000000fe0002e05b00016c000001700f41e83c0e40001c8510e200029852000148000000de0002a854000150000000da0002b85600015800000),
  (0x944f410515104ace74128b760422e2c12634f0418d8c12190e0a0643c2a1910078644410191107888541c221f0708888123e2907, 0x1160003686c0001b0000001180003586a1120003406700019c0000010e00033065000194000000fa0c42803c0881382281f11e0d83104d11c000218610c21e4218351240ac2d0590541341581b00018c000000f003c2d044),
  (0x848301c120c0a8bc781c2f2b070bcbc128c7704232301223160788c60102323049914010646404a7e28109f9f049e18810787804, 0x1841e83d8790f22543d84d16c0cc3c0770641d01981c00021000000142000408800002000000015e0ec3a87415a0002c0730001cc0000013e0003f87e0001f80000013a000388700001c0000001280003786e0001b800000),
  (0x90601e241904a35e0108d8d049954410656504a822c10a0a0049e58c10797904ad27812523807148e41e523e048482c28120b0b, 0xe62942c04b18e0004708d1740004a09300024c000001660004588a0002280000016200044888000220000001560004388600021800000152000418821360443c05904e1dc0b010146000428841881883e87c18630c6283c),
  (0x28684120d080803424223f2a070fce81c3f3f049e990107a7a04ad67c12301f070c0b01e3022040c0c01224140a090542a241707, 0x2800000027a2604c0972744ec9e0951aa0e04d89a06e2441c0220002880000017e0004f89e000278000001800004e89c1a0108490910821e42102a19c0003b090000240000001501143e84e09a1f02d03019013047879),
  (0x1edec12b6a0048c4801e3123040c4c4121a0e0e8683c281a0f0e868441c1a1207a39e4108e8e049992c1c664c079994812a18c04, 0x2c8000001b0000588b01cc15c578ae1c8000568ac0002b00000018a1f43e83c1e61d4540a712a25c4c04e1e4238530a51e03045208d1a4000558aa0002a80000017a0584d8770582680d015194000518a2198000508a0),
  (0xc8782a3221070c8881e322404a3de8108f8f0494ce41c534d0714d4c12a28d0428a8812402b07100ec1e402f0410100127b6504, 0xe829c3a8441f6190640a51203683b0631f4000638c61d00005f8be0002f8000001ec1005e8bc07e2d420027000324000001c40005d0b90002e4000001d81285b0b50922b8250321d40004c8b40002d0000001ae000598b2),
  (0x2424012543a07151381e543f041515012a38e0428e8c12412c07104f01e4130041050412b7a1049f1781c7c5f079f19812321d0a, 0x358000002201546a8d40a833c2a83721c0005d8d300034c000001f0000690d100034400000202170680cf0b62942e0411fe000670cd000334000001de000660cb1c00685e89a0682f00f0191dc000650c91ba1685407c),
  (0x245d01e917c04a923c10a4a404908b41e4231041090812674c0719d801c676704ae2881225150a894601c2523070949412907b04, 0x7c37c1301d22e000770ed218000740e700039c000002361b4730e5232000720e300038c0000023c120700df08e2942402c0003b40000020a000710e125223c6e8dc2502b46d8da158304568730003c0000001fa0006b8d6),
  (0x90cc812684d071a1841e6853041a1a012b9a304898503826150e898641e261a04098681e553b071553c1e5540041555412917307, 0x2680007d0f92721787b0f50ba3042f03f26e0006f0f40003d00000024a0007c0f72142606289712a30c6207c28431c790f12800006c8f01e04186c8c625e198760eb0ca3943304925a000750e90003a400000208078700bc),
  (0x6c40381b110a86c481e7d5f071f5d41c7d7d04958f01c5650079590410565604a964010a5a50490ca428432a0a90cb81c432f07, 0x12a2dc6207c14a2dc530792de41c8410629614c821030a4304298340004580000028c1fc809000fc3043f85b2880007f8fe0003f8000002560007e8fc0003f00000022a1d46e8a70f22544784d26a2147d8da1684484c884),
  (0x15d5c12a6870729a201ea691048cc782a3322070ccc01c3333049a5381c6962079a55010696904aea90121b0f0e06c3c3e1b100a, 0x46000000264098820df08c40c170252900008b9162d42988a9142d23388991219a41867090000498000002a81bc8810f0dc304378542a40008710d0004340000027c0008610b2e43cc851092e25c4b98972e023c62095),
  (0x9a93c1c6a63079a954106a6a04aee9410bba60484c2c2e130c0a04c302c130d0a9f9801c7e76079f99c107e7e0495cf41e574204, 0x2da21c9792e10c3c4438652d80009692c0004b0000002aa0009592a28e458001163ca490921233c4308911203c278cf21213c04e88f8c12cc1a08f11d0ce304340472c80008111c000470000002be22c8d91a2ba0008c918),
  (0x9fd841c7f77079fda0107f7f04960e02858390a960f81c583f079610c1292740724a241c9292048d08c1c3431078d09410343404, 0x3022049c9381003c44085d3000009b9360004d8000002a023c8a89514a450530742f028c9a9121a64185d8a22ee0009a1332f4180991310be3043003e00051c000002fc390941271c6418720ac2f80008892600049800000),
  (0x24e281e937d0424e4c126b50071ad901e6b56041adac12bc9b072f2701ebca6048d47438351e0e0d47c2a3524070d4941e352604, 0xe03c43885231c000981490005240000030a27ca314513c4184f87e306000a214300050c000002c40b8991030a23041c82d2ea000a4147248310850c316e2dc798950f22544784d3263e8a114124c55c888f0322000a013f),
  (0x1b1b01227141489c543827151489c582a271a0709c6c1e806207201e01e8069042020012442a0a910bc1c4440071111012937507, 0x5700000027a428850973644a4ad95a16e48c920c336229879959360500ac1573565b8ab13f32c250aa1531264184a06e32a000a91510005440000033c308a814f33a3a8a714d1d2504750b400059c0000031e1c4a594a),
  (0xa058c1c817907a05a810818104914c01c454107914cc10454504a51d81e947e042525012a7880729e741ca7a7049b1441e6c5704, 0x34e2acb69061544185588634c000b616b0005ac0000035a3fcb49681fc55c7f8cd358000a616700059c000002b0224b3165348000b216300058c000002841acb11610d43c4358460005d0000003342ccaf95e330000ae95c),
  (0xa55dc1c958c07a55fc10959504918c41c464207918d010464604aa2241ea892042a2a0126d4b0a1b5302a6d52071b54c1e6d5804, 0x2de284c09061404185088036c000c017f0005fc0000037e464bf17d23055c8c8e337c000be17b0005ec000002b020cbd112368000b01790005e4000002d4298a811414a48061079354328bc14d1e855c6f0c9352000bb976),
  (0x25a581247320711ccc1e473504aa6281ea993042a6a412bd9c07964e42a593f07165501c595904a09901c827a07a09ac10828204, 0x6500000039e4d0c99922ce5b8a612639c000c89902de274c790638a000c718d000634000002b01c8c610639836cc5189396438c418721a55c870d3000640000003722fcc298417c5045f89e370000c198200060800000),
  (0xaaa5010aaaa048d8783a361f0a8d8941c3634070d8d812bea704969001e5a44041696812836507a0db010838304a59e01e968004, 0x3ac000d21a300068c000003e25a8b90b73c4308949203e05f0d11a12f6684be1260006b8000003a8000c599f3844b4ce99c3b8000c319b00066c0000034435ccd199392000cc19700065c000003262e8cb14138e000ca994),
  (0xafea012371d148dc981e3727040dc9c1e5b410716d581e5b450416d6c12845e0a2117c2a846607a11b412977907a5e0410979704, 0x3cc000da1b33864909e9233fc644d81af3f8000d01ae35c700d01903a0510d696e2865b8a20fe3da000d61ab0006ac0000033c308b51201824e86d8a53603b8d51573b4000d49a8344348d39573b0000d31a500069400000),
  (0xb02a4122815140a0545628170a8a06c1e5c420797118105c5c049b9302a6e53071b9b812987a07a620810989804aae5410abab04, 0x3e4000e29c40006c8e193b000000001230003089e120000704e11c03e0574df9a13f4000df1bd0006f4000003f03c8cf1bc3a04dcdd96e0006f4000003603a0dc9573d4000dc1b70006dc000003d0000db1b50006d400000),
  (0x8703c3e1c100e070403e1c110a07044381c1307174e43a5d43079751c126f54079bd64106f6f04a660c10999904ab25810acac04, 0x74ce99d20004f0920b7000000001230003c8e893a000000000b70000000016e2742dcb50b73fc5dce79af402000e71cd3e0548e59a1402000dd1ca000728000003ec000e49c8000720000003e8000e39c600071800000),
  (0xa157c28858504aba6010aeae04b0aac12482a0e920ac2a483307121141c4848049c16810707004a6a1012ad97042b6b412c1aa04, 0x420e613a00000000000000000f51e900000000000000000f41e7000678d91df00036cb513a0006b0ef1c00000000016700000000000000000ee1db00000000000400000ed1d9400000ec1d700075c00000400000eb1d5),
  (0x928d41c4a3607928dc12725c041c9c812866e0421a1812af99042bebc12c3ac04924d01c494607924d8104949049c56c10717104, 0x738ff1fd000000001ae000000fe1fb000000fd1f900000000000000000f59f700000000000000000fb1f500000000000000000fa1f30006f8f81ef0000000017b000000ee9ee00000000000000000f69ec00000000000),
  (0x4e0a811291e044745411140f044382c110a080441c1412031e1400c7874034c0e80c9c1c03280780d7412039a0400c100c4a2a14, 0x38000000000300000000002800000000020000000000180000000000c00000000004000000007c4e9a050000000013b000000001200007f102203000000001db000001009ff000001001ff00000000000000000000b7),
  (0x6c270135f4c04d30e4119b8804ce4a811100c04ca87811877404c785411735f04c543c130f0b04c2c20115e4c04c2014114b3904, 0xb4000000008780d21300086c0b2100000940000000086808a0d00008c0000000086007a0c0000740000000085406a0b0000640000000085005a0a00084804a0900084403a080000540000000083c02a0700004000000),
  (0x448341f2f220446448132218044f8bc11090605c6044112e2204ec67013110c04e722011211804430241f887404dd17c11171104, 0x3051a22c0008c43b22b000234000000008b42c226000210000000002dd192200008a821a2200018c0000000089c1ca1f0008a017a1d0008941721c00012c000000001351221700088c132190008840f2160000d400000),
  (0x46c4c1f7d670450ccc11261b04645f413675304c9468117c67044c89413533f04c684811665304c34241f3f2f044906811523f04, 0x5b923a3b0009088123a0004cc000000004fc00000000458000000008f46f2370008fc6ca360003b4000000003e4000000008e45da330008e052230000324000000009044b22e0008d44ca2f0003180000000028800000),
  (0x611b81336270451cd813bda704d6510116d5904e9e4813271b04d10cc11bca7044d49c11584404e49f413130d0769a4813332504, 0x6f40000000095cd024d0006b800000000944c5a4a000948c32490006a000000000930b0245000938ab24400092ca62430005d000000000640000000005d800000000920982400009548fa3e00051c0000000091888a3c),
  (0x303280440c04114a0304e15b81348360466a14131c13075752011281c07db96411372804, 0x1012590000000000000000000000000000f5a56000000eea540007b000000000000e82530007b00000000000000250000960dd24f00076c00000)
]

private def coverRow33 : List (ℕ × ℕ) := [
  (0x8e4a4103939048a4741029290487450101d1d04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x1e0000680c0000300000001a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x402c1c2a2a04a29d4108a8a0407878101515049d57c1075750403c3c120b070702c201e5f4c0417d7c10080505930e4104c4c04, 0x2e054048060000380000003a0000d0190000640000000003000000000028000000340000a01300004c000000000200000002c0140280402e04803803028000088100000400000002a0540b0040220000780e00003800000),
  (0xecec12170e0705c3c1e17100418180122b1e040acac121f150407c7c104d4d04a7a2812160f0405858103a3a04840281e100b04, 0x88000000600241081503007c0580806a00012023000064000000640000781e000078000000560000681b00006c0000000004c0000004c0000e81c05200005818000060000000000400000004201c0b01204800004817),
  (0x8845c123c2b040f0f012614d0418584120c080703020222c1f040b0b0108b8b04938e8104e4e0488058102020041d9d8123b2a04, 0x940001a834090000190310000c40000008c0000d02c0000b00000009a0801081f098130270120800001582a0000a8000000000940000007c0000a02700009c00000072000148280000a0000000000700000006e00008822),
  (0x9893810626204a31d8108c8c04844282a110b070442c28110c078b480102d2d0493cec104f4f049dd8010777704884501c211507, 0xb00001f03d0000f4000000ac0001303a0000e80000009c084108120be0901802f05e0ec180150bc12c170230a80001c8380000e0000000a40001b8360000d8000000a00000e8330000cc0000008602c1801f0360bc0680a),
  (0x98d3c106363048f8b4103e3e048603c1c1818048b8741c2e1e078b88412503c0414140127861041e1e012a08b048f4b0103d3d04, 0xd600029051000144000000d20002a05300014c000000e60a421842000124000000ba0342182f03c1080780c0c2000250490c60002404700011c000000ca00023045000114000000cc000168440b40002003f0000fc00000),
  (0x9914010646404888541c221f0708888123f29070fca81e3f2e04a8630127962041e5e412090505944f410515104a35dc108d8d04, 0x102000318620001880000011a0ac2e85c05412c1581b000180000000e003c2e8420441700880e0fe000308600fa0002b0550f80002c05700015c0000015c0f01e03b0f40002d059000164000000da0002804f00013c00000),
  (0xa3de4108f8f049954410656504a8a34127a63041e9e812523e0414948128e780423a3812190e0a0643c2a1910078644410191107, 0x1320003e07b0001ec0000012e0003d0790001e40000012a0003686c1140003586a0001a80000010a000348680001a00000010600032864000190000000f00c02703b0841302181f1100d42f84b10e0002085e0bc1d020834),
  (0xa8e38127b64041edec12120b0a0482c2e120c07048302a53390714ce81e533f048bc781c2f2b070bcbc1223160788c6010232304, 0x14e0004188213a000408800002000000017217c3c0771702e05d03b16e1d43b0740e82383b04b1280443805c04e1bc0a0101360003f87e1580c83806f0621bc1901e0001f80000014c0e4398721480002d8710001c400000),
  (0x10100127c65041f1f012301f070c0b01e3022040c0c01224140a090542a241707090601e241904a41e8109090049994810666604, 0x2680000016a0004b896000258000001881004688c07e1d02002a1840003708b00022c0000014410c3c04c0961dc2e82f17a128440740e227c2d8491780004388616000045089000224000001520004288400021000000),
  (0x8683c281a0f0e868441c1a12079f598107d7d04a45ec1091910483420200d090899d301c674d0799d4c12a48f04900a81c403b07, 0x1c81cc510a111c2404884c1c621c5009f1c22d84f086196000548a80002a00000018c0004e89c000270000002522444889024c49c9408e1660504a06f05824c0d0131800004d89a17c0004c8981920dc4a09306c2301b822),
  (0x1f9801e7e6704a49f010929204950e81c544e071515012a59004904ac1c413c07904bc104141048c4801e3123040c4c4121a0e0e, 0x662c80e8191c0000600bf1b40005a8b40002d0000001d00f8598b207a2ac1f0270002fc000001a8000580af1bc120560ab08e294240311b8000490aa0002a8000001b0150530a51ac000520a300028c000001741e03c03b),
  (0x1553c1e5540041555412937d0424e4c12422c07108f41e4230041090812a691048c87428321e0a8c8841c3222078c890127e5f07, 0xa230c290361f8000588c700031c000001da000658ca000328000001e8168620c30b227c2d03f1e4000610c1000304000001ca000630c51a0174510770de284380421d61845e89f116334370601d40005e0bb1a606859893),
  (0x1595812947507251d81e947e0490cb41e43310410d0c12a79204894542a2518070948c1c2525049a1341c6861071a1a012553b07, 0x36c000001e0074698b20743481301c20a000700df2121a46c0d720e0006b0d5000354000001f40006d0d9236220680cf234290670cd1462d85207100038400000218118698d208a3202302c00037c000001fc148648c8),
  (0x110bc1e443204aa24c10a894049a5381c6962079a55010696904898503826150e898641e261a04098681e563c07159401e564104, 0x1544004907e240000750e9226000768ec20837c000df24a160740e70ae2d82c03d246000688e6000398000001f22445d09011c2e05c8772662f0718e2262000660e11c23d4660bb22e18c6f0dd0c435c3184722a0006e0db),
  (0x86c3c381b0f0f86c40281b100e06c442a1b120795cf41c57510795d08105757049fd801c7f77071fdfc1244290a110a82a442e07, 0x2ba3907c8f82b8570af0902b62205c88e11c2b45c87713e2b4500742b43d87b8f525e1e87a0f30f22d83d05925a000790f10003c40000026c140780ef09e2d828033000410000002061c0680a10e82384404b2421fc758cd),
  (0xa01a010808004960f81e5843041616012331e0a8cc881c3330070cccc12a98a072a62c1ea994049a93c1c6a63079a954106a6a04, 0x29c0007710a000428000002982148490829400083906000418000002a8280819022a6308809001823d46108b0004600000023c098780d20883bc168252560008290427e1ac7f0fd0d42d83585127a0007e0fb0003ec00000),
  (0x256301c9595048d08c1c3431078d094103434049ad401c6b64079ad58106b6b0484c2c2e130c0a04c302c130d0aa01841c807807, 0xaa2d82b03a0004a8000002d63588d1191aa3d46b0a32d20007f918000460000002b02048b916100388408622ac0008a9140004500000039e448891113982dc8810e396734e710f394498868b62a01948610b0c82d832845),
  (0xd4941e3526049b1441c6c65079b15c106c6c04a05881c817907a05a410818104964e428593a0a964fc1c5940079651012957607, 0x2305047f8e12f2000989302de25c9792e12c3d44b8792da0009692c0004b0000002ce1f0929240f63883e0572cc00091922000488000002762208188e13e4085006f2c226c9090018e3d45889a2c00009011f2c81588f11d),
  (0xa098c1c827a07a09a810828204914a82a452f07115041c454504a59dc1c968d07a59fc109696048d47438351e0e0d47c2a352407, 0x2fe2289f93e1123d44506a2fa0009e93c0004f00000030e2dc9d93a30c3709c9381b64c86e0aa000544000002ee1b49b1350d83883684f2ec0008e1340004d0000002242e47c8b815a2b47208e0e82384404b2f63a899932),
  (0x119081e4633041191812977807a5e00109797049b5481e6d58041b5b41227141489c543827151489c582a271a0709c6c1eaa8b07, 0x1e2504790c132c0009b9510005440000031620ca814f314000a714d000534000003062a4a614b302000a5149000524000002523e47c89033a46ca294415a444890b8338280721433364c4a114132a564a0130310198a4147),
  (0xa61e41c988f07a620410989804aae301eab95049b930286e4d0a9b94c1c6e54079b9641283640720dec1e836b0420e0c12463007, 0x2b4264b38f51303d44c87b33e000b3165000594000002841f4b2163330000a31622a82809d90213e4385b874328300b09381cc504688bf326000b015f322274ac1571383d44e880320000ab1550005540000032e3c8a9952),
  (0x120cc1e483504ab2341eac9604968e82a5a4007169541c5a5a04a11941c847c07a11b01084840491cc41c47430791cd010474704, 0x2a25649b918372000bc9782b4254bb8f535e000bb17536e338ba17336c3f0b91711f65047e0c70005e0000003442d4b796e1684c85a896342000b696c0005b00000035441cb596a20c504838d5350000b49680005a000000),
  (0x8d8941c3634070d8d812ad8e07ab65c125b410796d14105b5b04a15981e856d042161412997a07266401e9982042666412483207, 0x3b05a4c718d2d0634b4918000664000002f629cc593237e000c518938c454c318538a000b81840006100000036832cc1982366000c0980000600000002f62c0bf97e15e4c858089362000be97c0005f000000374480bd97a),
  (0x8dc981e3727040dc9c1e5c42071715c1e5c46041717012865f0a219802a866707a19b8129a7b07a6a0c109a9a048d8783a361f0a, 0x3ca5e4cd99a3c6000c61993326acc61783764b4cb959258564968f13aa000cb1950006540000030e2dcaa10e16c4986709f336380ca141386000c999231c318c8941382000c818f00063c000003b4550ae8ad3b22dc8d90e),
  (0x8a05c2a281b079750c1c5d58079751c105d5d049bd342a6f54071bda41c6f6f04a6df01e9b840426e6c12ae8f07aba6012371d14, 0x3982dc9410e3ea6b0d69ab3b0528d51a9292634a51063c2000d41a700069c000003be38cd31a537648cd2159244564918e600069c00000336368d11413a4000d09a00006800000031c2f8ad1413a0000cf99e35c44894911),
  (0x70403e1c110a07044381c1307178e83a5e440797920127055079c16810707004a71f41e9c85042727012af99048a05450281515, 0x11100038cde126000000000ad0000000015924c2b4aa0ad3ca580dd19a3d8000dc9b83b04f4db18d3d4000d19b50006d40000035a3b4da1593ba000d99b20006c8000003b6000d89b03f0674d71273ee7dce7911),
  (0x1c9c81287600a21e1c12b19b04924a83a492b0a924cc1c49460712524127156079c56c10717104a761812b09a048703c3e1c100e, 0x3dcdb926000000000003e4000e91d100061cce9c9000338aa126000658e41ab00000000151000000000003ca558e319a3e6000e29c4000710000003d0000e19c23cc000e09c00006f8df1bd0004a0890ad),
  (0xace74104b2a1492cd41c4b360792cdc12735d041cdcc12886f042222012b29c04928d01c4a4707928d8104a4a049c95c1e725c04, 0xf41e7000000000ad0006e4f29e400000000199000000f19e2000000f09e000000000000000000e99de00000000000000000ee9dc0006a0ec1d700000000168000000e39d6000000000000005b4dd9ab000000ea9d4),
  (0x4382c110a080441c1412033a0e80cec2a03760a80dc4100304038e07850381e1d8e09c1c3828071d1343a745e04a25c010898904, 0x180000000000c00000000004000000006dced1f600038cc3926000434ef926000000f99f100000000000000768df1f00000000012700078cf79ee000000001d10000000010e000000f61eb000000f51e900000000000),
  (0xce8a811100c04ca878118a7604c785413150f045d580130f0b04c2c20115f4d04c2014114c3a044e4a811291e044745411140f04, 0x83408a0000008c0000000082c079ff00007000000000824069fe00081c059fd00006400000000814049fc000810039fb00004c0000000080c029fa0000400000000003800000000030000000000280000000002000000),
  (0x46448132218044fcbc11090605c6044112e2204c443011211804e7e2c110c0907e2dd81376600445c4413604d04d34e8119e8b04, 0x218000000008782da180001f8000000002b511a1300087020a1400018000000000864172100001240000000085c16a0f00012d0b20a0008541320c0008480ea080000d0000000008440d2060008380a20200009400000),
  (0x510cc11261b04651fc13251a04da150113225045f9a013544004c6848130d090759d5013402f044906811120d0754d00132f2204, 0x47c000000004c000000000410000000008c0662270008b868a280003a40000000037c000000008a858a240008a44f2210008c847a1f0002fc00000000898492200002ec000000002d912a1d000268000000008883721b),
  (0x619bc13362704520d8135a45045b96813271b04eaa54134533044d49c11594504e55fc13130d07ccc9411a9950446c4c1f7f6804, 0x70800000000918c623d00066400000000904b823a000648000000008f8a02350008f0a32360008ec9ba340005e00000000057c000000008e48e23100091086a2f0008dc7fa2d0004a8000000005651c22c0008cc7722b),
  (0x3034904c0e1c133828046cc0c114b3804e1dbc134936046761c131c13075792411281c07dbd6811372804, 0xf9a49000000f9249000000f6a480000000000000000000000000000e9a45000000e3a4300075000000000000dda42000758000000007d12524000091cd1a3f00074400000)
]

private def coverRow34 : List (ℕ × ℕ) := [
  (0x8e4a4103939048a4741029290487450101d1d04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x1e0000680c0000300000001a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x8402c10100b070a8a8128c760407878101515049d9801076760403c3c120b070702c201e604c041818010080505930e4104c4c04, 0x480000481702e054048060000380000003a0000c81800003000000000028000000320000a01300004c000000000200000002c0140280402e04803803028000088100000400000002a0540b0040220000780e00003800000),
  (0x1dddc123b2a040ecec12170e0705c3c1e1710048ac78102b2b0418584121f150407c7c104d4d048583c101616040e8e812100a07, 0x700000006a000088220000880000005c0241081503407c05808066000120230600000781e00007800000000060000000540000681b00006c0000000004c000000500000581a000068000000000400000004201c0b012),
  (0x1e1e012211407084541e2117048f0ac103c3c04830201c0c080898934106262048b07c102c2c04938e8104e4e048805810202004, 0xc40000008202c1701f0360b40680a08e0001983208a0001802f0000bc000000940801081f092124258120860000c82b0000ac0000007c000150290000a4000000780000a026000098000000700001402700009c00000),
  (0x9e588107979048f4b0103d3d0498d3810636304a39dc12110a0a8442c1c110b0a044301e2d20040b4b4124f3b0413d3c12786104, 0xc200021842000108000000ac0001f03d0000f4000000a80001e03b0000ec000000a400012836096084108120b60901702d05a0e4170150b4120160230a20001c0370000dc0000009e0001a8340000d00000009a0000e831),
  (0x9e98c107a7a04944f4105151048f8b4103e3e049913c10646404a3de012180f0706060122e1d070b8781e2e2104940f010505004, 0xec0002a05300014c000000de0002b055000154000000c600028850000140000000cc0002784e000138000000ce0002684c0da0a020840000118000000b20342082d03c1000780c0ba000238460be0002284400011000000),
  (0x1494812190e0a0643c2a1910078644410191107a41e4122215070887c1c22220499540106565048fca41c3f2a078fcb812090505, 0x188000000e80b8258390801242081f1040cc2d8481020001f85a0b41c01f8320f60003086010a0a82c8580521201501b000170000000f40002f85e000178000000d403c2c8400441600880e0f00002e85c14e0e81d039),
  (0x1f1f01253390714ce81e533f048bc781c2f2b070bcbc1223160788c6010232304a45e81266510419998127b64041edec12523e04, 0x1e4000001100443505804c1a40a0101220003c0771420c03506905e1a41801e0001dc000001380e03686c1340002b86b0001ac0000011e0003b07511c0003786e0001b8000000fe00033065000194000000fa00031862),
  (0xc0b01e3022040c0c01224140a090542a241707090601e241904a49ec1267520419d9c12120b0a0482c2e120c07048302a7c6504, 0x7a1c01f02916a0003408300020c000001301043a0490901cc2c82d16611c410700d62542b846164000408801440003f87e13c0003e87c0001f00000015e16c3a07315c2b85803915a1c4390700e0224390481260003d079),
  (0x8c48c103131049f99c107e7e04a4df0120d08080342422684c071a1341e685304900a81c403b0710100127d66041f5f412301f07, 0x1900004d0990002640000017a0004f09d000274000001700004989222a2304608b22444c8a08914a0504406905621c0c813156000488901760d4440870682101a822000240000001520004708d0002340000016e0f842884),
  (0x1fd841e7f6804a51f412543a07151381c545404904ac1c413c07904bc10414104868383a1a0f0a0683c3a1a1107068481e312007, 0x622900e818198000558aa18c000548a81a60f0528a40762801e0260002a8000001a0114508a008826c2282f19c0004309f00027c000001601d03a0391ae1b44c09711222c460491ac2044b0951a82b04a0801941444e09b),
  (0x954ec1c554f079550010555504a55f810957f04908b01c423d07908c0104242048c87428321e0a8c8841c3222078c890127f6007, 0x1d613c5d8ba09c2d8278341d2000518b90002e4000001b00005e8bc1962a8000aa1c41585b8b60aa2542b03d1c00005a8b40002d00000018a1644c0730d225c350401b6174598951063083405c1b4000590b118006452887),
  (0x159401e5641041595812967607259dc1e967f0490cb41e43310410d0c1225150a894601c2523070949412694d071a5881c696904, 0xbc3242f844202000670cd000334000001bc074600a406c2fc1281c1da000660cb1f218c650c91ee000640c700031c00000214208628c4212268618c21322b04d06b000350000001ea10c600bf0842e82182b00032c00000),
  (0x202001244290a110a82a442e07110bc1e443204898503826150e898641e261a04098681e6a4e071a98c1e6a54041a9a812563c07, 0x3b0000001e41a8628970e02244104821a1e06d8c213e3bc430772180006d0d91ce2305808b1122b85787323a2c86b0d5236000608d41a838c608b1222150698d20a633c2a03b21e0005f0d10003440000020617c680cf),
  (0x86c3c381b0f0f86c40281b100e06c442a1b12079ad3c1c6b64079ad54106b6b0495cf41c57510795d0810575704a01841c807807, 0x28a35c738e6288510a308b286208578891122985787312a2984b070284390728e3252198758ea0ca2b03304e24e000748e80003a0000002321bc710e10dc2b03785522e000700df00037c000002401346f0dd0982b026831),
  (0x1b1b012130b0b84c3028130c0b04c342a583e079610c10585804a05881c817907a05a4108181048cc782a3322070ccc01c333304, 0x400000003623fc7f8fe35c2b47e8fb35a6bcd80fc3584487d0ac25a1f47c8f82560007b8f60003d80000026e1847a8f40c02b03084226a0006e0f30003cc00000276258790f12742d4780ef1683bc5a88300041c00000),
  (0x209e81e826a0420a081259390a164e82a593f07165001e5944048d08c1c3431078d09410343404a5ddc1e6c50071b1941e6c5604, 0xea3543b0532960008790e0004380000024a2087908912a3c44b069292244868ef17238c518902900008610b2a03208490818e38c6409929c0007710700041c000002801488310527e1e8819020f23543d05e27a00080900),
  (0x914bc1c4541071151412987807a620012351d0e0d47838351f0a8d4901c3525078d498126d51071b5981e6d57041b5b412826307, 0x2d43389192219a4706709f0004e0000002b619c9011f2b40008211e1fe2bc738ae1e23986b8890e0224410482c63688e91c20e4bc770d42c20008d91a2a82388c91811a38c4706e2a40008b916000458000002981d888910),
  (0xa65e41e99810489c505227150e09c545227160a89c681c271b079b9481e6e58041b9b81283640720dec1e836b0420e0c12452a0a, 0x2da1ec9b9362d80009a93428c39c7388b3024289993214c3f87f8ae3002586b9312fe46c9812f2f05049711a2ce2789692c2ca0009592a0004a8000002be1fc949280fc38c3f8652ba00093926000498000002d62b492924),
  (0x11d1c129a7a07a6a08126f4c0a1bd342a6f53071bd501e6f5904a11941c847c07a11b010848404918c01c464207918cc10464604, 0x534000002f823ca60e32f6000a594a276258928f112a3ec568702ee2aca49221a24bc5f0aa2ec000a41472e824c9f93e12438c498792e40009e93c0004f0000002f43809d1391be4bc700b42f2000909380004e000000),
  (0x920c81c483307920d4129b7b07a6e0c125a3a0a969001c5a55071696812856607215f41e856d04216141247310711d0c1e473404, 0x33a430b196227050490907336000b0960324288af95e322000ae95c33230cac9583303a4ab9561d04bc748b9000580000003082a4aa1531504705488d306000a9151000544000003183dca814f1ec4bc7b8c7314000a714d),
  (0xa1dbc129c7c07a721012361e0e8d87c2a3625070d8d01c36360496d041c5b560796d14105b5b04a199c1e866e0421a181248290e, 0x348000bb1752e02e0ba173344000b91713764eca28a63742b4850fb372538b816f29a5bca71070005f400000350404b5169200504808cd34e000aa9680005a00000032a2f4b3966328000b29640005900000028a35c7f8e6),
  (0x1c1a81c707004a75f41e9d85048dc74523726078dc9c10372707971081c5c570797118105c5c04a1d802887610aa1da01c876907, 0x21c504878d1000624000002fe318c212f364000c19823203fca30fe38a584bf97e386000b717d2fa634b716036c45cbd14122c5048b8df36a000bc9780005e0000002d62b49d8fb1584486189534a330bb92f1e65046e0cb),
  (0x1c5ac1e715a041c5c4129e7e07a7a18109e87048a054502815158a05c2a281b079750c1c5d58079751c105d5d049c1342a705407, 0x24c5bc938e8390000c29960006580000031e360ca941378000ca1933465d4001753ae604c81133ac758d88fe35c2b48a0fb3aa638c798d3824acc618b2545bc958f6380000c51890006240000037c358c418733c43cc3141),
  (0x9c9581e725b041c9c8129f7f07a7e1c121c0f0f87040381c100f87044281c110e0704c1c5e3a0e979101c5e45079792012715507, 0x38a4f4d417e3a2000d39a60006980000033c3b4d294138c000d21a3000684d09a00004507f8a6000000000fe000358cf912000000000a6000000001412242989d8a638a520ce99c2d0634aa938394000cd99a37249ccc197),
  (0xa25c010898904928d01c4a4707928d8104a4a049cd5c1e735c041cdcc1288610a2222012492a0e924ac2a493307125181c494904, 0xd99bd00000000000000628dc9b80000000014d000000d49b70000000000039a548db18d3b2000da9b40006d0000003b4394cc9120006d0000003b85acc09ab3b630c9d9123aa5e4d518d2f0634bc9380006dc00000),
  (0xa81dc2a381e140e078763827070e0a01c754d0e9d578128a710422a28104b2a1492cd41c4b360792cdc127458079d17410747404, 0x3e8df1120006ecd09ce0000000011300070ce69cc000000001b4000000000fb000000e51c9000000e41c700000000000000000000a600066ce29c40000000017d000000e19c2000594e098d000000e01bf00000000000),
  (0x4e4a811291e044745411140f044382c110a080441c141203460780d241203730400c100e5f3a0e97cec285f5f04a2dc8108b8b04, 0x38000000000300000000002800000000020000000000180000000000c00000000004000000006d4ea9cc000000e91d8000000ec9d800000000000000664dd9d3000358b591200000000000000000e89d000000000000),
  (0xddd8411171104d8534134d3a04ce8a811100c04ca878118c7704c785413150f045d984130f0b04c2c2011604d04c2014114c3a04, 0x7d40e9ec0000c8000000007d00c9e90007c80a1e60007c4089e400008c000000007bc079e3000070000000007b4069e20007ac059e1000060000000007a8049e00007a0039df00004c0000000079c029de00004000000),
  (0x5a15013402f044906811120d0754d00132f220446448132218044fcbc11090605c6044112e2204c443011211804430241f8d7704, 0x2a800000000820432010002c4000000002b1039ff00024000000000810341fd000200000000008002b9fa0001dc00000000299031f60007f81f9f8000170000000007ec161f300011800000000120fc9ee0007dc129f0),
  (0x5651413978004c4c341f33250446c4c1f806904510cc11261b0465a0013251a04da550113225045fda413544004c6848130d0907, 0x51c00000000864822120008907d2110008607720f0005050d20e0008546e20d00042c00000000468000000003b00000000084c60a0a0008405f2090003640000000032c0000000082c51a050008304a20300085045202),
  (0xe21c01349360467e20131c13075792411281c07dc1681137280461dc013362704520d8135a45045bd6813271b04d14cc11352704, 0x8acd9a250008b0d4a230006d000000000000cf2220006dc000000007511522000089cc2a1f0006d00000000068c00000000898b721d00066800000000884aaa1b0005d4000000008789721700087090a1600058000000),
  (0x35f4904e8220133828045d57c114b3804, 0xe9229000000e7a29000000e5a280000000000000000000000)
]

private def coverRow35 : List (ℕ × ℕ) := [
  (0x8e4a4103939048a4741029290487450101d1d04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x1e0000680c0000300000001a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0xe8e812100a078402c10100b070a8a8101e1e0405454100f0f049dd84120b070702c201c0805059853010616104930e4104c4c04, 0x400000004001c0b0120460000481702e05404806000038000000000300000000002800000000020000000320000a01302c0140280402e0480380302a0540b00402800008810000040000000220000780e00003800000),
  (0x139381220160408080123b2a040ecec12170e0705c3c1e1710048ac78102b2b0418988121f150407c7c104d4d048583c10161604, 0x900000006a0001302500009400000066000088210000840000005802410015034078058080620001182205c0000781d00007400000000060000000520000681b00006c0000000004c0000004c0000581a00006800000),
  (0xb4b4124f3b0413d3c12796204884501c2115078845c123c2b040f0f0120c08070302022634d0418d8c122c1f040b0b0124e3a04, 0xd000000096000198320000c8000000920000e02f07c02c1601e0360ac0680a088000188300840001702d0000b40000008e07c1001e08c118240120800000c82700009c00000076000148280000a00000006e0000a024),
  (0x6060122e1d070b8781e2e2104940f0105050049e98c123d2c040f4f412644e041919012110a0a8442c1c110b0a044301e2d2004, 0x10c000000a80341f02b03a0f40780c0b6000220430b200021041000104000000ae0002003f0a20001d83a0000e80000009e0001b8360000d800000090080100120ac08c1602b0560e0160150aa1141502209a0001a834),
  (0x887c1c22220499940106666048fca41c3f2a078fcb8120905059ed9012513d0414544123e2d040f8f812654f041959412180f07, 0x501141481b000168000000e40002c858000160000000c603c2a03d04214c0880e0e00002d85a1340e41c8380d20002784e0ca00028850000140000000ba0002684c000130000000be0002584a000128000000d00981f03d),
  (0x88c60102323048bc781c2f2b070bcbc1267510419d9c127c6504948f8105252048643828190f0a864401e191104064441e221507, 0x11c000290660001980000012a0b83186205a1881701d0001bc0000010000032864000190000000ea0002f85e0e80002e85c000170000000dc0b02403807a1181f01e0f00c42b0450ee0001e0550aa1a81e0300f60a42a053),
  (0x890502824150a8905c1c24180789064126852041a1a012120b0a0482c2e120c07048302a7d660494ce41c533a0794cfc12231607, 0x1180f83704608a1b42a02b1401103c06a0cc2242904313e0003b8761240003a0730001cc000001481583706d14628c528381441ac3606a0d42043604510e000390710fc044318530481880a01010c0003806f1200d434067),
  (0xc4c4127f68041fda4120d08080342422694c071a5341e695304900a81c403b071010012301f070c0b01e3022040c0c0127e6704, 0x2340000015a00049091138214000851fc210420831f63f07e8811300503f06204e1f40c81313a000430851580cc3f07d0641e819821000214000001520ec3d87a0741a81d82814e000308790001e4000001360004007f),
  (0x201881e806904950e81c544e071515012412b07104f01e412f0410504121a0e0e8683c281a0f0e868441c1a12078c4801e312304, 0x5e25c0e0181760004e89c1840dc4c09706c2501b8240002700000017e1084a89408223c2102d17a0003e09300024c0000014a1b83703818c1a04608b10220c4204618a1dc45089186284440761721344808f16e0004708d),
  (0x1a98c1c6a6a04954ec1c554f079550010555504908b01c423d07908c0104242048c87428321e0a8c8841c3222078c89012806107, 0x7e2ac200270002e8000001a812c560ab0942a0258321a40004b0aa0002a8000001a0144548a80a02242883a19c000538a60002980000016a1504606d0c422c3183d19216c500890f22c83085a1900004f89e1600644c07d),
  (0x9ad381c6b64079ad50106b6b04958f01c565007959041056560490cb41e43310410d0c1225150a894601c25230709494126a4d07, 0x1ee13c610c109c2f8278361ea000570c0000300000001d21645f8be0b02e02c8411ce0005e8bc0002f0000001ca1745c8b81c60005b8b60002d8000001e61e05a8b41e4238598b211a2844706600030c000001c2100580af),
  (0x1b1b012573d0715d441e57420415d5c12816207910a428442a0a910b81c442f07910c81226140e098543a2619078986810261a07, 0x34400000204194680cf0c828432850200000670cd00033400000206124660cb1bc18c5a88b0d42043c0451f41c0648b212636c3e06f1f2000640c71b22105288310228c5206d20e27c628c420a000588c31863545889e),
  (0x1616012826307a09a812331e0a8cc881c3330070cccc121b0f0e06c3c3e1b100a06c40381b110a86c481e6c4f071b1941e6c5504, 0x3880000023815c708e0236000650df2402286f0dd23e29c6e0db14c36c538790003c0000002583186c8d82564ac968832541e05208110228c5206d1123ac4506a2523586b8d522017c6a0d30bc2842f84a21c000690d1),
  (0x165001e5944048d08c1c3431078d0941034340484c2c2e130c0a04c302c130d0a9b5401c6d66079b558106d6d04960f81e584304, 0x1544244b08524c0007c8f82662dc790f116c3545b88d2620006d0f00003c0000003143bc778ee30e288768eb30c620c48ec30a3ec750a12481c8748e80e239039058244000738e6000398000002281d0728e4224000718e2),
  (0x1151412351d0e0d47838351f0a8d4901c3525078d498126e51071b99c1e6e57041b9b812836407a0dac1259390a164e82a593f07, 0x474000001de2906c8a31ba360630810d42043c045284320839061e04586d0c32800008290426e200811010fe3544006426a000800ff0003fc0000025e1a47b8f625c0007a8f42181e06f0811123744506224e2187d0db),
  (0x918cc1046460489c505227150e09c545227160a89c681c271b079bd481e6f58041bdbc12846507a11b012452a0a914bc1c454107, 0x2aa0008411d0004740000025a3646c8832b83cc8d1191323b8778a32b6228631182b44148b9162b04a08a90428c2488a113288000891110004440000027c1d48810f27a0008710d2942808610b2922f4851091784185e893),
  (0x1696812866707a19b81247310711d0c1e47340411d1c12704c0a1c1342a7053071c1501e705904a15981e856d04918c01c464207, 0x4fc000002bc26c9b9362ba0009a9342ce38c999321c4458718b62ca000989300004c000000278228860dd1123ac5006a2a6274939091804e45709c2a40009312529821c92123296000911212ae3388f91e19a458670a6),
  (0xd8d01c36360496d041c5b560796d14105b5b04a1da01e876f0421dc01248290e920c81c483307920d4125a3a0a969001c5a5507, 0x260538988f00005600000030039ca49481cc4a0738bc2fc0009c14700051c000002da2b4a31452d8000a21432a249400125258318778d82ea3e4a114123a4a0840f02e6000a013f2e22cc9e13b2e03489d1391a2458690aa),
  (0x8dc74523726078dc9c10372707971081c5c570797118105c5c04a21842888620aa21a41c886a07a21c012361e0e8d87c2a362507, 0x2d63bc968ee33a500ad159336000a69582b05a0a693f31e400ab9561fe4a0800cd31c000aa954000550000002942809e0eb1424ec598892f82eca99391be4a0650ba2f6000a9151328480a8099326280798eb3244c4a794e),
  (0x9c9541c726c079c968107272048a054502815158a05c2a281b079750c1c5d58079751c105d5d049c5342a7154071c5ac1c717104, 0x324438b816f21a538870d133e000af96e0005b80000035c570b58fc35a6b4c50ee30e2807e8eb3585a4b5168332448b3966222538890e2330000b29640005900000032c314b19622ec3d4b09601e84a07a8c000059000000),
  (0x125181c4949049cd581c736d079cd6c107373048703c3e1c100e070403e1c110a07044381c1307178e83a5e4407179141e5e4804, 0x2a85a0aa91d0006400000033a488c017f242564910e6350000bf17d0005f4000000005e4bc9780003f477899000000000ee000314bb8fb00000000099000000001281f626490099344498ba97428e5a09c11d342000b9972),
  (0x9d57410757504a29ac1e8a7104928d01c4a4707928d8104a4a049d15c1e745c041d1d01289620aa25a81e492a0e924ac2a493307, 0x36c000cc19700065c0000034a4b8bb16836c000c5995370594c91912c8644b293036e000c09900006400000034a4d4c7968362000c718d0006340000035e35cb88fb33a46cc6159368528ae1843662cc900fb358554c1982),
  (0x17d7c128c73048e07850381e1d8e09c1c3828071d9343a7659071d9681e765e04a2dc8104b2a1492cd41c4b360792cdc12755807, 0xd41a7000650bc9a6000000000fc00066cd29a40000000018d000000000eb000548d11910000000013f000000d09a0000000cf99e000000000990005ccce99c00000000158000000cd99a358510cc968),
  (0x4a478111d15044503c110e0b04428201107050480d1c1e034a0480dd410030403981181e60490418180128d740497ce83a5f3b0a, 0x300000000002800000000020000000000180000000000c0000000000400000000660dc1ab000000db9b5000000db1b500000000000000638d61a4000000d49b200000000000000000d89b00005c4ca1aa000314a50fb),
  (0xde18811171104d8934134d3a04ce8a811100c04ca878131e1504c543c130f0b045dd88130b0804c201411614d04530e811392a04, 0x7400e1c80000c00000000073c0c9c50007340a1c2000730089c00000880000000072c079bf000724069be00071c059bd000718049bc00006000000000710039bb00070c029ba00004c000000000400000000003800000),
  (0xc34241d695404d00bc11241a04448341d534004cbc8811191204c8860113f2f0442418171811044b88813110c0448460110c0907, 0x7b4411dc000270000000007883e1db00027800000000284f09d900021400000000778309d70001d800000000768291d40001bc00000000264f01d10007601e1d200016800000000754151ce00010c00000000114e99ca),
  (0xc9c6c134533044d49c11594504c4c341f33250446c4c1f816a04510cc11261b04c9468136a54044c89411806a04d5100131a1204, 0x7d88a9f00007d0841ef0004fc00000000494000000007f0751eb0007c46d1e90004a0f91e80007b8651e70003e000000000410000000007b0589e40007a8571e300031c000000002e8000000007944b1df000798441dd),
  (0xd7d24133828045d97c114b3804e25c413493604c704c1d5e49044a0701f715a044dca011887104cd89c11483604d691411705a04, 0xd4a01000000d1a00000000000000000000000000080cc59fd000810c09fb000000bb1fa000640000000006ad011f80007fcaf9f7000634000000005e8000000007f8a69f50005c8000000007e49c1f300054400000)
]

private def coverRow36 : List (ℕ × ℕ) := [
  (0x8e4a4103939048a4741029290487450101d1d04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x1e0000680c0000300000001a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x8583c101616040e8e812100a078402c10100b070a8a8101e1e0405454100f0f0482c1c1c0b08070201416624c04930e4104c4c04, 0x4800005819000064000000000400000003c01c0b01404200004818030054048060000380000000003000000000028000000000200000002c014028040300500380302a0540b004026000088100220000780e00003800000),
  (0x8b07c102c2c04938e8104e4e0488058102020048eca8103b3b0485c381c170f0785c40122b1e040acac121f150407c7c104d4d04, 0x70000138260000980000006800009822000088000000640001202300008c000000600000881f00007c000000540240f0150320700580805c000108200580000781b00006c0000004e0000681a0000680000000004800000),
  (0x8442c1c110b0a044301e654e048b480102d2d0493cec104f4f04884501c2115078845c120c080703020223c2b040f0f012644d04, 0xa0084150290520d41501509e104140200920001a033090000190310000c40000008c0001802f0000bc0000007602c1501c0340a40680a0800001702d0860740f01c0841082201407c0001602b0000ac000000780000b825),
  (0x8fcb812513d0414544123e2d040f8f812180f070606012664f048b8741c2e1e078b88412503c0414140123d2c040f4f412110a0a, 0xce0002a0530ba0002584a000128000000ac0002404700011c000000c00901d83a0000fc000000ae0002304509c0341d8290360e80780c0a80002003f0a40001f03d0000f4000000960001c0370000dc000000880780f014),
  (0xbcbc12685104948f8105252048643828190f0a864401e191104064441e2215070887c1c22220482414166750048fca41c3f2a07, 0x198000000e80002e85c0d40002b055000154000000ca0a8220350741081d81c0e00b8280410de0001c84f09e1841c82d0da09c2704d04c1041381a00014c000001180d81b0350d0000290510b603c2703a03e1340880e),
  (0x90601e2419049a548106953048482c28120b0b848301c120c0a88c581e23180408c8c1253390714ce81e533f048bc781c2f2b07, 0xbc1f02603f1200003786e100000350690f21980006612a140328641282504b035126188318610c21d4318411080c83005f1040002605e000178000000e60442d84d044168098100f40003386610e0b02d85a0561681601b),
  (0xc4c4120d080803424226a4c071a9341e6a5304900a81c403b071010012301f070c0b01e3022040c0c01224140a090542a241707, 0x204000001d21e03c0771cc39c7407511404c3985a04a1c80b81211c0003d07913a0c03987205e1b01801f0001e4000001340e03686c06e1841c0261300002c86b0001ac000000fe0ec328420821902702912210038061),
  (0xc8881e322404950e81c544e071515012412b07104f01e412f0410504121a0e0e8683c281a0f0e868441c1a12078c4801e312304, 0xd62882c85316c0004808f1600d0450890662181a0220002340000015a0f84388607a20c1f02b156000388850002140000012c194328351681803f87e0ea1dc3c0421661bc3e87c1622483d86e1521204208314e00041081),
  (0x894542a2518070948c1c2525049ad341e553b071553c1e5540041555412422c07108f41e4230041090812321d0a0c8782a322107, 0x1b81b4528a41b6208518a21022484105e0002c4000001940f05009f17e1184e89c08a2642302f17a0004409b00026c0000017612c4d0990941f0258371720004c09700025c0000014a1383f8640b41f82d83a16e1504887c),
  (0x110bc1e443204898503826150e898641e261a04098681e6c4e079b15012563c07159401e5641041595812432d0790cc410434304, 0x10a318388661c00005b0b51881e04b0770ea2504a8641da240598b21d6000508b11623005088f1bc124580af1ba0004f0ae1a4148568ac0a22a02903d1a0000558aa0002a80000019c158548a8198000538a600029800000),
  (0xcccc121b0f0e06c3c3e1b100a06c40381b110a86c481e6d4f079b55412573d0715d441e57420415d5c1244290a110a82a442e07, 0x364000002182d0620c321642c868772141c04a8750ea2504a8640f83503e861212304610c01e815c5f8be1e60005e8bc1ca1745d8ba0b82882e84a1c60005c8b80002e00000019216c5287e0c21d4368411c219c5b8a2),
  (0x8d08c1c3431078d0941034340484c2c2e130c0a04c302c130d0a9b9401e6e5604960f81e5843041616012331e0a8cc881c333007, 0x22229c6d8da14c3005388121e000628d9000364000002b23606c0d72ac24c6b0d42aa55cac0d52a8398698922081a0690d1206000680cf1f01a8670cd1ec000660cb00032c000002041f4648c8202260638c612e3184c06b),
  (0x914bc1c4541071151412351d0e0d47838351f0a8d4901c3525078d498126f51079bd5c1259390a164e82a593f07165001e594404, 0x2422ac780ef1543b0558850003fc000001b02546209419030c5a0750c21d4368412382d8768ec1b23e8628b1234000758ea2261d0728e4224000718e21e41b4648750f83203e85a20e1e8708c61363bc4407920c000700df),
  (0x1c5501e715904918c01c464207918cc1046460489c505227150e09c545227160a89c681c271b079c1481e7058041c16412452a0a, 0x15c4544f08d2500008310525a2e4809001703e85c897256000770ff0003fc0000021a310620772643707f0fd11635c6c0942621f45a0fc2603ac7d8fa25c4207c8ea23c2007c0f723a0007b0f520a37c000df244244790f1),
  (0x920a438482a0e920c81c483307920d4125a3a0a969001c5a5507169681247310711d0c1e47340411d1c12714c0a1c5342a715307, 0x2182d06c0c31a822c6e07528e3808e11b1fe420770d928a0008d11928628c8c1172842f48b1151783e85e89b00046400000276330889101963e8660a62720008790e000438000002301f4790c80f835048861252238838ef),
  (0x8dc981e3727040dc9c1e5c42071715c1e5c46041717012361e0e8d87c2a3625070d8d01c36360496d041c5b560796d14105b5b04, 0x2d64689812f2d20009192e25c4f0919192ba38c9692c1c4420718b82b60009592a0004a8000002c44089308b2c22446e0d42c043c9292421c490878d90004b80000029e3409092019e420680aa29a0008a11f00047c00000),
  (0x179141e5e48049cd541e735a048a054502815158a05c2a281b079750c1c5d58079751c105d5d049c9342a7254078dc7450371e14, 0x23e4f08a0ff2de000a29442da3cca11412d8000999402fa4c89f8e72f85f0ac8d72ac244740d42f64f49f13c2ce3d89d93a1ea4907b0cb2cc0009c9380004e0000002c82cc9b9362c63749a93427e360868d711639c8608b),
  (0x924a83a492b0a924cc1c49460712524127456079d16c121c0f0f87040381c100f87044281c110e0704c1c5e3a0e178ec2a5e4407, 0x3024889915330028c810e62f64aca91512544f0958ff000578000002d640ca794e2ea000a694c00052ca594a0003a06c08b000000000d70002cca48e60000000008b000000001081cc22c8108b0f8350488612e0418a3946),
  (0x1dd343a7759071dd681e775e0412ca8524b350712cd81e4b37049d9601e765d04928d01c4a4707928d8104a4a049d55c1e755c04, 0x1cc54c910d430a4a0b815f2805a89991930e000b796e2a639c9908b312514b596a2bc5c8a812e310000b49682f6474b393c304000b316530a4e4b015f27057c9c90e308000a815e000578000002e6448ae95c2fc000ad95a),
  (0xd241e034b049851c1e614a041858412604607981241060600497ce83a5f3b0a97d141c5f5f048e07850381e1d8e09c1c382807, 0x15e000000c4186000598c297a000000c21830000000000000056cbd972000000bb17f0000000000000050cb11790002cc910e6000534bc17700000000000000588a5974000000000e70005a4b99720000000015e),
  (0xc785413150f04c3c2c130b0804c201411624d04530e811392a044a478111d15044503c110e0b04428201107050400ce852034807, 0x6640698f0006600598e00065c0498d0006580398c0006500298b0000480000000004000000000038000000000300000000002800000000020000000000180000000000c00000000004000000000000008b0005bcc497a),
  (0xcbc8811191204c8860110906054fcbc131811044b88813110c0448460110c090745c4413634d04d34e8133a2a0444030132a1e04, 0x6b42c9a60001b8000000006a4261a300022cd79a00001980000000069c1c9a100014c000000006901419e0000fc00000000104d119a0000b40000000067c0b99500067409992000670089910000800000000066c07990),
  (0xc4c341f33250446c4c1d4433044986c13251a04dad5011322504d5100131a1204c34241d6a5404d00bc11241a04448341d534004, 0x724699b90006f8629b7000420df9b600037c000000003a8000000006e8509b30006e04f1b20002d4000000006d0441ae0006d43d9ac0006ec3b1ab000234000000006c4389aa00023c00000000248d81a80001e400000),
  (0x5dd7c114b3804d24d8131c13075792411281c07dc96811372804cd89c11483604d691411715a04c9c6c134533044d49c11594504, 0x5fc000000005fc0000000073ca81c8000000a41c7000578000000005e8e71c500072c999c400057800000000728919c2000510000000007188a1c000049c0000000070c7c9bd000704771bc0004640000000041400000),
  (0x1030104d7d2413382804, 0xbb1cd000000b89cc)
]

private def coverRow37 : List (ℕ × ℕ) := [
  (0x8e4a4103939048a4741029290487450101d1d04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x1e0000680c0000300000001a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x87c54101f1f048583c101616040e8e812100a078402c10100b070a8a8101e1e0405454100f0f0482c1c1c0b080702014164c3904, 0x4800006818000060000000440000581700005c000000000400000003801c0a81303e0000481602c050048060000380000000003000000000028000000000200000002a0140280402c04c038030280500a8040220000780e),
  (0x830201c0c08088f0ac103c3c048b07c102c2c04938e81220160408080123b2a040ecec12170e0705c3c1e1710048ac78102b2b04, 0x7e06c0e01a07c0f820013072000148280000a0000000640001202300008c000000600000902005e000110210000840000005a0000881d0000740000004e0240e01402e068058080560000f81e0520000781900006400000),
  (0x8b8741c2e1e078b88412503c048f4b0103d3d04844282a110b070442c28110c078b480102d2d0493cec12211407084541e211704, 0x8e0341b8260320d80780c0980001d83a0900001c838088000190310000c4000000800700e01309407c1382604c0cc138140920f41281e0840001782e0000b8000000780001682c06e02c1381a0300980680a0760001582a),
  (0x643c2a191007864441019110782414162215070887c1c2222048fca41c3f2a078fcb812513d048603c1c1818048f8b4103e3e04, 0x6c0f81b81a0ce0ac2503d0cc0001a84909215c1a82a0fc0d01a0330c2090238460460f41201800012c000000a203c2383603a1180880e0ba0002604b0a4000220430ac0881b8360000e80000009c0002104100010400000),
  (0x8482c28120b0b848301c120c0a88c581e23180408c8c122f1e070bcac1c2f2f0494ce41c533a0794cfc12523e04148fc12190e0a, 0x10a1282d85a108210430331061602c8570ae1a02c83d0ec0bc2b0550e800022854000150000000f20a42885005014014819000170000000c804428846040140090100da0002e85c0bc0002704d0b812c0004b0b609c20033),
  (0x8c48c1031310483420200d0908900a81c403b071010012301f070c0b01e3022040c0c01224140a090542a241707090601e241904, 0x1280003a0730001cc000001961ac3586a1903246506811a0b4320630581801681d0001b0000001140c83086006215c190231100002785f00017c000000e40dc2d83e07a168238261020ec338570a81bc2283a10000033065),
  (0x8c87428321e0a8c8841c3222078c89012543a07868383a1a0f0a0683c3a1a1107068481e412b07104f01e412f041050412312007, 0x12411c3905a0a01c4288361441304086f0be23c2784b1420004007f1360c03e07b10c16c2d83313e158390710d01a83583e13c1983806f138208370651340e43c8780701d41c828130000310770001dc0000012c1083b075),
  (0x98681e563c079590412432d0790cc410434304894542a2518070948c1c252504954ec1e554004908b01c423d07908c010424204, 0x1382a44707f1701204d09916e0004c09716c1384b0951680004a09300024c00000184184490911821d04808f0e62083a054000270000001500f04688c14e0003d08b14c110450890861bc220311480004408700021c00000),
  (0x6c3c3e1b100a06c40381b110a86c481e573d0795d081244290a110a82a442e07110bc1e443204898503826150e898641e261a04, 0x1ce39c7486a1cc19c428680d02104285a0de2e8380571ca2a8558a918e148530a518c000520a3164144490710ae1a03083d18a1745108f0ee2bc3105c188000508a015a1ac4306a0d02104285a19e2004f09d19a0004709c),
  (0x8d08c1c3431078d0941034340484c2c2e130c0a04c302c130d0a960f81e5843041611012331e0a8cc881c3330070cccc121b0f0e, 0x1da250608c01262a44a0731d6000570bf0002fc000002502f85f0bd24a20c5e0ba248498938bb2463205c8821ac1785b0b51aa0005a0b3186280000a01c01c0590b11be220580af10e2bc4405f0002fc000001d027c568ac),
  (0x9c6c1e452a0a914bc1c4541071151412351d0e0d47838351f0a8d4901c3525078d4981259390a164e82a593f07165001e594404, 0x2083906b8cc1f42046a0d31f2260690d112e3444c0770003740000017c214568841622b04f8680ae1a03083d1ec284678ce17e3605709c1e8000668cc1a8184590680de2c4380501c61b4628af1163443d06c1c4000620c3),
  (0x920d4125a3a0a969001e47310711d0c1e47340411d1c12463007119081e463304119181227141489c543827151489c582a271a07, 0x22a0007a0f3226240790f122429c780ef2182d0768ec1663605a093214000758ea0003a8000002062906f8de14636052087202000680dd000374000001d22b45686a2103086e0db0fa2f45f08420e1c04f8da20c3346c8d8),
  (0x8dc981e3727040dc9c1e5c42079711812361e0e8d87c2a3625070d8d01c36360496d041e5b4504920a438482a0e920c81c483307, 0x26a3d0831052660007d9042084347d8f3254318819022520008090025e3807f8fe25c204610ba25a3ac7e8fc1d43f0758bf0004100000023a2dc7c8f8238000770f71d027c5f0ac1741f46106822e3107b0f51ba390680bf),
  (0x7044381c1307178e8385e3b0a979101c5e450797920122815140a0545628170a8a06c1e5d43079751c105d48048dc7450371e14, 0x7d000000000e41901f47007d0de2e84085726e3888b9161ee434770dd26c0008a91428642088910284508940bd24a204730ba2824388790d2623548610b260000851092283cc000f32222f8748bd0fa3247407d),
  (0x92cd41c4b360792cdc124a34071291c1e4a36041292812492a0e924ac2a493307125181c4949048703c3e1c100e070403e1c110a, 0x29a4549a9342564e48f104298000999322944289692c2124b0850ea2920008f12b0004ac0000028e3e88412228c2407012128a4049011f200434808dd0004ac0000000046c8d91a0003285f07d000000000bd0002788c8c8),
  (0x989201c6249079892c126147079852810614b04981181e60490497ce83a5f3b0a97d141e381e140e078763827070e0a01c4b2a14, 0x4d8a69400000000012b000000a614b0004c0a5140000000a4948000000001320004a4a29390000009e14400044c9793f0002787d0c80004709f13d0004bc8d93b000000000c90004cc9d1390000000012b2443248407d),
  (0xc2c2013080504530e811392a044a478111d15044503c110e0b04428201107050480ca852032c0a80cd81c034a0700c100c623a14, 0x574039540005700295300004000000000038000000000300000000002800000000020000000000180000000000c000000000040000000051ca1951000278928c8000524a814f0000000012b000000000000000000007d),
  (0x42418172218044fcbc131811044b88813110c0448460110c090745c44134d3a04ce8a811100c04ca878131e1504c543c130f0b04, 0x1f4ba9660005bc22969000170000000005b41a96700012c000000005a8129650000e8000000000f4b41610000a8000000005900915a00058c0895900007800000000588079580005800695700057c0595600057804955),
  (0xc4c341f33250446c4c1d4433044986c13251a044c89413544004c6848130d0907d00bc11241a04448341f2f220454d0011191204, 0x6305c97d0006085717c000390c197b00030c00000000330000000005f847178000280000000005e43d1740005e8371720005fc349710005dc311700001fc00000000208bb16e0005cc2796b0001b00000000019400000),
  (0x5880c135f4904ce0a0114b3804d24d8131c13075792411281c074dca013362704520d8135a4504c9c6c134533044d49c11594504, 0x9e18f0000009c18e000510000000006448f18b0000008c18a0004ac00000000500c81880004ac000000006347d986000450000000006247718400061c6b981000614681800003cc0000000038400000),
  (0x3033804, 0xa7192)
]

private def coverRow38 : List (ℕ × ℕ) := [
  (0x2014163929048a4741029290487450101d1d04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x240480980401e0000680c01a0000580a000028000000160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x85c40122b1e040acac121f150407c7c12160f040585812100a078402c10100b070a8a8101e1e0405454100f0f0482c1c1c0b0807, 0x500000e81c04c0000781700005c00000042000068160000580000003e000058150000540000003401c0981103a0000481402804804806000038000000000300000000002800000000020000000260140280402804403803),
  (0x8f4b0122d20040b4b412211407084541e211704830201c0c08088f0ac122c1f040b0b01220160408080123b2a0485c381c170f07, 0x780001682c0760001582a0000a80000006402c1201802c08c0680a06a000140270700640d01806e0dc1c8110660001302505a00010820000080000000560000f81e000078000000520000801b0480240d01202a06005808),
  (0x887c1c2222048fca41c3f2a078fcb812180f0706060123e2d040f8b8122e1d070b8781e2e2104844282a110b070442c28110c07, 0x400d8108160001000000008e03c1f8310360f80800e0a40002084009407c190310000d0000000880001d83a0800d00003407e0341902302e0c40780c0820001a8340720680d011086074120230460b8120120840d81101c),
  (0x482c2e120c07048302a23160788c60102323048bc781c2f2b070bcbc12190e0a0643c2a19100786444101911078241416221507, 0xee1dc3c82e0ec1342704c098170270360d00ac250490cc0001e848000120000000d60982384604a11813017000144000000a00901c82e0620dc190180b60a0218360b400018042084130180270da0bc1782e0b00841f83e),
  (0x8c4801e3123040c4c4120d08080342422402a078c07c1c302c078c08810303004890502824150a8905c1c2418078906412120b0a, 0x1060ec34067102000330650001940000015617c2f85e1502a45505c0f40a42a8540e80b42c057058130168200e400022856000158000000c80c82803706c13c1f8230e00d42d84c0901841e8340de0002d0590f010c2804f),
  (0x948c1c252504908b01e4230048c87428321e0a8c8841c3222078c890121a0e0e8683c281a0f0e868441c1a1207904ac1e412f04, 0xca1d4330480002180000011c0f03a07311a000390710fe0fc3204f08c18c23831118104380610ac1f0228401160003786e0f21402802e112128320630b81782f8371101683106110c1d43005910a0cc3586a10800029869),
  (0xcccc1226140e098543a2619078986810261a07910a428442a0a910b81c442f07910c812432d0790cc410433204894542a251807, 0x2840000012617c3c85e0b81dc3c04f15e1bc4408715a0003d88610c23c3d86e13011c3f8630981702a83614e1484607c0d22542985114c0004588a13411041882132000408801141b80006e1481603f87e1461983e87c),
  (0x84c3028130c0b04c342a3423070d0c41e3425040d0d0121b0f0e06c3c3e1b100a06c40381b110a86c481e331e0a8cc881c333007, 0x1e01d84f09c1de3c47909d1dc2a04d875190204518a210023c4086518c0004a0a100028400000186224498921843086205e18216c3c05c0b81dc3c04f0c22703104c1802404888f17c1884c09717a1c84b0950e225439056),
  (0x918cc1227141489c543827151489c582a271a0709c6c1e452a0a914bc1e351d0e0d47838351f0a8d4901c3525078d49812130b0b, 0x1a8000580bb18824c4985e1b42905d0b90d827c500771b2188448b81b02b45b8b61ac2fc5a8ac19c1c05a0b319a210590b11401e04987712e2484485c0981702c03619822c578ae1422d84a086194000568ac1e62805009f),
  (0x8dc9c103727078d8783a361f0a8d8941c3634070d8d81248290e120a83a483207120cc1e48350491cc41e47340411cd412463007, 0x1f4000678d61ac374678c91f02f8698d21ee1c05209c1ec318688d018a340630a100035800000186224500921381b05205c1c8298660cb1762fc580a11c6000650c91b8264640c71b6000630c51922b0000ac1aa2345e8bc),
  (0x924a83a492b0a924cc1e1c0f0f87040381c100f87044281c110e0704c1e2815140a0545628170a8a06c1e371d140dc7852372607, 0x20e3386d0ed20c1f45f0ec20a350758ea0003a0740e70002a85006c0000000009f000220730a80000000006c000000000bf208368708e020640c7989f1e01c06089c2043786f8dd1c22806209f0d82a46186c1f83286c0d7),
  (0x930b02a4c3607130e012381d1d8e07850381e1d8e0802a3827070e0a01c4b2a1492cd41c4b360792cdc124a3407928d8104a3704, 0x220780a80004208790e0000000010a1e63847089f22a3e07410020039c740a92281f46c8a82263e87f8fea224047e8f41da2a46d06c21838c7e0fb1e83f8748d62160007d0f921236c7b0f5210000748f41f2358000d6),
  (0xc3c2c130b0804c201411392a044a478111d15044503c110e0b04428201107050480ca474032a1d80cdc1e03380400ce01e4c2a14, 0x484049190004800391800047c02917000038000000000300000000002800000000020000000000180000000000c00000000004000000003a0798e7000000000a900042c89912000000869110000000010a00041c82110),
  (0xcbc881119120442418172218044fcbc131811044b88813110c0448460110c090745c44133a2a0444030132a1e04c785413150f04, 0x4d42292d000164000000001b09b1280004c81e92b000144000000004b818129000100000000004b0111270000d0000000000d89512400009c000000004980811d000070000000004940791c00048c0691b0004880591a),
  (0x520d813271b04d14cc11352704c4c341d1b1307ccc9411261b04510cc13251a044c894131a1204c34241f402f044906811120d07, 0x388000000005185a94100051058140000324000000005284d93d0002fca193b0005084a13c0002b000000000294000000004f83d939000228000000004e8301340004fc2e9330004e0299310001b8000000001d49b930),
  (0x1030104d30e01338280452ce013493604c704c1d281c074dca013362704, 0x8694f0005407e94c000428000000005387494900000072948000404a69470003d00000000052c67945)
]

private def coverRow39 : List (ℕ × ℕ) := [
  (0x82c1c1c0b08070201416291d0487450101d1d04850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x220140280402403c038030200400880401a0000580a0160000480800002000000012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x880581020200485c381c170f0785c40122b1e0487c54101f1f048583c10161604840281e100b040402c1c1e1e0405454100f0f04, 0x4c0000e01b00006c000000420240c010026058058080480000d0190440000701503c00006814000050000000380000581300004c0000003001c0880f0340000481202404004806000030000000000280000000002000000),
  (0x6060122e1d070b8781e2e2104844282a110b070442c28110c078b480102d2104830201c0c0808884501c2115078845c122c1f04, 0xb40000006c0341602002a0ac0700c0700001702d0660600c00f074068108200400a0108100720c00f81905e0001302505a08c0002306405c0c0160620c41980f05802c108160280800680a05c0001202304e0000f01d),
  (0x848301c120c0a88c581e23180408c8c122f1e078241416190e0a0643c2a1910078644410191107888541c221f070888812180f07, 0xc610c22042084134220300b20982003f0ae0001a03e0000f8000000b40881e83c0b80a41482808c084198280560c4160160980901d03009600015039072108150230920781b03503a0c00f0140000dc000000800701602b),
  (0x868441c1a12078c4801e3123040c490120d0808034242224140a090542a241707090601e2419048c07c1e3022048482c28120b0b, 0xe012c298520dc1882884a0da0bc2c8580d80002b8560ba1280004a1201402804f11a2384784d0aa0b0230310601141b0200be0b82604207c1481a02d0bc0002584a0c209c248480c00001d8470ca0e8230450c819033028),
  (0x98543a2619078986810261a07894542a2518070948c1c2525048c87428321e0a8c8841c3222078c890121a0e0e8683c281a0f0e, 0x9a190328451181783806f1140003386e0dc1e83385d1041243586a10215c348680ac1882b83e0001b8000000d60d82a8450781501e82b0e80e02f85208e1a01d8370e60002f05d0cc118230280e21002a85409a13c28031),
  (0x84c2c2e130c0a04c302c130d0a8d08c1e3425040d098121b0f0e06c3c3e1b100a06c40381b110a86c481e331e0a8cc881e26140e, 0x1782204408717218c430841702e85d88516e234418621401b04088013e0003a87f1121b80006e13a1c43f07d1382704f04f1361303284d09a190328450a4210298421341ec3e07a13014c3c87812e1803b8760fc1403304f),
  (0x8d8783a361f0a8d8941c36270489c505227150e09c545227160a89c681c271b078d47438351e0e0d47c2a3524070d4941e352604, 0x17e260540a717c17c4108417a27c530a5152284000a113c1f83f04f15a2084b0950b621c4406415814c3889415622849892152264488891101943f0640f01f43884d084134248301461cc4608b0fe2483a86e14400045089),
  (0x8703c3e1c100e070403e1c110a07044381c13078a054502815158a05c2828180a8a06c1e371d140dc78523726078dc9c10372707, 0x2d85b0b500023c4405b000000000870001c05a08d0000000005b000000000991962b4590b11943286608719217c4d8840c4234348521902bc580ae1642204f0870b62384e85b184288558aa182000520a91522b8520a1),
  (0x4382c110a080441c1412031e1d80ca838032a1400c787a03210a80ca01c0338048e07476381e140e0787638200a8e09c1c382807, 0x180000000000c00000000004000000003406a8d40002e4568b80000000005b000000000b50001c05c88d000348698d1000000000cd1782c8590871a02fc5b0c618c2d45b08e19e1a45608d19c304628c419a31c618c0),
  (0xc6044112e2204c4430110c0907484601117110444030132a1e04c785413150f04c3c2c130b0804c201411291e044745411140f04, 0x3b0150e70000dc000000003a80f8e50000c0740e30000b40000000008c0000000006400000000390070dc000388068db000384058da000380048d900037c038d8000378028d7000030000000000280000000002000000),
  (0xc9c6c11352704c4c341d1b1307ccc9411261b04c946811322504c6848130d09074906811120d07cbc88110906054644813221804, 0x400488fc0002840000000040c418fa0002647f0f80003f43a8f7000224000000003e4338f50001c8000000003d8288f10003ec270f0000174000000001887a0ee0003c81d8eb00016c798e6000128000000003bc1a0e9),
  (0x40c041f382804c704c1d281c074dca013362704, 0x10800041c619050000005990200031c8310100030000000000410520ff)
]

private def coverRow40 : List (ℕ × ℕ) := [
  (0x5454100f0f0482c1c1c0b080702014161d1404850381014140483828100e0e048281c100a0707028281207040401c1c10040404, 0x28000000000200000001e014028040200340380301c0380780401600004808012000038060000180000000e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x830201c0c0808884501c2115078845c122016040805c12170e0705c3c1e17100487c5412160f040585812100a078402c10100b07, 0x540500a8130520a41580d04602c0e8130240700600a04e0000f81e0400000c81803c0580001603a0240a80e02204c0580803e0000b81603400006012032000058110000440000002a01c0780d02e0000481002003804806),
  (0x88c581e23180408c64120905058643828190f0a864401e191104064441e2215078603c1c181804844282a110b070442c28110c07, 0x8608019832084000160310760bc0002f09409412824070074158240440a41181307a07c180280780001082f05e0d01081e0740681702d06606411822000098000000560540a80d06005c0e81c0380900e80e05e0a00d816),
  (0x868383a1a0f0a0683c3a1a1107068481e0d0808034242224140a090542a241707090601e2419048482c28120b0b848301c120c0a, 0xa40e01c0240b60cc2404707c100208290b40f0230450b01382203b0de104208400d81b43703e09008c1c0290500dc1701c09a09c1e834062114160260980001e03b0a20c01c0370a01402902409e0d41b0340680f81b028),
  (0x4c302c130d0a86c3c381b0f0f86c40281b100e06c442a1b1207898503826150e898641e261a04098681e25150a894601c251a04, 0x116234470651141b03184e0f416c3005f0f21e43d8400f00f42883e07c1402883708a190230340ee1742f05c0c01042904007c140288370d61302d0590d4000298580b01702984b0c40e82b8560c21082a8540b012c0004b),
  (0x87044281c110e0704c1e2815140a0545628170a0a0602a281b0789c505227150e09c545227160a89c681c271b0784c2c2e130c0a, 0x1684388600000000049000000000761281fc4208312624c4a8671241343c06409c1b02a845122204410800f6180300400fe1883a87409219c340500fc10c2d8730fa1a8390710f81d83806911e1a03406711813c33064),
  (0x4503c110e0b04428201107050480c785203151500c7856031f0e00c7c5203180a00c9c1e03280400c100e1c0f0f87040381c100f, 0x20000000000180000000000c000000000040000000026c4489a0002704e099000000000880002303f88b000000000490001844c06c0000000007c0000004b89600000000000000224448880001e03404900000000067),
  (0x448341d0906054644813221804c604413110c04430241d21180445c4411100c04c785413150f04c3c2c130b0804c2014111d1504, 0x1385b8b10001245b0ac0000ec000000002cc160ae0002c0108ab0002bc0d8aa0000a0568a90000980000000007800000000058000000002a0060a200029c058a1000298048a00002940389f0002900289e00002800000),
  (0x3031c07c704c1d281c07c9c6c13130d0746c4c1d261b04c9468131a1204c34241d241a04, 0x4b8c5000000428c2000240620c1000300380be00030c318bc0001d85f8ba0001a4000000002ec298b80002e4220b50002f41f8b400012c00000)
]

private def coverRow41 : List (ℕ × ℕ) := [
  (0x840281e100b040402c1c0f0f0482c1c1c0b08070201416140e0483828100e0e048281c100a0707028281207040401c1c10040404, 0x2401c0680b0280000480e01c030048060000200000001a0140280401c02c03803018030068040120000380600e0000280300000c0000000a000010010020040100000000400000004000000000000000000000000000000),
  (0x864401e191104064441e180f070604412110a0a8442c1c110b0a044301e0c08070302022170e0705c3c1e1710048583c10161004, 0x5e0681282005c0000d82404809c0d81904c0540e81c048064000190460480900b04a0500c01702e0780c00c0480800b013044044090100420841180b0300240900c01e040050080340000a01302a0000500f0260380000e),
  (0x6c442a1b1207868383a1a0f0a0683c3a1a1107068481e0d08080342422120b0a0482c2e120c07048302a0905058643828190f0a, 0x6a1241b0270a61102284307e0ac1581e0840981c0370600c8198210820b81b0350800ec1a02d0a20cc1983209c13c2803007c0941582a07a0f41f81e0780a01482704e0c01482007407c0f81e0560601181e0380840e810),
  (0x80c7010031c078703c3e1c100e070403e1c110a07044381c130784c2c2e130c0a04c302c130d0a86c3c381b0f0f86c40281b100e, 0x32063000000004630d41702e05b0d01502683909e16c3104c0cc1042d05909c0e42d0398c61482c0520c41342684c0be0f0258490bc1803084a0ba1382403b0ac108238460aa1542b8320a80bc1f0300600f41f02a),
  (0xc3c2c130b0804c201411140f044382c110a080441c141203150f80c585003161580c5c3803171400c603a03190a00c682a031b07, 0x1d00486f0001cc0386e0001c80286d000020000000000180000000000c00000000004000000001ac350690001a02e0670000000005b00017c3405e000000000390000000004e00014c3304e000000000430001902c065),
  (0xc704c1f130d0746c4c1f1a1204c34241d120d074241815191204c604413110c04430241d1711044403013150f04, 0x2282c088000224240850001484388400020c1a0800002181887f0000ec4107d0000e4408790000b4000000001f00d8780001ec0b0770000803d0760000640000000004c000000001d405070)
]

private def coverRow42 : List (ℕ × ℕ) := [
  (0x830201c0c0808840281e100b040402c1c0f0b0482c1c1c0b080702014160e0a048281c100a0707028281207040401c1c10040404, 0x320380780d0300600d00901e01c058090220000400c018028040060180180000601601402804018024038030140280580400e0000280300a000010010020040100000000400000004000000000000000000000000000000),
  (0xc4c2a130b0b84c3028130c0b04c342a0d08080342422120b0a0482c2e120c07048302a090505844282a110b070442c28110c07, 0x3807a0cc198320740a81882f0720ec1e0300700d01702906e098130250680d41b023058070108200560ac168150540780f81d03a08c0f8170500580b01503403c078090380440a0130260540a00a03605c09010),
  (0xc4430110c090744030130f0b04c2c20130805044382c110a080441c141203100f00c404203110e00c443e03120a00c483a031307, 0x1540905200005c2a051000040000000001400404c00013c0384b0001380284a0000180000000000c000000000040000000011c2404600000000032000108228430000000004400010021041000000000340000fc2003e),
  (0xc4c341f0d0907448341d090605, 0x1741705b000170120580000a42d05600009c2c853)
]

private def coverRow43 : List (ℕ × ℕ) := [
  (0xc3032030d0a00c342e0d08080342422090505830201c0c080882c1c1c0b080702014160a07040281c1e07040401c1c10040404, 0x250000801101f0000000002103c0600c0170360700e81503403c0780e0240300680b022044098070120140280401401c030030100200480400a0000100100200401000004000000000000000000000000000000),
  (0xc34241d090605430241f0b0804c2014110a080441c1412030c0b, 0xcc0b0310000641902e0000401782d0000b0030290000ac0282800000c000000000040000000009013023)
]

private def coverRow44 : List (ℕ × ℕ) := [
  (0x1090605c20141107050480c2420030909824141408050581c1010040404, 0x2c0b81500005002012000004000000000380800d0000000000f0180240480800c018038030040000000000000000000)
]

private def coverRow45 : List (ℕ × ℕ) := [
  (0xc0c1814030606, 0x280400000000004)
]

private def coverRows : ℕ → List (ℕ × ℕ)
  | 0 => coverRow0
  | 1 => coverRow1
  | 2 => coverRow2
  | 3 => coverRow3
  | 4 => coverRow4
  | 5 => coverRow5
  | 6 => coverRow6
  | 7 => coverRow7
  | 8 => coverRow8
  | 9 => coverRow9
  | 10 => coverRow10
  | 11 => coverRow11
  | 12 => coverRow12
  | 13 => coverRow13
  | 14 => coverRow14
  | 15 => coverRow15
  | 16 => coverRow16
  | 17 => coverRow17
  | 18 => coverRow18
  | 19 => coverRow19
  | 20 => coverRow20
  | 21 => coverRow21
  | 22 => coverRow22
  | 23 => coverRow23
  | 24 => coverRow24
  | 25 => coverRow25
  | 26 => coverRow26
  | 27 => coverRow27
  | 28 => coverRow28
  | 29 => coverRow29
  | 30 => coverRow30
  | 31 => coverRow31
  | 32 => coverRow32
  | 33 => coverRow33
  | 34 => coverRow34
  | 35 => coverRow35
  | 36 => coverRow36
  | 37 => coverRow37
  | 38 => coverRow38
  | 39 => coverRow39
  | 40 => coverRow40
  | 41 => coverRow41
  | 42 => coverRow42
  | 43 => coverRow43
  | 44 => coverRow44
  | 45 => coverRow45
  | _ => []

private def rootReferences : ℕ → ℕ
  | 0 => 0x1d404181409c020a0a06b08050401a04028281741c141002c0e0808004040404
  | 1 => 0x4b08050401004028280f41c14100140e0808000040404
  | 2 => 0x5f08050401004028281441c14100140e0808000040404
  | 3 => 0x7708050401004028281a41c14100140e0808000040404
  | 4 => 0x3140c1814104060a0a09308050401004028282141c14100140e0808000040404
  | 5 => 0x3a4241814124120a0a0b708050401004028282a41c14100140e0808000040404
  | 6 => 0x424241814124120a0a0d308050401004028283141c14100140e0808000040404
  | 7 => 0x4c424181412c120a0a0ff08050401404028283b41c14100140e0808000040404
  | 8 => 0x5b424181412c120a0a13b08050401404028284a41c14100140e0808000040404
  | 9 => 0x6e4241814144120a0a17f08050401404028285b41c14100140e0808000040404
  | 10 => 0x7c4241814154120a0a1b708050401404028286941c14100140e0808000040404
  | 11 => 0x8d4241814154120a0a1fb08050401404028287a41c14100140e0808000040404
  | 12 => 0xa24241814174120a0a24b08050401404028288e41c14100140e0808000040404
  | 13 => 0xb4424181417c120a0a29308050401804028289f41c14100140e0808000040404
  | 14 => 0xca424181418c120a0a2eb0805040180402828b541c14100140e0808000040404
  | 15 => 0xe4424181419c120a0a34f0805040180402828ce41c14100140e0808000040404
  | 16 => 0x10242418141d4120a0a3bf0805040180402828ea41c14100140e0808000040404
  | 17 => 0x12342418141e4120a0a44308050401804028290b41c14100140e0808000040404
  | 18 => 0x142424181420c120a0a4b708050401804028292841c14100140e0808000040404
  | 19 => 0x1634241814224120a0a53b08050401c04028294841c14100140e0808000040404
  | 20 => 0x1894241814234120a0a5cf08050401c04028296d41c14100140e0808000040404
  | 21 => 0x1ad4241814244120a0a65f08050401c04028299141c14100140e0808000040404
  | 22 => 0x1ca424181425c120a0a6cf08050401c0402829ad41c14100140e0808000040404
  | 23 => 0x1e9424181428c120a0a74708050401c0402829cb41c14100140e0808000040404
  | 24 => 0x2034241814294120a0a7af0805040200402829e441c14100140e0808000040404
  | 25 => 0x21742418142b4120a0a7fb0805040200402829f741c14100140e0808000040404
  | 26 => 0x22842418142d4120a0a83f080504020040282a0841c14100140e0808000040404
  | 27 => 0x2334241814304120a0a85f080504020040282a1041c14100140e0808000040404
  | 28 => 0x2364241814334120a0a867080504020040282a1241c14100140e0808000040404
  | 29 => 0x235424181433c120a0a863080504020040282a1141c14100140e0808000040404
  | 30 => 0x2334241814344120a0a85f080504024040282a0f41c14100140e0808000040404
  | 31 => 0x229424181434c120a0a83b080504024040282a0641c14100140e0808000040404
  | 32 => 0x21a424181433c120a0a8070805040240402829f941c14100140e0808000040404
  | 33 => 0x1fc4241814324120a0a7970805040240402829dd41c14100140e0808000040404
  | 34 => 0x1d64241814304120a0a7070805040240402829b941c14100140e0808000040404
  | 35 => 0x1a542418142c4120a0a64f08050402804028298a41c14100140e0808000040404
  | 36 => 0x16c424181429c120a0a56f08050402604028295241c14100140e0808000040404
  | 37 => 0x12f424181425c120a0a47b08050402204028291641c14100140e0808000040404
  | 38 => 0xed424181420c120a0a37708050401e0402828d641c14100140e0808000040404
  | 39 => 0xb242418141cc120a0a28f08050401a04028289d41c14100140e0808000040404
  | 40 => 0x7e4241814164120a0a1c708050401604028286c41c14100140e0808000040404
  | 41 => 0x574241814114120a0a13708050401204028284941c14100140e0808000040404
  | 42 => 0x3042418140a4120a0a0ab08050400e04028282741c14100140e0808000040404
  | 43 => 0x164241814054120a0a04f08050400a04028281141c14100140e0808000040404
  | 44 => 0x8424181401c120a0a01f08050400404028280641c141000c0e0808000040404
  | 45 => 0xe060c0a000030606
  | _ => 0

private def rootCheck (h : ℕ) : ℕ → Bool :=
  testReferences inclusionRows h (coverRows h) 7 (rootReferences h)

section

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions1 (b : ℕ) (hb : b < (inclusionRows 1).length) :
    checkInclusion inclusionRows 0 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions2 (b : ℕ) (hb : b < (inclusionRows 2).length) :
    checkInclusion inclusionRows 1 b = true := by
  change b < 2 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions3 (b : ℕ) (hb : b < (inclusionRows 3).length) :
    checkInclusion inclusionRows 2 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions4 (b : ℕ) (hb : b < (inclusionRows 4).length) :
    checkInclusion inclusionRows 3 b = true := by
  change b < 3 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions5 (b : ℕ) (hb : b < (inclusionRows 5).length) :
    checkInclusion inclusionRows 4 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions6 (b : ℕ) (hb : b < (inclusionRows 6).length) :
    checkInclusion inclusionRows 5 b = true := by
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions7 (b : ℕ) (hb : b < (inclusionRows 7).length) :
    checkInclusion inclusionRows 6 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions8 (b : ℕ) (hb : b < (inclusionRows 8).length) :
    checkInclusion inclusionRows 7 b = true := by
  change b < 6 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions9 (b : ℕ) (hb : b < (inclusionRows 9).length) :
    checkInclusion inclusionRows 8 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions10 (b : ℕ) (hb : b < (inclusionRows 10).length) :
    checkInclusion inclusionRows 9 b = true := by
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions11 (b : ℕ) (hb : b < (inclusionRows 11).length) :
    checkInclusion inclusionRows 10 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions12 (b : ℕ) (hb : b < (inclusionRows 12).length) :
    checkInclusion inclusionRows 11 b = true := by
  change b < 10 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions13 (b : ℕ) (hb : b < (inclusionRows 13).length) :
    checkInclusion inclusionRows 12 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions14 (b : ℕ) (hb : b < (inclusionRows 14).length) :
    checkInclusion inclusionRows 13 b = true := by
  change b < 12 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions15 (b : ℕ) (hb : b < (inclusionRows 15).length) :
    checkInclusion inclusionRows 14 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions16 (b : ℕ) (hb : b < (inclusionRows 16).length) :
    checkInclusion inclusionRows 15 b = true := by
  change b < 15 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions17 (b : ℕ) (hb : b < (inclusionRows 17).length) :
    checkInclusion inclusionRows 16 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions18 (b : ℕ) (hb : b < (inclusionRows 18).length) :
    checkInclusion inclusionRows 17 b = true := by
  change b < 19 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions19 (b : ℕ) (hb : b < (inclusionRows 19).length) :
    checkInclusion inclusionRows 18 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions20 (b : ℕ) (hb : b < (inclusionRows 20).length) :
    checkInclusion inclusionRows 19 b = true := by
  change b < 22 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions21 (b : ℕ) (hb : b < (inclusionRows 21).length) :
    checkInclusion inclusionRows 20 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions22 (b : ℕ) (hb : b < (inclusionRows 22).length) :
    checkInclusion inclusionRows 21 b = true := by
  change b < 26 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions23 (b : ℕ) (hb : b < (inclusionRows 23).length) :
    checkInclusion inclusionRows 22 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions24 (b : ℕ) (hb : b < (inclusionRows 24).length) :
    checkInclusion inclusionRows 23 b = true := by
  change b < 29 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions25 (b : ℕ) (hb : b < (inclusionRows 25).length) :
    checkInclusion inclusionRows 24 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions26 (b : ℕ) (hb : b < (inclusionRows 26).length) :
    checkInclusion inclusionRows 25 b = true := by
  change b < 29 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions27 (b : ℕ) (hb : b < (inclusionRows 27).length) :
    checkInclusion inclusionRows 26 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions28 (b : ℕ) (hb : b < (inclusionRows 28).length) :
    checkInclusion inclusionRows 27 b = true := by
  change b < 28 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions29 (b : ℕ) (hb : b < (inclusionRows 29).length) :
    checkInclusion inclusionRows 28 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions30 (b : ℕ) (hb : b < (inclusionRows 30).length) :
    checkInclusion inclusionRows 29 b = true := by
  change b < 28 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions31 (b : ℕ) (hb : b < (inclusionRows 31).length) :
    checkInclusion inclusionRows 30 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions32 (b : ℕ) (hb : b < (inclusionRows 32).length) :
    checkInclusion inclusionRows 31 b = true := by
  change b < 24 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions33 (b : ℕ) (hb : b < (inclusionRows 33).length) :
    checkInclusion inclusionRows 32 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions34 (b : ℕ) (hb : b < (inclusionRows 34).length) :
    checkInclusion inclusionRows 33 b = true := by
  change b < 21 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions35 (b : ℕ) (hb : b < (inclusionRows 35).length) :
    checkInclusion inclusionRows 34 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions36 (b : ℕ) (hb : b < (inclusionRows 36).length) :
    checkInclusion inclusionRows 35 b = true := by
  change b < 15 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions37 (b : ℕ) (hb : b < (inclusionRows 37).length) :
    checkInclusion inclusionRows 36 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions38 (b : ℕ) (hb : b < (inclusionRows 38).length) :
    checkInclusion inclusionRows 37 b = true := by
  change b < 10 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions39 (b : ℕ) (hb : b < (inclusionRows 39).length) :
    checkInclusion inclusionRows 38 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions40 (b : ℕ) (hb : b < (inclusionRows 40).length) :
    checkInclusion inclusionRows 39 b = true := by
  change b < 6 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions41 (b : ℕ) (hb : b < (inclusionRows 41).length) :
    checkInclusion inclusionRows 40 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions42 (b : ℕ) (hb : b < (inclusionRows 42).length) :
    checkInclusion inclusionRows 41 b = true := by
  change b < 2 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions43 (b : ℕ) (hb : b < (inclusionRows 43).length) :
    checkInclusion inclusionRows 42 b = true := by
  change b < 0 at hb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions44 (b : ℕ) (hb : b < (inclusionRows 44).length) :
    checkInclusion inclusionRows 43 b = true := by
  change b < 2 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inclusions45 (b : ℕ) (hb : b < (inclusionRows 45).length) :
    checkInclusion inclusionRows 44 b = true := by
  change b < 0 at hb
  omega

private theorem allInclusions (h b : ℕ) (hb : b < (inclusionRows (h+1)).length) :
    checkInclusion inclusionRows h b = true := by
  by_cases hn : h < 45
  · revert b
    interval_cases h
    · exact inclusions1
    · exact inclusions2
    · exact inclusions3
    · exact inclusions4
    · exact inclusions5
    · exact inclusions6
    · exact inclusions7
    · exact inclusions8
    · exact inclusions9
    · exact inclusions10
    · exact inclusions11
    · exact inclusions12
    · exact inclusions13
    · exact inclusions14
    · exact inclusions15
    · exact inclusions16
    · exact inclusions17
    · exact inclusions18
    · exact inclusions19
    · exact inclusions20
    · exact inclusions21
    · exact inclusions22
    · exact inclusions23
    · exact inclusions24
    · exact inclusions25
    · exact inclusions26
    · exact inclusions27
    · exact inclusions28
    · exact inclusions29
    · exact inclusions30
    · exact inclusions31
    · exact inclusions32
    · exact inclusions33
    · exact inclusions34
    · exact inclusions35
    · exact inclusions36
    · exact inclusions37
    · exact inclusions38
    · exact inclusions39
    · exact inclusions40
    · exact inclusions41
    · exact inclusions42
    · exact inclusions43
    · exact inclusions44
    · exact inclusions45
  · have E : inclusionRows (h+1) = [] := by
      unfold inclusionRows
      split <;> first | rfl | omega
    simp only [E, List.length_nil, Nat.not_lt_zero] at hb

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks0 (b : ℕ) (hb : b < (coverRows 0).length) :
    checkChunk inclusionRows coverRows 0 b = true := by
  change b < 2 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks1 (b : ℕ) (hb : b < (coverRows 1).length) :
    checkChunk inclusionRows coverRows 1 b = true := by
  change b < 2 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks2 (b : ℕ) (hb : b < (coverRows 2).length) :
    checkChunk inclusionRows coverRows 2 b = true := by
  change b < 2 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks3 (b : ℕ) (hb : b < (coverRows 3).length) :
    checkChunk inclusionRows coverRows 3 b = true := by
  change b < 3 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks4 (b : ℕ) (hb : b < (coverRows 4).length) :
    checkChunk inclusionRows coverRows 4 b = true := by
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks5 (b : ℕ) (hb : b < (coverRows 5).length) :
    checkChunk inclusionRows coverRows 5 b = true := by
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks6 (b : ℕ) (hb : b < (coverRows 6).length) :
    checkChunk inclusionRows coverRows 6 b = true := by
  change b < 5 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks7 (b : ℕ) (hb : b < (coverRows 7).length) :
    checkChunk inclusionRows coverRows 7 b = true := by
  change b < 6 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks8 (b : ℕ) (hb : b < (coverRows 8).length) :
    checkChunk inclusionRows coverRows 8 b = true := by
  change b < 7 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks9 (b : ℕ) (hb : b < (coverRows 9).length) :
    checkChunk inclusionRows coverRows 9 b = true := by
  change b < 8 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks10 (b : ℕ) (hb : b < (coverRows 10).length) :
    checkChunk inclusionRows coverRows 10 b = true := by
  change b < 9 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks11 (b : ℕ) (hb : b < (coverRows 11).length) :
    checkChunk inclusionRows coverRows 11 b = true := by
  change b < 11 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks12 (b : ℕ) (hb : b < (coverRows 12).length) :
    checkChunk inclusionRows coverRows 12 b = true := by
  change b < 12 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks13 (b : ℕ) (hb : b < (coverRows 13).length) :
    checkChunk inclusionRows coverRows 13 b = true := by
  change b < 13 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks14 (b : ℕ) (hb : b < (coverRows 14).length) :
    checkChunk inclusionRows coverRows 14 b = true := by
  change b < 15 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks15 (b : ℕ) (hb : b < (coverRows 15).length) :
    checkChunk inclusionRows coverRows 15 b = true := by
  change b < 17 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks16 (b : ℕ) (hb : b < (coverRows 16).length) :
    checkChunk inclusionRows coverRows 16 b = true := by
  change b < 19 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks17 (b : ℕ) (hb : b < (coverRows 17).length) :
    checkChunk inclusionRows coverRows 17 b = true := by
  change b < 21 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks18 (b : ℕ) (hb : b < (coverRows 18).length) :
    checkChunk inclusionRows coverRows 18 b = true := by
  change b < 23 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks19 (b : ℕ) (hb : b < (coverRows 19).length) :
    checkChunk inclusionRows coverRows 19 b = true := by
  change b < 26 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks20 (b : ℕ) (hb : b < (coverRows 20).length) :
    checkChunk inclusionRows coverRows 20 b = true := by
  change b < 28 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks21 (b : ℕ) (hb : b < (coverRows 21).length) :
    checkChunk inclusionRows coverRows 21 b = true := by
  change b < 30 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks22 (b : ℕ) (hb : b < (coverRows 22).length) :
    checkChunk inclusionRows coverRows 22 b = true := by
  change b < 33 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks23 (b : ℕ) (hb : b < (coverRows 23).length) :
    checkChunk inclusionRows coverRows 23 b = true := by
  change b < 34 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks24 (b : ℕ) (hb : b < (coverRows 24).length) :
    checkChunk inclusionRows coverRows 24 b = true := by
  change b < 36 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks25 (b : ℕ) (hb : b < (coverRows 25).length) :
    checkChunk inclusionRows coverRows 25 b = true := by
  change b < 37 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks26 (b : ℕ) (hb : b < (coverRows 26).length) :
    checkChunk inclusionRows coverRows 26 b = true := by
  change b < 38 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks27 (b : ℕ) (hb : b < (coverRows 27).length) :
    checkChunk inclusionRows coverRows 27 b = true := by
  change b < 39 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks28 (b : ℕ) (hb : b < (coverRows 28).length) :
    checkChunk inclusionRows coverRows 28 b = true := by
  change b < 39 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks29 (b : ℕ) (hb : b < (coverRows 29).length) :
    checkChunk inclusionRows coverRows 29 b = true := by
  change b < 39 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks30 (b : ℕ) (hb : b < (coverRows 30).length) :
    checkChunk inclusionRows coverRows 30 b = true := by
  change b < 39 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks31 (b : ℕ) (hb : b < (coverRows 31).length) :
    checkChunk inclusionRows coverRows 31 b = true := by
  change b < 38 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks32 (b : ℕ) (hb : b < (coverRows 32).length) :
    checkChunk inclusionRows coverRows 32 b = true := by
  change b < 37 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks33 (b : ℕ) (hb : b < (coverRows 33).length) :
    checkChunk inclusionRows coverRows 33 b = true := by
  change b < 35 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks34 (b : ℕ) (hb : b < (coverRows 34).length) :
    checkChunk inclusionRows coverRows 34 b = true := by
  change b < 33 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks35 (b : ℕ) (hb : b < (coverRows 35).length) :
    checkChunk inclusionRows coverRows 35 b = true := by
  change b < 29 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks36 (b : ℕ) (hb : b < (coverRows 36).length) :
    checkChunk inclusionRows coverRows 36 b = true := by
  change b < 26 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks37 (b : ℕ) (hb : b < (coverRows 37).length) :
    checkChunk inclusionRows coverRows 37 b = true := by
  change b < 22 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks38 (b : ℕ) (hb : b < (coverRows 38).length) :
    checkChunk inclusionRows coverRows 38 b = true := by
  change b < 17 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks39 (b : ℕ) (hb : b < (coverRows 39).length) :
    checkChunk inclusionRows coverRows 39 b = true := by
  change b < 13 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks40 (b : ℕ) (hb : b < (coverRows 40).length) :
    checkChunk inclusionRows coverRows 40 b = true := by
  change b < 9 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks41 (b : ℕ) (hb : b < (coverRows 41).length) :
    checkChunk inclusionRows coverRows 41 b = true := by
  change b < 6 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks42 (b : ℕ) (hb : b < (coverRows 42).length) :
    checkChunk inclusionRows coverRows 42 b = true := by
  change b < 4 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks43 (b : ℕ) (hb : b < (coverRows 43).length) :
    checkChunk inclusionRows coverRows 43 b = true := by
  change b < 2 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks44 (b : ℕ) (hb : b < (coverRows 44).length) :
    checkChunk inclusionRows coverRows 44 b = true := by
  change b < 1 at hb
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem chunks45 (b : ℕ) (hb : b < (coverRows 45).length) :
    checkChunk inclusionRows coverRows 45 b = true := by
  change b < 1 at hb
  interval_cases b <;> decide +kernel

private theorem allChunks (h b : ℕ) (hb : b < (coverRows h).length) :
    checkChunk inclusionRows coverRows h b = true := by
  by_cases hn : h < 46
  · revert b
    interval_cases h
    · exact chunks0
    · exact chunks1
    · exact chunks2
    · exact chunks3
    · exact chunks4
    · exact chunks5
    · exact chunks6
    · exact chunks7
    · exact chunks8
    · exact chunks9
    · exact chunks10
    · exact chunks11
    · exact chunks12
    · exact chunks13
    · exact chunks14
    · exact chunks15
    · exact chunks16
    · exact chunks17
    · exact chunks18
    · exact chunks19
    · exact chunks20
    · exact chunks21
    · exact chunks22
    · exact chunks23
    · exact chunks24
    · exact chunks25
    · exact chunks26
    · exact chunks27
    · exact chunks28
    · exact chunks29
    · exact chunks30
    · exact chunks31
    · exact chunks32
    · exact chunks33
    · exact chunks34
    · exact chunks35
    · exact chunks36
    · exact chunks37
    · exact chunks38
    · exact chunks39
    · exact chunks40
    · exact chunks41
    · exact chunks42
    · exact chunks43
    · exact chunks44
    · exact chunks45
  · have E : coverRows h = [] := by
      unfold coverRows
      split <;> first | rfl | omega
    simp only [E, List.length_nil, Nat.not_lt_zero] at hb

private theorem roots0 : checkStep 0 (rootCheck 0) = true := by decide +kernel
private theorem roots1 : checkStep 1 (rootCheck 1) = true := by decide +kernel
private theorem roots2 : checkStep 2 (rootCheck 2) = true := by decide +kernel
private theorem roots3 : checkStep 3 (rootCheck 3) = true := by decide +kernel
private theorem roots4 : checkStep 4 (rootCheck 4) = true := by decide +kernel
private theorem roots5 : checkStep 5 (rootCheck 5) = true := by decide +kernel
private theorem roots6 : checkStep 6 (rootCheck 6) = true := by decide +kernel
private theorem roots7 : checkStep 7 (rootCheck 7) = true := by decide +kernel
private theorem roots8 : checkStep 8 (rootCheck 8) = true := by decide +kernel
private theorem roots9 : checkStep 9 (rootCheck 9) = true := by decide +kernel
private theorem roots10 : checkStep 10 (rootCheck 10) = true := by decide +kernel
private theorem roots11 : checkStep 11 (rootCheck 11) = true := by decide +kernel
private theorem roots12 : checkStep 12 (rootCheck 12) = true := by decide +kernel
private theorem roots13 : checkStep 13 (rootCheck 13) = true := by decide +kernel
private theorem roots14 : checkStep 14 (rootCheck 14) = true := by decide +kernel
private theorem roots15 : checkStep 15 (rootCheck 15) = true := by decide +kernel
private theorem roots16 : checkStep 16 (rootCheck 16) = true := by decide +kernel
private theorem roots17 : checkStep 17 (rootCheck 17) = true := by decide +kernel
private theorem roots18 : checkStep 18 (rootCheck 18) = true := by decide +kernel
private theorem roots19 : checkStep 19 (rootCheck 19) = true := by decide +kernel
private theorem roots20 : checkStep 20 (rootCheck 20) = true := by decide +kernel
private theorem roots21 : checkStep 21 (rootCheck 21) = true := by decide +kernel
private theorem roots22 : checkStep 22 (rootCheck 22) = true := by decide +kernel
private theorem roots23 : checkStep 23 (rootCheck 23) = true := by decide +kernel
private theorem roots24 : checkStep 24 (rootCheck 24) = true := by decide +kernel
private theorem roots25 : checkStep 25 (rootCheck 25) = true := by decide +kernel
private theorem roots26 : checkStep 26 (rootCheck 26) = true := by decide +kernel
private theorem roots27 : checkStep 27 (rootCheck 27) = true := by decide +kernel
private theorem roots28 : checkStep 28 (rootCheck 28) = true := by decide +kernel
private theorem roots29 : checkStep 29 (rootCheck 29) = true := by decide +kernel
private theorem roots30 : checkStep 30 (rootCheck 30) = true := by decide +kernel
private theorem roots31 : checkStep 31 (rootCheck 31) = true := by decide +kernel
private theorem roots32 : checkStep 32 (rootCheck 32) = true := by decide +kernel
private theorem roots33 : checkStep 33 (rootCheck 33) = true := by decide +kernel
private theorem roots34 : checkStep 34 (rootCheck 34) = true := by decide +kernel
private theorem roots35 : checkStep 35 (rootCheck 35) = true := by decide +kernel
private theorem roots36 : checkStep 36 (rootCheck 36) = true := by decide +kernel
private theorem roots37 : checkStep 37 (rootCheck 37) = true := by decide +kernel
private theorem roots38 : checkStep 38 (rootCheck 38) = true := by decide +kernel
private theorem roots39 : checkStep 39 (rootCheck 39) = true := by decide +kernel
private theorem roots40 : checkStep 40 (rootCheck 40) = true := by decide +kernel
private theorem roots41 : checkStep 41 (rootCheck 41) = true := by decide +kernel
private theorem roots42 : checkStep 42 (rootCheck 42) = true := by decide +kernel
private theorem roots43 : checkStep 43 (rootCheck 43) = true := by decide +kernel
private theorem roots44 : checkStep 44 (rootCheck 44) = true := by decide +kernel
private theorem roots45 : checkFinal 45 (rootCheck 45) = true := by decide +kernel

private theorem allSteps (h : ℕ) (hh : h < 45) : checkStep h (rootCheck h) = true := by
  interval_cases h
  · exact roots0
  · exact roots1
  · exact roots2
  · exact roots3
  · exact roots4
  · exact roots5
  · exact roots6
  · exact roots7
  · exact roots8
  · exact roots9
  · exact roots10
  · exact roots11
  · exact roots12
  · exact roots13
  · exact roots14
  · exact roots15
  · exact roots16
  · exact roots17
  · exact roots18
  · exact roots19
  · exact roots20
  · exact roots21
  · exact roots22
  · exact roots23
  · exact roots24
  · exact roots25
  · exact roots26
  · exact roots27
  · exact roots28
  · exact roots29
  · exact roots30
  · exact roots31
  · exact roots32
  · exact roots33
  · exact roots34
  · exact roots35
  · exact roots36
  · exact roots37
  · exact roots38
  · exact roots39
  · exact roots40
  · exact roots41
  · exact roots42
  · exact roots43
  · exact roots44

end

private theorem rootCheck_sound (h k : ℕ) (H : rootCheck h k = true) : DecodedCover h k :=
  testReferences_sound allInclusions (coveredRows inclusionRows coverRows allInclusions allChunks h) k H

private theorem certificates : (∀ i < 45, StepValid i) ∧ FinalValid 45 :=
  ⟨fun h hh => ⟨rootCheck h, rootCheck_sound h, allSteps h hh⟩,
    ⟨rootCheck 45, rootCheck_sound 45, roots45⟩⟩

end OMA.S_oeis_a401905

theorem OMA.solution : type_of% @OMA.S_oeis_a401905.main := by
  constructor
  · change Fusible (5 / 2 + 1 / 2 ^ 51) ∧ (5 / 2 : ℚ) < 5 / 2 + 1 / 2 ^ 51
    exact ⟨(tree_iff _).mp endpoint_fusible, by norm_num⟩
  · intro x hx
    change Fusible x ∧ (5 / 2 : ℚ) < x at hx
    exact midpoint_excludes (first_tick_absent 45 certificates.1 certificates.2) x ((tree_iff _).mpr hx.1) hx.2

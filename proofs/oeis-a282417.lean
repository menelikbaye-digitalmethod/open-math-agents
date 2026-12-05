import OMAStatements.S_oeis_a282417

/-! Colin Barker's recurrence and generating function for OEIS A282417, the left half x-axis of Rule 469
read in base 2. The automaton lemmas of Section 1 (and the reflection `a_eq_sum_pos`) are copied from the
merged proofs/oeis-a282415.lean (same rule and cells, read in base 10, credit @Qwer2077); the closed forms
a(2m) = 2^(m+1) - 1 and a(2m+1) = 2^(2m+2) - 2^(m+1) and the rest are new. -/

open OMA.S_oeis_a282417 PowerSeries

namespace OMA.Proof_oeis_a282417

-- ============================================================================
-- Section 1: Exact 2-step outer-diamond + x-axis characterization of Rule 469
-- ============================================================================

private abbrev c4 (t : ℕ) (x y : ℤ) : Bool := cell 469 t x y

private def rule469 (cur : Bool) (s : ℕ) : Bool :=
  (469 : ℕ).testBit (cur.toNat + 2 * s)

private lemma c4_succ (t : ℕ) (x y : ℤ) :
    c4 (t + 1) x y =
      rule469 (c4 t x y)
        ((c4 t (x + 1) y).toNat + (c4 t (x - 1) y).toNat +
         (c4 t x (y + 1)).toNat + (c4 t x (y - 1)).toNat) :=
  rfl

private lemma rule469_false (s : ℕ) (hs : s ≤ 4) : rule469 false s = true := by
  interval_cases s <;> decide

private lemma rule469_true (s : ℕ) (hs : s ≤ 4) : rule469 true s = decide (s = 3) := by
  interval_cases s <;> decide

private lemma c4_neg_x (t : ℕ) (x y : ℤ) : c4 t (-x) y = c4 t x y := by
  induction t generalizing x y with
  | zero => simp [c4, cell]
  | succ t ih =>
    rw [c4_succ, c4_succ, show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring,
        ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y + 1), ih x (y - 1)]
    congr 1; omega

private lemma c4_neg_y (t : ℕ) (x y : ℤ) : c4 t x (-y) = c4 t x y := by
  induction t generalizing x y with
  | zero => simp [c4, cell]
  | succ t ih =>
    rw [c4_succ, c4_succ, show -y + 1 = -(y - 1) by ring, show -y - 1 = -(y + 1) by ring,
        ih x y, ih (x + 1) y, ih (x - 1) y, ih x (y - 1), ih x (y + 1)]
    congr 1; omega

private lemma c4_even_and_odd (m : ℕ) :
    (∀ x y : ℤ, (m : ℤ) < |x| + |y| → c4 (2 * m) x y = false) ∧
    (∀ x : ℤ, c4 (2 * m) x 0 = decide (|x| ≤ (m : ℤ))) ∧
    (∀ x y : ℤ, (m : ℤ) < |x| + |y| → c4 (2 * m + 1) x y = true) ∧
    (∀ x : ℤ, c4 (2 * m + 1) x 0 = decide ((m : ℤ) < |x|)) := by
  have step_even_to_odd : ∀ k : ℕ,
      (∀ x y : ℤ, (k : ℤ) < |x| + |y| → c4 (2 * k) x y = false) →
      (∀ x : ℤ, c4 (2 * k) x 0 = decide (|x| ≤ (k : ℤ))) →
      (∀ x y : ℤ, (k : ℤ) < |x| + |y| → c4 (2 * k + 1) x y = true) ∧
      (∀ x : ℤ, c4 (2 * k + 1) x 0 = decide ((k : ℤ) < |x|)) := by
    intro k hout hax
    refine ⟨?_, ?_⟩
    · intro x y h
      rw [c4_succ, hout x y h]
      apply rule469_false
      have a1 := Bool.toNat_le (c4 (2 * k) (x + 1) y)
      have a2 := Bool.toNat_le (c4 (2 * k) (x - 1) y)
      have a3 := Bool.toNat_le (c4 (2 * k) x (y + 1))
      have a4 := Bool.toNat_le (c4 (2 * k) x (y - 1))
      omega
    · intro x
      rw [c4_succ, hax x, hax (x + 1), hax (x - 1)]
      simp only [zero_add, zero_sub]
      rw [c4_neg_y (2 * k) x 1]
      by_cases hgt : (k : ℤ) < |x|
      · have hle : ¬ |x| ≤ (k : ℤ) := by omega
        rw [decide_eq_false hle, decide_eq_true hgt]
        apply rule469_false
        have a1 := Bool.toNat_le (decide (|x + 1| ≤ (k : ℤ)))
        have a2 := Bool.toNat_le (decide (|x - 1| ≤ (k : ℤ)))
        have a3 := Bool.toNat_le (c4 (2 * k) x 1)
        omega
      · have hle : |x| ≤ (k : ℤ) := by omega
        rw [decide_eq_true hle, decide_eq_false hgt]
        have hs4 : (decide (|x + 1| ≤ (k : ℤ))).toNat + (decide (|x - 1| ≤ (k : ℤ))).toNat +
            (c4 (2 * k) x 1).toNat + (c4 (2 * k) x 1).toNat ≤ 4 := by
          have a1 := Bool.toNat_le (decide (|x + 1| ≤ (k : ℤ)))
          have a2 := Bool.toNat_le (decide (|x - 1| ≤ (k : ℤ)))
          have a3 := Bool.toNat_le (c4 (2 * k) x 1)
          omega
        rw [rule469_true _ hs4, decide_eq_false_iff_not]
        by_cases heq : |x| = (k : ℤ)
        · have hy1 : c4 (2 * k) x 1 = false := hout x 1 (by simp; omega)
          rw [hy1, Bool.toNat_false]
          have a1 := Bool.toNat_le (decide (|x + 1| ≤ (k : ℤ)))
          have a2 := Bool.toNat_le (decide (|x - 1| ≤ (k : ℤ)))
          omega
        · have hp : |x + 1| ≤ (k : ℤ) := by simp only [abs_eq_max_neg] at heq hle ⊢; omega
          have hm : |x - 1| ≤ (k : ℤ) := by simp only [abs_eq_max_neg] at heq hle ⊢; omega
          rw [decide_eq_true hp, decide_eq_true hm, Bool.toNat_true]
          omega
  induction m with
  | zero =>
    have hout0 : ∀ x y : ℤ, ((0 : ℕ) : ℤ) < |x| + |y| → c4 (2 * 0) x y = false := by
      intro x y h
      simp only [c4, cell, decide_eq_false_iff_not]
      rintro ⟨rfl, rfl⟩; simp at h
    have hax0 : ∀ x : ℤ, c4 (2 * 0) x 0 = decide (|x| ≤ ((0 : ℕ) : ℤ)) := by
      intro x
      simp only [c4, cell, Nat.cast_zero]
      apply decide_eq_decide.mpr
      simp only [and_true, abs_eq_max_neg]; omega
    exact ⟨hout0, hax0, step_even_to_odd 0 hout0 hax0⟩
  | succ m ih =>
    obtain ⟨_, _, hout1, hax1⟩ := ih
    have hout2 : ∀ x y : ℤ, ((m + 1 : ℕ) : ℤ) < |x| + |y| → c4 (2 * (m + 1)) x y = false := by
      intro x y h
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, c4_succ]
      have hC : c4 (2 * m + 1) x y = true := hout1 x y (by push_cast at h; omega)
      have hE : c4 (2 * m + 1) (x + 1) y = true :=
        hout1 (x + 1) y (by simp only [abs_eq_max_neg] at h ⊢; push_cast at h; omega)
      have hW : c4 (2 * m + 1) (x - 1) y = true :=
        hout1 (x - 1) y (by simp only [abs_eq_max_neg] at h ⊢; push_cast at h; omega)
      have hN : c4 (2 * m + 1) x (y + 1) = true :=
        hout1 x (y + 1) (by simp only [abs_eq_max_neg] at h ⊢; push_cast at h; omega)
      have hS : c4 (2 * m + 1) x (y - 1) = true :=
        hout1 x (y - 1) (by simp only [abs_eq_max_neg] at h ⊢; push_cast at h; omega)
      rw [hC, hE, hW, hN, hS]; decide
    have hax2 : ∀ x : ℤ, c4 (2 * (m + 1)) x 0 = decide (|x| ≤ ((m + 1 : ℕ) : ℤ)) := by
      intro x
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, c4_succ, hax1 x, hax1 (x + 1), hax1 (x - 1)]
      simp only [zero_add, zero_sub]
      by_cases hle : |x| ≤ (m : ℤ)
      · have h1 : ¬ ((m : ℤ) < |x|) := by omega
        have h2 : |x| ≤ ((m + 1 : ℕ) : ℤ) := by push_cast; omega
        rw [decide_eq_false h1, decide_eq_true h2]
        apply rule469_false
        have a1 := Bool.toNat_le (decide ((m : ℤ) < |x + 1|))
        have a2 := Bool.toNat_le (decide ((m : ℤ) < |x - 1|))
        have a3 := Bool.toNat_le (c4 (2 * m + 1) x 1)
        have a4 := Bool.toNat_le (c4 (2 * m + 1) x (-1))
        omega
      · by_cases heq : |x| = ((m + 1 : ℕ) : ℤ)
        · have hC : (m : ℤ) < |x| := by push_cast at heq; omega
          have hN : c4 (2 * m + 1) x 1 = true := hout1 x 1 (by simp; push_cast at heq; omega)
          have hS : c4 (2 * m + 1) x (-1) = true := hout1 x (-1) (by simp; push_cast at heq; omega)
          rw [decide_eq_true hC, hN, hS, decide_eq_true (by omega : |x| ≤ ((m + 1 : ℕ) : ℤ))]
          rcases le_or_gt 0 x with hx | hx
          · have hxp : (m : ℤ) < |x + 1| := by
              rw [abs_of_nonneg hx] at heq; rw [abs_of_nonneg (by omega)]; push_cast at heq; omega
            have hxm : ¬ ((m : ℤ) < |x - 1|) := by
              rw [abs_of_nonneg hx] at heq; rw [abs_of_nonneg (by push_cast at heq; omega)]; push_cast at heq; omega
            rw [decide_eq_true hxp, decide_eq_false hxm]; decide
          · have hxp : ¬ ((m : ℤ) < |x + 1|) := by
              rw [abs_of_neg hx] at heq; rw [abs_of_nonpos (by push_cast at heq; omega)]; push_cast at heq; omega
            have hxm : (m : ℤ) < |x - 1| := by
              rw [abs_of_neg hx] at heq; rw [abs_of_neg (by omega)]; push_cast at heq; omega
            rw [decide_eq_false hxp, decide_eq_true hxm]; decide
        · have hgt : ((m + 1 : ℕ) : ℤ) < |x| := by push_cast; omega
          have hC : (m : ℤ) < |x| := by push_cast at hgt; omega
          have hxp : (m : ℤ) < |x + 1| := by simp only [abs_eq_max_neg] at hgt ⊢; push_cast at hgt; omega
          have hxm : (m : ℤ) < |x - 1| := by simp only [abs_eq_max_neg] at hgt ⊢; push_cast at hgt; omega
          have hN : c4 (2 * m + 1) x 1 = true := hout1 x 1 (by simp; push_cast at hgt; omega)
          have hS : c4 (2 * m + 1) x (-1) = true := hout1 x (-1) (by simp; push_cast at hgt; omega)
          rw [decide_eq_true hC, decide_eq_true hxp, decide_eq_true hxm, hN, hS,
              decide_eq_false (by omega : ¬ |x| ≤ ((m + 1 : ℕ) : ℤ))]
          decide
    exact ⟨hout2, hax2, step_even_to_odd (m + 1) hout2 hax2⟩

-- ============================================================================
-- Section 2: Closed form for a(n), recurrence, and generating function
-- ============================================================================

private lemma geom2 (k : ℕ) : ∑ j ∈ Finset.range k, (2 : ℤ) ^ j = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma a_eq_sum_pos (n : ℕ) :
    a n = ∑ j ∈ Finset.range (n + 1), if c4 n (j : ℤ) 0 then (2 : ℤ) ^ j else 0 := by
  unfold a
  rw [← Finset.sum_range_reflect (fun j => if c4 n (j : ℤ) 0 then (2 : ℤ) ^ j else 0) (n + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub, ← c4_neg_x n ((n - k : ℕ) : ℤ) 0,
      show -((n - k : ℕ) : ℤ) = (k : ℤ) - (n : ℤ) by omega]

private lemma a_even (m : ℕ) : a (2 * m) = 2 ^ (m + 1) - 1 := by
  rw [a_eq_sum_pos]
  have hax := (c4_even_and_odd m).2.1
  have hsum : (∑ j ∈ Finset.range (2 * m + 1), if c4 (2 * m) (j : ℤ) 0 then (2 : ℤ) ^ j else 0) =
      ∑ j ∈ Finset.range (m + 1), (2 : ℤ) ^ j := by
    rw [show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add]
    have h1 : (∑ j ∈ Finset.range (m + 1), if c4 (2 * m) (j : ℤ) 0 then (2 : ℤ) ^ j else 0) =
        ∑ j ∈ Finset.range (m + 1), (2 : ℤ) ^ j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hax (j : ℤ), abs_of_nonneg (Int.natCast_nonneg j), decide_eq_true (by omega), if_pos rfl]
    have h2 : (∑ x ∈ Finset.range m, if c4 (2 * m) ((m + 1 + x : ℕ) : ℤ) 0 then (2 : ℤ) ^ (m + 1 + x) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [hax, abs_of_nonneg (Int.natCast_nonneg _), decide_eq_false (by omega), if_neg Bool.false_ne_true]
    rw [h1, h2, add_zero]
  rw [hsum, geom2]

private lemma a_odd (m : ℕ) : a (2 * m + 1) = 2 ^ (2 * m + 2) - 2 ^ (m + 1) := by
  rw [a_eq_sum_pos]
  have hax := (c4_even_and_odd m).2.2.2
  have hsum : (∑ j ∈ Finset.range (2 * m + 2), if c4 (2 * m + 1) (j : ℤ) 0 then (2 : ℤ) ^ j else 0) +
      (∑ j ∈ Finset.range (m + 1), (2 : ℤ) ^ j) =
      ∑ j ∈ Finset.range (2 * m + 2), (2 : ℤ) ^ j := by
    conv_rhs => rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
    conv_lhs => arg 1; rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
    have h1 : (∑ j ∈ Finset.range (m + 1), if c4 (2 * m + 1) (j : ℤ) 0 then (2 : ℤ) ^ j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hax (j : ℤ), abs_of_nonneg (Int.natCast_nonneg j), decide_eq_false (by omega), if_neg Bool.false_ne_true]
    have h2 : (∑ x ∈ Finset.range (m + 1), if c4 (2 * m + 1) ((m + 1 + x : ℕ) : ℤ) 0 then (2 : ℤ) ^ (m + 1 + x) else 0) =
        ∑ x ∈ Finset.range (m + 1), (2 : ℤ) ^ (m + 1 + x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hax, abs_of_nonneg (Int.natCast_nonneg _), decide_eq_true (by omega), if_pos rfl]
    rw [h1, h2, zero_add, add_comm]
  rw [geom2 (m + 1), geom2 (2 * m + 2)] at hsum
  linarith

private lemma ev (m : ℕ) (_hm : 0 ≤ m) : (a (2 * m) : ℚ) = 2 ^ (m + 1) - 1 := by
  exact_mod_cast a_even m

private lemma od (m : ℕ) (_hm : 0 ≤ m) : (a (2 * m + 1) : ℚ) = 2 ^ (2 * m + 2) - 2 ^ (m + 1) := by
  exact_mod_cast a_odd m

private lemma recurrence (n : ℕ) (hn : 5 < n) :
    (a n : ℚ) = 7 * a (n - 2) - 14 * a (n - 4) + 8 * a (n - 6) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 3 := ⟨m - 3, by omega⟩
    rw [show 2 * (p + 3) - 2 = 2 * (p + 2) by omega, show 2 * (p + 3) - 4 = 2 * (p + 1) by omega, show 2 * (p + 3) - 6 = 2 * (p + 0) by omega]
    rw [ev (p + 3) (by omega), ev (p + 2) (by omega), ev (p + 1) (by omega), ev (p + 0) (by omega)]
    ring
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 3 := ⟨m - 3, by omega⟩
    rw [show 2 * (p + 3) + 1 - 2 = 2 * (p + 2) + 1 by omega, show 2 * (p + 3) + 1 - 4 = 2 * (p + 1) + 1 by omega, show 2 * (p + 3) + 1 - 6 = 2 * (p + 0) + 1 by omega]
    rw [od (p + 3) (by omega), od (p + 2) (by omega), od (p + 1) (by omega), od (p + 0) (by omega)]
    ring

private lemma v0 : (a 0 : ℚ) = 1 := by exact_mod_cast (show a 0 = 1 by decide)
private lemma v1 : (a 1 : ℚ) = 2 := by exact_mod_cast (show a 1 = 2 by decide)
private lemma v2 : (a 2 : ℚ) = 3 := by exact_mod_cast (show a 2 = 3 by decide)
private lemma v3 : (a 3 : ℚ) = 12 := by exact_mod_cast (show a 3 = 12 by decide)
private lemma v4 : (a 4 : ℚ) = 7 := by exact_mod_cast (show a 4 = 7 by decide)
private lemma v5 : (a 5 : ℚ) = 56 := by exact_mod_cast (show a 5 = 56 by decide)

private lemma recD (m : ℕ) : (1 : ℚ) * (a (m + 6) : ℚ) + (-7 : ℚ) * (a (m + 4) : ℚ) + (14 : ℚ) * (a (m + 2) : ℚ) + (-8 : ℚ) * (a m : ℚ) = 0 := by
  have h := recurrence (m + 6) (by omega)
  rw [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 6 = m by omega] at h
  linarith

private lemma generating_function : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : PowerSeries ℚ) = 1 + 2 * X - 4 * X ^ 2 - 2 * X ^ 3 := by
  have el : ∀ S : PowerSeries ℚ, S * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : PowerSeries ℚ) = PowerSeries.C (1 : ℚ) * (S * X ^ 0) + PowerSeries.C (-7 : ℚ) * (S * X ^ 2) + PowerSeries.C (14 : ℚ) * (S * X ^ 4) + PowerSeries.C (-8 : ℚ) * (S * X ^ 6) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 + 2 * X - 4 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ) = (X ^ 0 : PowerSeries ℚ) * PowerSeries.C (1 : ℚ) + (X ^ 1 : PowerSeries ℚ) * PowerSeries.C (2 : ℚ) + (X ^ 2 : PowerSeries ℚ) * PowerSeries.C (-4 : ℚ) + (X ^ 3 : PowerSeries ℚ) * PowerSeries.C (-2 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have hr := recD m
    simp
    linarith

end OMA.Proof_oeis_a282417

open OMA.Proof_oeis_a282417 in
theorem OMA.solution : type_of% @OMA.S_oeis_a282417.main :=
  ⟨recurrence, generating_function⟩

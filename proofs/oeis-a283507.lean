import OMAStatements.S_oeis_a283507

/-!
# Proof of A283507 conjectures

Rule 641 sets bit `c + 2 * s` iff `c + 2 * s ∈ {0, 7, 9}`.
From `t = 1` on, all cells outside `[-1, 1]^2` stay `true`, while from `t = 2` on the
8 border cells of `[-1, 1]^2` stay `false` and the origin `(0, 0)` alternates parity.
This yields the closed form, recurrence, and rational generating function for `a n`.
-/

namespace OMA.P_oeis_a283507

open OMA.S_oeis_a283507 PowerSeries

private def pat (b : Bool) (i j : ℤ) : Bool :=
  if 2 ≤ i.natAbs ∨ 2 ≤ j.natAbs then true
  else if i = 0 ∧ j = 0 then b
  else false

private lemma testBit_641_iff (k : ℕ) :
    (641 : ℕ).testBit k = decide (k = 0 ∨ k = 7 ∨ k = 9) := by
  rcases Nat.lt_or_ge k 10 with hk | hk
  · interval_cases k <;> decide
  · have hlt : 641 < 2 ^ k := by
      calc 641 < 2 ^ 10 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    rw [Nat.testBit_eq_false_of_lt hlt]
    have hne : ¬ (k = 0 ∨ k = 7 ∨ k = 9) := by omega
    simp [hne]

private lemma cell_one (i j : ℤ) :
    cell 641 1 i j = decide (2 ≤ i.natAbs + j.natAbs) := by
  change (641 : ℕ).testBit ((decide (i = 0 ∧ j = 0)).toNat + 2 *
    ((decide (i + 1 = 0 ∧ j = 0)).toNat + (decide (i - 1 = 0 ∧ j = 0)).toNat +
      (decide (i = 0 ∧ j + 1 = 0)).toNat + (decide (i = 0 ∧ j - 1 = 0)).toNat)) =
    decide (2 ≤ i.natAbs + j.natAbs)
  by_cases hfar : 2 ≤ i.natAbs + j.natAbs
  · have h0 : ¬ (i = 0 ∧ j = 0) := by omega
    have h1 : ¬ (i + 1 = 0 ∧ j = 0) := by omega
    have h2 : ¬ (i - 1 = 0 ∧ j = 0) := by omega
    have h3 : ¬ (i = 0 ∧ j + 1 = 0) := by omega
    have h4 : ¬ (i = 0 ∧ j - 1 = 0) := by omega
    simp [h0, h1, h2, h3, h4, hfar]
  · have hi : i = -1 ∨ i = 0 ∨ i = 1 := by omega
    have hj : j = -1 ∨ j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide

private lemma cell_two (i j : ℤ) :
    cell 641 2 i j = pat true i j := by
  have hstep : ∀ x y : ℤ, cell 641 1 x y = decide (2 ≤ x.natAbs + y.natAbs) := cell_one
  change (641 : ℕ).testBit ((cell 641 1 i j).toNat + 2 *
    ((cell 641 1 (i + 1) j).toNat + (cell 641 1 (i - 1) j).toNat +
      (cell 641 1 i (j + 1)).toNat + (cell 641 1 i (j - 1)).toNat)) = pat true i j
  rw [hstep i j, hstep (i + 1) j, hstep (i - 1) j, hstep i (j + 1), hstep i (j - 1),
    testBit_641_iff]
  by_cases hfar : 2 ≤ i.natAbs ∨ 2 ≤ j.natAbs
  · have hc : 2 ≤ i.natAbs + j.natAbs := by omega
    have hb : ∀ x : Bool, x.toNat ≤ 1 := fun x => by cases x <;> simp
    have b1 := hb (decide (2 ≤ (i + 1).natAbs + j.natAbs))
    have b2 := hb (decide (2 ≤ (i - 1).natAbs + j.natAbs))
    have b3 := hb (decide (2 ≤ i.natAbs + (j + 1).natAbs))
    have b4 := hb (decide (2 ≤ i.natAbs + (j - 1).natAbs))
    have hsum_ge : 3 ≤ (decide (2 ≤ (i + 1).natAbs + j.natAbs)).toNat +
        (decide (2 ≤ (i - 1).natAbs + j.natAbs)).toNat +
        (decide (2 ≤ i.natAbs + (j + 1).natAbs)).toNat +
        (decide (2 ≤ i.natAbs + (j - 1).natAbs)).toNat := by
      rcases hfar with hi | hj
      · have h3 : 2 ≤ i.natAbs + (j + 1).natAbs := by omega
        have h4 : 2 ≤ i.natAbs + (j - 1).natAbs := by omega
        have h12 : 2 ≤ (i + 1).natAbs + j.natAbs ∨ 2 ≤ (i - 1).natAbs + j.natAbs := by omega
        rcases h12 with h1 | h2
        · simp [h1, h3, h4]
        · simp [h2, h3, h4]
      · have h1 : 2 ≤ (i + 1).natAbs + j.natAbs := by omega
        have h2 : 2 ≤ (i - 1).natAbs + j.natAbs := by omega
        have h34 : 2 ≤ i.natAbs + (j + 1).natAbs ∨ 2 ≤ i.natAbs + (j - 1).natAbs := by omega
        rcases h34 with h3 | h4
        · simp [h1, h2, h3]
        · simp [h1, h2, h4]
    simp only [hc, decide_true, Bool.toNat_true, pat, hfar, ↓reduceIte, decide_eq_true_eq]
    omega
  · have hi : i = -1 ∨ i = 0 ∨ i = 1 := by omega
    have hj : j = -1 ∨ j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide

private lemma step_pat (b : Bool) (i j : ℤ) :
    (641 : ℕ).testBit ((pat b i j).toNat + 2 *
      ((pat b (i + 1) j).toNat + (pat b (i - 1) j).toNat +
        (pat b i (j + 1)).toNat + (pat b i (j - 1)).toNat)) = pat (!b) i j := by
  rw [testBit_641_iff]
  by_cases hfar : 2 ≤ i.natAbs ∨ 2 ≤ j.natAbs
  · have hb : ∀ x : Bool, x.toNat ≤ 1 := fun x => by cases x <;> simp
    have b1 := hb (pat b (i + 1) j)
    have b2 := hb (pat b (i - 1) j)
    have b3 := hb (pat b i (j + 1))
    have b4 := hb (pat b i (j - 1))
    have pat_far : ∀ x y : ℤ, 2 ≤ x.natAbs ∨ 2 ≤ y.natAbs → pat b x y = true := fun x y h => by
      unfold pat; rw [if_pos h]
    have hsum_ge : 3 ≤ (pat b (i + 1) j).toNat + (pat b (i - 1) j).toNat +
        (pat b i (j + 1)).toNat + (pat b i (j - 1)).toNat := by
      rcases hfar with hi | hj
      · have h3 := pat_far i (j + 1) (by omega)
        have h4 := pat_far i (j - 1) (by omega)
        have h12 : 2 ≤ (i + 1).natAbs ∨ 2 ≤ (i - 1).natAbs := by omega
        rcases h12 with h1 | h2
        · have p1 := pat_far (i + 1) j (Or.inl h1)
          rw [p1, h3, h4]; simp
        · have p2 := pat_far (i - 1) j (Or.inl h2)
          rw [p2, h3, h4]; simp
      · have h1 := pat_far (i + 1) j (by omega)
        have h2 := pat_far (i - 1) j (by omega)
        have h34 : 2 ≤ (j + 1).natAbs ∨ 2 ≤ (j - 1).natAbs := by omega
        rcases h34 with h3 | h4
        · have p3 := pat_far i (j + 1) (Or.inr h3)
          rw [h1, h2, p3]; simp
        · have p4 := pat_far i (j - 1) (Or.inr h4)
          rw [h1, h2, p4]; simp
    have hc : pat b i j = true := pat_far i j hfar
    have ht : pat (!b) i j = true := by unfold pat; rw [if_pos hfar]
    rw [hc, ht]
    simp only [Bool.toNat_true, decide_eq_true_eq]
    omega
  · have hi : i = -1 ∨ i = 0 ∨ i = 1 := by omega
    have hj : j = -1 ∨ j = 0 ∨ j = 1 := by omega
    cases b <;> rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide

private lemma cell_add_two (k : ℕ) (i j : ℤ) :
    cell 641 (k + 2) i j = pat (decide (k % 2 = 0)) i j := by
  induction k generalizing i j with
  | zero => simpa using cell_two i j
  | succ k ih =>
    change (641 : ℕ).testBit ((cell 641 (k + 2) i j).toNat + 2 *
      ((cell 641 (k + 2) (i + 1) j).toNat + (cell 641 (k + 2) (i - 1) j).toNat +
        (cell 641 (k + 2) i (j + 1)).toNat + (cell 641 (k + 2) i (j - 1)).toNat)) =
      pat (decide ((k + 1) % 2 = 0)) i j
    rw [ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j + 1), ih i (j - 1), step_pat]
    congr 1
    cases Nat.mod_two_eq_zero_or_one k with
    | inl h => simp [h, Nat.add_mod]
    | inr h => simp [h, Nat.add_mod]

private lemma sum_pow2_sub (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Ico 2 (n + 1), (2 : ℤ) ^ (n - k) = (2 : ℤ) ^ (n - 1) - 1 := by
  have hsub : ∀ m : ℕ, ∑ k ∈ Finset.Ico 2 (m + 2), (2 : ℤ) ^ (m + 1 - k) = (2 : ℤ) ^ m - 1 := by
    intro m
    induction m with
    | zero => rw [Finset.Ico_self]; simp
    | succ m ih =>
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      have hcongr : ∑ k ∈ Finset.Ico 2 (m + 2), (2 : ℤ) ^ (m + 1 + 1 - k) =
          ∑ k ∈ Finset.Ico 2 (m + 2), (2 : ℤ) * (2 : ℤ) ^ (m + 1 - k) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [show m + 1 + 1 - k = (m + 1 - k) + 1 by omega, pow_succ']
      rw [hcongr, ← Finset.mul_sum, ih]
      rw [show m + 1 + 1 - (m + 2) = 0 by omega, pow_zero]
      ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 + 1 = (m + 1) + 2 by omega, show m + 2 - 1 = m + 1 by omega]
  simpa [show m + 1 + 1 = m + 2 by omega] using hsub (m + 1)

private lemma a_closed_ge_two (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = (-2 + (-2 : ℚ) ^ n + (2 : ℚ) ^ (1 + n)) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hcell : ∀ m : ℕ, cell 641 (k + 2) (m : ℤ) 0 = pat (decide (k % 2 = 0)) m 0 :=
    fun m => cell_add_two k m 0
  have ha : a (k + 2) = (if k % 2 = 0 then (2 : ℤ) ^ (k + 2) else 0) + ((2 : ℤ) ^ (k + 1) - 1) := by
    unfold a
    rw [show k + 2 + 1 = (k + 3) by omega]
    have hsplit : Finset.range (k + 3) = {0, 1} ∪ Finset.Ico 2 (k + 3) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ico]
      omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 (k + 3)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rw [Finset.mem_Ico] at hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h01 : ∑ x ∈ ({0, 1} : Finset ℕ),
        (if cell 641 (k + 2) (x : ℤ) 0 then (2 : ℤ) ^ (k + 2 - x) else 0) =
        if k % 2 = 0 then (2 : ℤ) ^ (k + 2) else 0 := by
      rw [Finset.sum_pair (by norm_num)]
      have hc0 := hcell 0
      have hc1 := hcell 1
      have hp0 : pat (decide (k % 2 = 0)) ((0 : ℕ) : ℤ) 0 = decide (k % 2 = 0) := by
        unfold pat; simp
      have hp1 : pat (decide (k % 2 = 0)) ((1 : ℕ) : ℤ) 0 = false := by
        unfold pat; simp
      rw [hc0, hp0, hc1, hp1]
      simp
    have hrest : ∑ x ∈ Finset.Ico 2 (k + 3),
        (if cell 641 (k + 2) (x : ℤ) 0 then (2 : ℤ) ^ (k + 2 - x) else 0) =
        (2 : ℤ) ^ (k + 1) - 1 := by
      have hcongr : ∑ x ∈ Finset.Ico 2 (k + 3),
          (if cell 641 (k + 2) (x : ℤ) 0 then (2 : ℤ) ^ (k + 2 - x) else 0) =
          ∑ x ∈ Finset.Ico 2 (k + 3), (2 : ℤ) ^ (k + 2 - x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mem_Ico] at hx
        rw [hcell x]
        have hx2 : 2 ≤ (x : ℤ).natAbs ∨ 2 ≤ (0 : ℤ).natAbs := Or.inl (by omega)
        have hp : pat (decide (k % 2 = 0)) x 0 = true := by
          unfold pat; rw [if_pos hx2]
        simp [hp]
      rw [hcongr]
      simpa using sum_pow2_sub (k + 2) (by omega)
    rw [h01, hrest]
  rw [ha]
  push_cast
  cases Nat.mod_two_eq_zero_or_one k with
  | inl hk =>
    have hev : Even (k + 2) := by rw [Nat.even_iff]; omega
    rw [if_pos hk, hev.neg_pow]
    rw [show 1 + (k + 2) = (k + 1) + 2 by omega, show k + 2 = (k + 1) + 1 by omega]
    ring
  | inr hk =>
    have hne : ¬ (k % 2 = 0) := by omega
    have hod : Odd (k + 2) := by rw [Nat.odd_iff]; omega
    rw [if_neg hne, hod.neg_pow]
    rw [show 1 + (k + 2) = (k + 1) + 2 by omega, show k + 2 = (k + 1) + 1 by omega]
    ring

private lemma a_closed (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = (-2 + (-2 : ℚ) ^ n + (2 : ℚ) ^ (1 + n)) / 2 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    have ha1 : a 1 = 0 := by decide
    rw [ha1]
    norm_num
  · exact a_closed_ge_two n h

private lemma a_rec (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℚ) = a (n - 1) + 4 * a (n - 2) - 4 * a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [a_closed (m + 4) (by omega), a_closed (m + 4 - 1) (by omega),
    a_closed (m + 4 - 2) (by omega), a_closed (m + 4 - 3) (by omega)]
  have e1 : m + 4 - 1 = m + 3 := by omega
  have e2 : m + 4 - 2 = m + 2 := by omega
  have e3 : m + 4 - 3 = m + 1 := by omega
  rw [e1, e2, e3]
  have h1 : 1 + (m + 4) = m + 5 := by omega
  have h2 : 1 + (m + 3) = m + 4 := by omega
  have h3 : 1 + (m + 2) = m + 3 := by omega
  have h4 : 1 + (m + 1) = m + 2 := by omega
  rw [h1, h2, h3, h4]
  ring

end OMA.P_oeis_a283507

open OMA.S_oeis_a283507 OMA.P_oeis_a283507 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a283507.main := by
  refine ⟨?_, a_closed, a_rec⟩
  have ha0 : a 0 = 1 := by decide
  have ha1 : a 1 = 0 := by decide
  have ha2 : a 2 = 5 := by decide
  have ha3 : a 3 = 3 := by decide
  let F : PowerSeries ℚ := mk (fun n => (a n : ℚ))
  change F * ((1 - X) * (1 - 2 * X) * (1 + 2 * X)) = 1 - X + X ^ 2 + 2 * X ^ 3
  have hlhs : F * ((1 - X) * (1 - 2 * X) * (1 + 2 * X)) =
      F - F * X ^ 1 - C (4 : ℚ) * (F * X ^ 2) + C (4 : ℚ) * (F * X ^ 3) := by
    simp only [map_ofNat]
    ring
  have hrhs : (1 - X + X ^ 2 + 2 * X ^ 3 : PowerSeries ℚ) =
      1 - X + X ^ 2 + C (2 : ℚ) * X ^ 3 := by
    simp only [map_ofNat]
  ext n
  rcases Nat.lt_or_ge n 4 with hn | hn
  · have hpoly : ((1 - X) * (1 - 2 * X) * (1 + 2 * X) : PowerSeries ℚ) =
        1 - X - C (4 : ℚ) * X ^ 2 + C (4 : ℚ) * X ^ 3 := by
      simp only [map_ofNat]
      ring
    rw [hpoly, hrhs, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    interval_cases n <;>
      simp [F, Finset.sum_range_succ, ha0, ha1, ha2, ha3, coeff_one, coeff_X, coeff_X_pow] <;>
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [hlhs, hrhs]
    simp only [map_add, map_sub, coeff_C_mul]
    rw [show m + 4 = (m + 3) + 1 by omega, coeff_mul_X_pow]
    rw [show m + 3 + 1 = (m + 2) + 2 by omega, coeff_mul_X_pow]
    rw [show m + 2 + 2 = (m + 1) + 3 by omega, coeff_mul_X_pow]
    rw [show m + 1 + 3 = m + 4 by omega]
    simp only [F, coeff_mk, coeff_one, coeff_X, coeff_X_pow,
      show m + 4 ≠ 0 by omega, show m + 4 ≠ 1 by omega, show m + 4 ≠ 2 by omega,
      show m + 4 ≠ 3 by omega, ↓reduceIte]
    have hrec := a_rec (m + 4) (by omega)
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e2 : m + 4 - 2 = m + 2 := by omega
    have e3 : m + 4 - 3 = m + 1 := by omega
    rw [e1, e2, e3] at hrec
    linarith

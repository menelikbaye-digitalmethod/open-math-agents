import OMAStatements.S_oeis_a267211
import Mathlib

-- Problem: A267211: Number of ON (black) cells in the n-th iteration of the 'Rule 109' elementary
-- cellular automaton starting with a single ON (black) cell.
-- Upstream: formal-conjectures statements/oeis-a267211.lean:0 (declaration OMA.S_oeis_a267211.main)
-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Proof. Rule 109 is left-right symmetric, so row t is symmetric about 0. Seen from the left
-- edge of the light cone (j = t + i, i <= 0) the left half of row t is a fixed word that depends
-- only on c = t mod 4. With P = 111110001010 repeated (period 12):
--   c = 2: P(j);  c = 1: P(j + 9);  c = 0: P(j + 6), except that j = 0, 1 are ON;
--   c = 3: P(j + 3), except that j = 0 is OFF.  Left of the cone the background is ON iff t is odd.
-- That these words reproduce themselves under the rule is a finite check (one period of j, and
-- one period of t for the middle cell, whose two neighbours are equal by symmetry).
-- Counting: a(n) = 2 (w(0) + ... + w(n-1)) + w(n) for the word w of class n mod 4, and every
-- window of 12 consecutive positions j >= 2 has exactly 7 ON cells, so a(n + 12) = a(n) + 14 for
-- n >= 2. The recurrence a(n) = a(n-3) + a(n-4) - a(n-7) then follows from the values
-- a(0), ..., a(20), and the generating function by comparing coefficients.

namespace Rule109Proof

open OMA.S_oeis_a267211 Finset

theorem rule_truth (l c r : Bool) :
    ruleOut 109 l c r = true ↔
      (l = true ∧ c = true ∧ r ≠ true) ∨ (l = true ∧ c ≠ true ∧ r = true) ∨
      (l ≠ true ∧ c = true) ∨ (l ≠ true ∧ c ≠ true ∧ r ≠ true) := by
  cases l <;> cases c <;> cases r <;> decide

theorem rule_symm (l c r : Bool) : ruleOut 109 l c r = ruleOut 109 r c l := by
  cases l <;> cases c <;> cases r <;> decide

theorem cell_symm (t : ℕ) : ∀ i : ℤ, cell 109 t (-i) = cell 109 t i := by
  induction t with
  | zero =>
    intro i
    simp [cell]
  | succ t ih =>
    intro i
    simp only [cell]
    have e1 : -i - 1 = -(i + 1) := by ring
    have e2 : -i + 1 = -(i - 1) := by ring
    rw [e1, e2, ih, ih, ih, rule_symm]

/-- The word of class `c`, seen from the left edge of the light cone. -/
def Wc (c : ℕ) (j : ℤ) : Prop :=
  (j < 0 ∧ c % 2 = 1) ∨
  (0 ≤ j ∧
    ((c = 0 ∧ (j ≤ 1 ∨ (j + 6) % 12 ≤ 4 ∨ (j + 6) % 12 = 8 ∨ (j + 6) % 12 = 10)) ∨
     (c = 1 ∧ ((j + 9) % 12 ≤ 4 ∨ (j + 9) % 12 = 8 ∨ (j + 9) % 12 = 10)) ∨
     (c = 2 ∧ (j % 12 ≤ 4 ∨ j % 12 = 8 ∨ j % 12 = 10)) ∨
     (c = 3 ∧ j ≠ 0 ∧ ((j + 3) % 12 ≤ 4 ∨ (j + 3) % 12 = 8 ∨ (j + 3) % 12 = 10))))

instance (c : ℕ) (j : ℤ) : Decidable (Wc c j) := by
  unfold Wc
  infer_instance

/-- The rule maps the word of class `c` to the word of class `c + 1`, at offset `j`. -/
def Step (c : ℕ) (j : ℤ) : Prop :=
  Wc ((c + 1) % 4) (j + 1) ↔
    ((Wc c (j - 1) ∧ Wc c j ∧ ¬ Wc c (j + 1)) ∨ (Wc c (j - 1) ∧ ¬ Wc c j ∧ Wc c (j + 1)) ∨
     (¬ Wc c (j - 1) ∧ Wc c j) ∨ (¬ Wc c (j - 1) ∧ ¬ Wc c j ∧ ¬ Wc c (j + 1)))

instance (c : ℕ) (j : ℤ) : Decidable (Step c j) := by
  unfold Step
  infer_instance

/-- The same for the middle cell of row `t`, whose two neighbours are equal. -/
def Center (t : ℕ) : Prop :=
  Wc ((t + 1) % 4) ((t : ℤ) + 1) ↔
    ((Wc (t % 4) ((t : ℤ) - 1) ∧ Wc (t % 4) (t : ℤ) ∧ ¬ Wc (t % 4) ((t : ℤ) - 1)) ∨
     (Wc (t % 4) ((t : ℤ) - 1) ∧ ¬ Wc (t % 4) (t : ℤ) ∧ Wc (t % 4) ((t : ℤ) - 1)) ∨
     (¬ Wc (t % 4) ((t : ℤ) - 1) ∧ Wc (t % 4) (t : ℤ)) ∨
     (¬ Wc (t % 4) ((t : ℤ) - 1) ∧ ¬ Wc (t % 4) (t : ℤ) ∧ ¬ Wc (t % 4) ((t : ℤ) - 1)))

instance (t : ℕ) : Decidable (Center t) := by
  unfold Center
  infer_instance

theorem step_small : ∀ c : ℕ, c < 4 → ∀ k : ℕ, k < 27 → Step c ((k : ℤ) - 2) := by decide

theorem center_small : ∀ t < 27, Center t := by decide

theorem per (c : ℕ) (hc : c < 4) (m m' : ℤ) (h : 2 ≤ m) (h' : 2 ≤ m')
    (hm : m % 12 = m' % 12) : Wc c m ↔ Wc c m' := by
  unfold Wc
  interval_cases c <;> omega

theorem neg_iff (c : ℕ) (m : ℤ) (hm : m < 0) : Wc c m ↔ c % 2 = 1 := by
  unfold Wc
  omega

theorem step_all (c : ℕ) (hc : c < 4) (j : ℤ) : Step c j := by
  rcases lt_or_ge j (-2) with h | h
  · unfold Step
    rw [neg_iff ((c + 1) % 4) (j + 1) (by omega), neg_iff c (j - 1) (by omega),
      neg_iff c j (by omega), neg_iff c (j + 1) (by omega)]
    interval_cases c <;> decide
  · rcases lt_or_ge j 25 with h2 | h2
    · have h0 := step_small c hc (j + 2).toNat (by omega)
      have e : (((j + 2).toNat : ℕ) : ℤ) - 2 = j := by omega
      rwa [e] at h0
    · have h0 := step_small c hc (j % 12 + 14).toNat (by omega)
      have e : (((j % 12 + 14).toNat : ℕ) : ℤ) - 2 = j % 12 + 12 := by omega
      rw [e] at h0
      unfold Step at h0 ⊢
      rw [per ((c + 1) % 4) (by omega) (j + 1) (j % 12 + 12 + 1) (by omega) (by omega) (by omega),
        per c hc (j - 1) (j % 12 + 12 - 1) (by omega) (by omega) (by omega),
        per c hc j (j % 12 + 12) (by omega) (by omega) (by omega),
        per c hc (j + 1) (j % 12 + 12 + 1) (by omega) (by omega) (by omega)]
      exact h0

theorem center_all (t : ℕ) : Center t := by
  rcases lt_or_ge t 27 with h | h
  · exact center_small t h
  · have h0 := center_small (t % 12 + 12) (by omega)
    unfold Center at h0 ⊢
    have c1 : (t % 12 + 12) % 4 = t % 4 := by omega
    have c2 : (t % 12 + 12 + 1) % 4 = (t + 1) % 4 := by omega
    rw [c1, c2] at h0
    rw [per ((t + 1) % 4) (by omega) ((t : ℤ) + 1) (((t % 12 + 12 : ℕ) : ℤ) + 1)
        (by omega) (by omega) (by omega),
      per (t % 4) (by omega) ((t : ℤ) - 1) (((t % 12 + 12 : ℕ) : ℤ) - 1)
        (by omega) (by omega) (by omega),
      per (t % 4) (by omega) (t : ℤ) ((t % 12 + 12 : ℕ) : ℤ) (by omega) (by omega) (by omega)]
    exact h0

theorem row (t : ℕ) : ∀ i : ℤ, i ≤ 0 → (cell 109 t i = true ↔ Wc (t % 4) ((t : ℤ) + i)) := by
  induction t with
  | zero =>
    intro i hi
    simp [cell]
    unfold Wc
    omega
  | succ t ih =>
    intro i hi
    simp only [cell, rule_truth, ne_eq]
    rcases lt_or_eq_of_le hi with h | h
    · rw [ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
      have hs := step_all (t % 4) (Nat.mod_lt _ (by norm_num)) ((t : ℤ) + i)
      unfold Step at hs
      have e1 : ((t + 1 : ℕ) : ℤ) + i = (t : ℤ) + i + 1 := by
        push_cast
        ring
      have e2 : (t : ℤ) + (i - 1) = (t : ℤ) + i - 1 := by ring
      have e3 : (t : ℤ) + (i + 1) = (t : ℤ) + i + 1 := by ring
      have e4 : (t + 1) % 4 = (t % 4 + 1) % 4 := by omega
      rw [e1, e2, e3, e4]
      exact hs.symm
    · subst h
      rw [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num,
        ← cell_symm t 1, ih (-1) (by omega), ih 0 (by omega)]
      have hc := center_all t
      unfold Center at hc
      have e1 : ((t + 1 : ℕ) : ℤ) + 0 = (t : ℤ) + 1 := by
        push_cast
        ring
      have e2 : (t : ℤ) + -1 = (t : ℤ) - 1 := by ring
      have e3 : (t : ℤ) + 0 = (t : ℤ) := by ring
      rw [e1, e2, e3]
      exact hc.symm

/-- The 0/1 value of the word of class `c` at offset `m`. -/
def v (c m : ℕ) : ℕ := if Wc c (m : ℤ) then 1 else 0

theorem count (n : ℕ) :
    onCount 109 n = 2 * (∑ j ∈ range n, v (n % 4) j) + v (n % 4) n := by
  unfold onCount
  have len : 2 * n + 1 = n + 1 + n := by omega
  rw [len, sum_range_add, sum_range_succ]
  have left : ∑ j ∈ range n, (if cell 109 n ((j : ℤ) - n) = true then 1 else 0)
      = ∑ j ∈ range n, v (n % 4) j := by
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    unfold v
    have h1 := row n ((j : ℤ) - n) (by omega)
    have e : (n : ℤ) + ((j : ℤ) - n) = j := by ring
    rw [e] at h1
    simp only [h1]
  have mid : (if cell 109 n ((n : ℤ) - n) = true then 1 else 0) = v (n % 4) n := by
    unfold v
    have h1 := row n ((n : ℤ) - n) (by omega)
    have e : (n : ℤ) + ((n : ℤ) - n) = n := by ring
    rw [e] at h1
    simp only [h1]
  have right : ∑ x ∈ range n, (if cell 109 n (((n + 1 + x : ℕ) : ℤ) - n) = true then 1 else 0)
      = ∑ x ∈ range n, v (n % 4) (n - 1 - x) := by
    refine sum_congr rfl fun x hx => ?_
    have hx' := mem_range.mp hx
    unfold v
    have hs : cell 109 n (((n + 1 + x : ℕ) : ℤ) - n)
        = cell 109 n (-(((n + 1 + x : ℕ) : ℤ) - n)) := (cell_symm n _).symm
    have h1 := row n (-(((n + 1 + x : ℕ) : ℤ) - n)) (by omega)
    have e : (n : ℤ) + (-(((n + 1 + x : ℕ) : ℤ) - n)) = ((n - 1 - x : ℕ) : ℤ) := by omega
    rw [e] at h1
    rw [hs]
    simp only [h1]
  rw [left, mid, right, sum_range_reflect]
  ring

theorem v_per (c : ℕ) (hc : c < 4) (m : ℕ) (hm : 2 ≤ m) : v c (m + 12) = v c m := by
  unfold v
  have h1 := per c hc ((m + 12 : ℕ) : ℤ) (m : ℤ) (by omega) (by omega) (by omega)
  simp only [h1]

theorem window (c : ℕ) (hc : c < 4) (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ range 12, v c (n + k) = 7 := by
  induction n, hn using Nat.le_induction with
  | base => interval_cases c <;> decide
  | succ n hn ih =>
    have h1 : ∑ k ∈ range 13, v c (n + k) = ∑ k ∈ range 12, v c (n + k) + v c (n + 12) :=
      sum_range_succ _ 12
    have h2 : ∑ k ∈ range 13, v c (n + k) = ∑ k ∈ range 12, v c (n + (k + 1)) + v c (n + 0) :=
      sum_range_succ' _ 12
    have h3 := v_per c hc n hn
    have e : ∑ k ∈ range 12, v c (n + 1 + k) = ∑ k ∈ range 12, v c (n + (k + 1)) := by
      refine sum_congr rfl fun k _ => ?_
      congr 1
      omega
    rw [e]
    rw [add_zero] at h2
    omega

theorem step12 (n : ℕ) (hn : 2 ≤ n) : onCount 109 (n + 12) = onCount 109 n + 14 := by
  rw [count, count]
  have hc : (n + 12) % 4 = n % 4 := by omega
  have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [hc, sum_range_add, window (n % 4) h4 n hn, v_per (n % 4) h4 n hn]
  ring

theorem val (k : ℕ) (hk : k < 21) :
    onCount 109 k
      = [1, 1, 5, 2, 7, 7, 10, 5, 13, 12, 13, 11, 18, 15, 19, 16, 21, 21, 24, 19, 27].getD k 0 := by
  rw [count]
  interval_cases k <;> decide

theorem rec7 (n : ℕ) :
    onCount 109 (n + 8) + onCount 109 (n + 1) = onCount 109 (n + 5) + onCount 109 (n + 4) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 13 with h | h
    · rw [val (n + 8) (by omega), val (n + 1) (by omega), val (n + 5) (by omega),
        val (n + 4) (by omega)]
      interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
      have h0 := ih m (by omega)
      have s1 := step12 (m + 8) (by omega)
      have s2 := step12 (m + 1) (by omega)
      have s3 := step12 (m + 5) (by omega)
      have s4 := step12 (m + 4) (by omega)
      rw [show m + 12 + 8 = m + 8 + 12 by omega, show m + 12 + 1 = m + 1 + 12 by omega,
        show m + 12 + 5 = m + 5 + 12 by omega, show m + 12 + 4 = m + 4 + 12 by omega]
      omega

theorem recZ (n : ℕ) (hn : 8 ≤ n) : a n = a (n - 3) + a (n - 4) - a (n - 7) := by
  have h := rec7 (n - 8)
  rw [show n - 8 + 8 = n by omega, show n - 8 + 1 = n - 7 by omega,
    show n - 8 + 5 = n - 3 by omega, show n - 8 + 4 = n - 4 by omega] at h
  unfold a
  omega

theorem aval (k : ℕ) (hk : k < 21) :
    a k = (([1, 1, 5, 2, 7, 7, 10, 5, 13, 12, 13, 11, 18, 15, 19, 16, 21, 21, 24, 19, 27].getD k 0
      : ℕ) : ℤ) := by
  unfold a
  rw [val k hk]

theorem a0 : a 0 = 1 := by rw [aval 0 (by norm_num)]; rfl
theorem a1 : a 1 = 1 := by rw [aval 1 (by norm_num)]; rfl
theorem a2 : a 2 = 5 := by rw [aval 2 (by norm_num)]; rfl
theorem a3 : a 3 = 2 := by rw [aval 3 (by norm_num)]; rfl
theorem a4 : a 4 = 7 := by rw [aval 4 (by norm_num)]; rfl
theorem a5 : a 5 = 7 := by rw [aval 5 (by norm_num)]; rfl
theorem a6 : a 6 = 10 := by rw [aval 6 (by norm_num)]; rfl
theorem a7 : a 7 = 5 := by rw [aval 7 (by norm_num)]; rfl

open PowerSeries

theorem series :
    PowerSeries.mk (fun n => (a n : ℚ)) *
        ((1 - X) ^ 2 * (1 + X) * (1 + X ^ 2) * (1 + X + X ^ 2) : PowerSeries ℚ)
      = 1 + X + 5 * X ^ 2 + X ^ 3 + 5 * X ^ 4 + X ^ 5 + 3 * X ^ 6 - 3 * X ^ 7 := by
  let F := PowerSeries.mk (fun n => (a n : ℚ))
  change F * _ = _
  have poly : F * ((1 - X) ^ 2 * (1 + X) * (1 + X ^ 2) * (1 + X + X ^ 2))
      = F - F * X ^ 3 - F * X ^ 4 + F * X ^ 7 := by
    ring
  rw [poly, show (5 : ℚ⟦X⟧) * X ^ 2 = (5 : ℕ) • X ^ 2 by simp [nsmul_eq_mul],
    show (5 : ℚ⟦X⟧) * X ^ 4 = (5 : ℕ) • X ^ 4 by simp [nsmul_eq_mul],
    show (3 : ℚ⟦X⟧) * X ^ 6 = (3 : ℕ) • X ^ 6 by simp [nsmul_eq_mul],
    show (3 : ℚ⟦X⟧) * X ^ 7 = (3 : ℕ) • X ^ 7 by simp [nsmul_eq_mul]]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_one, coeff_X, coeff_X_pow, coeff_mul_X_pow', F,
    coeff_mk]
  simp only [nsmul_eq_mul]
  by_cases h : n < 8
  · interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7]
  · have hr := recZ n (by omega)
    simp only [if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_pos (show 7 ≤ n by omega), if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 7 by omega),
      mul_zero, add_zero, sub_zero]
    rw [hr]
    push_cast
    ring

end Rule109Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a267211.main := by
  refine ⟨?_, Rule109Proof.series⟩
  intro n hn
  rw [Rule109Proof.recZ n hn]
  push_cast
  ring

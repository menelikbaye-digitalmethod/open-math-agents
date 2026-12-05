import OMAStatements.S_oeis_a267610
/-!
# A267610: Rule 182 generating function over the rationals

Source: https://oeis.org/A267610
Credit: @ddanila

This proof targets @ppleskov’s merged GF-only statement. It works directly with
the statement's Rule 182 cells. Even cropped positions are ON; the OFF indicator
at odd position 2k+1 is the parity of choose(n+1,k+1), by Pascal's recurrence.
Counting the odd interior entries gives the OFF count directly in terms of
the statement’s A006046. The two endpoints supply the linear correction. Multiplication by (1−X)²
takes second differences, so two consecutive row counts prove the coefficient
identity in every degree from four onward.

Prior mathematics: Hwang, Janson and Tsai, arXiv:2210.10968, section 4.3,
Example 4.9, explicitly gives the cumulative identity. This formalizes known
mathematics; no first-discovery claim is made.
-/

open OMA.S_oeis_a267610 Finset PowerSeries
/-- Cells outside the light cone remain OFF. -/
lemma outside (n : ℕ) (x : ℤ) (h : x < -(n:ℤ) ∨ (n:ℤ) < x) : cell 182 n x = false := by
  induction n generalizing x with
  | zero => simp [cell, show x ≠ 0 by omega]
  | succ n ih =>
    simp (disch := omega) only [cell, ih]
    decide

lemma even_rule : ∀ c : Bool, ruleOut 182 true c true = true := by decide
lemma odd_rule : ∀ l r : Bool, ruleOut 182 l true r = !(xor l r) := by decide

/-- Even cells are ON. The odd-cell formula includes the OFF cell at each end
of the crop, corresponding to the two endpoint entries of the Pascal row. -/
lemma rows (n : ℕ) :
    (∀ (k : ℕ) (x : ℤ), k ≤ n → x=2*k-n → cell 182 n x = true) ∧
    (∀ (k : ℕ) (x : ℤ), k ≤ n+1 → x=2*k-n-1 → cell 182 n x = decide ((n+1).choose k % 2 = 0)) := by
  induction n with
  | zero => constructor <;> intro k x hk hx <;> subst x <;> interval_cases k <;> decide
  | succ n ih =>
    constructor <;> intro k x hk hx
    · rcases k with _ | k
      · simp (disch := omega) only [cell, outside, ih.1 0]; decide
      · by_cases h : k=n
        · simp (disch := omega) only [cell, outside, ih.1 k]; decide
        · simp (disch := omega) only [cell, ih.1 k, ih.1 (k+1), even_rule]
    · rcases k with _ | k
      · rw [outside _ _ (by omega)]; simp
      · by_cases h : k=n+1
        · subst k; rw [outside _ _ (by omega)]; simp
        · conv_rhs => rw [Nat.choose_succ_succ]
          simp (disch := omega) only [cell, ih.1 k, ih.2 k, ih.2 (k+1), odd_rule]
          rw [Bool.eq_iff_iff]
          simp
          omega

/-- Splitting a prefix into consecutive pairs. -/
lemma sum_pairs (f : ℕ → ℕ) (m : ℕ) :
    (∑ k ∈ range (2*m), f k) = ∑ k ∈ range m, (f (2*k)+f (2*k+1)) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.mul_succ, sum_range_succ, ih, Nat.add_assoc]

/-- Each interior odd position contributes once to the ON count or Pascal count.
The last even cell and the two endpoints of the Pascal row contribute three. -/
lemma row_count (n : ℕ) : onCount 182 n +
    ((range (n+2)).filter (fun k => Odd ((n+1).choose k))).card = 2*n+3 := by
  unfold onCount
  rw [sum_range_succ, sum_pairs, card_eq_sum_ones, sum_filter,
    sum_range_succ' _ (n+1), sum_range_succ]
  push_cast
  simp [(rows n).1 n _ le_rfl rfl, -sum_boole]
  rw [show ∀ u v : ℕ, u+1+(v+1+1)=u+v+3 by omega,
    ← sum_add_distrib, sum_congr rfl (g := fun _ => 2) ?_]
  · simp [Nat.mul_comm]
  · intro k hk
    have h := mem_range.mp hk
    simp (disch := omega) only [(rows n).2 (k+1), (rows n).1 k]
    simp [Nat.odd_iff]; split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a267610.main := by
  rw [mul_comm (X^2), mul_assoc, pow_two (1-X), mul_assoc, mul_assoc (1-X)]
  simp only [sub_mul, one_mul, mul_add, mul_one, pow_two, mul_assoc]
  ext n
  rcases n with _ | _ | _ | _ | n <;>
    simp [coeff_succ_X_mul, coeff_X]
  all_goals try decide +kernel
  have h := row_count (n+1)
  have j := row_count (n+2)
  qify at h j
  simp only [a,A006046,sum_range_succ]
  push_cast
  linarith

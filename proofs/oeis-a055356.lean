import OMAStatements.S_oeis_a055356
import Mathlib
open Finset

namespace OMA.A055356Proof

open OMA.S_oeis_a055356
open Polynomial

/-- Auxiliary differential-recurrence polynomials `Q(n, k)`:
`Q(0, k) = 1`, `Q(n + 1, k) = (1 + (n + k + 1) * X) * Q(n, k) + X * Q'(n, k)`. -/
private noncomputable def Q : ℕ → ℕ → Polynomial ℕ
  | 0, _ => 1
  | n + 1, k => (1 + C (n + k + 1) * X) * Q n k + X * derivative (Q n k)

private lemma T_zero_right (n : ℕ) : T n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => simp [T]
    | succ k => simp [T]

private lemma T_eq_zero_of_gt {n k : ℕ} (hk : n < k) : T n k = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => simp [T]; omega
    | succ j => simp [T]; omega

private lemma T_rec_all (n m : ℕ) (hn : 1 ≤ n) :
    T (n + 1) (m + 1) = (n - 1) * T n m + (m + 1) * T n (m + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_cases hle : m + 1 ≤ r + 2
  · simp [T, hle]
  · have h1 : T (r + 2) (m + 1) = 0 := T_eq_zero_of_gt (by omega)
    have h2 : T (r + 1) m = 0 := T_eq_zero_of_gt (by omega)
    have h3 : T (r + 1) (m + 1) = 0 := T_eq_zero_of_gt (by omega)
    rw [h1, h2, h3]; simp

private lemma coeff_rowPoly (n m : ℕ) :
    (rowPoly n).coeff m = T n (m + 1) := by
  unfold rowPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hle : m + 1 ≤ n
  · rw [sum_eq_single (m + 1)]
    · simp
    · intro k hk hne
      have hk' := mem_Icc.mp hk
      have : ¬(m = k - 1) := by omega
      simp [this]
    · intro hnot
      exfalso; apply hnot
      exact mem_Icc.mpr ⟨by omega, hle⟩
  · rw [T_eq_zero_of_gt (by omega)]
    refine sum_eq_zero fun k hk => ?_
    have hk' := mem_Icc.mp hk
    have : ¬(m = k - 1) := by omega
    simp [this]

private lemma rowPoly_two : rowPoly 2 = 1 := by
  ext m
  rw [coeff_rowPoly, coeff_one]
  cases m with
  | zero => decide
  | succ k =>
    simp only [show k + 1 ≠ 0 by omega, ↓reduceIte]
    by_cases h : k = 0
    · subst h; decide
    · exact T_eq_zero_of_gt (by omega)

private lemma rowPoly_succ (n : ℕ) (hn : 2 ≤ n) :
    rowPoly (n + 1) = (1 + C (n - 1) * X) * rowPoly n + X * derivative (rowPoly n) := by
  ext m
  rw [coeff_rowPoly, add_mul, one_mul, coeff_add, coeff_add, mul_assoc, coeff_C_mul]
  cases m with
  | zero =>
    rw [coeff_X_mul_zero, coeff_X_mul_zero, coeff_rowPoly, T_rec_all n 0 (by omega), T_zero_right]
    ring
  | succ m =>
    rw [coeff_X_mul, coeff_X_mul, coeff_derivative, coeff_rowPoly, coeff_rowPoly,
      T_rec_all n (m + 1) (by omega)]
    simp only [Nat.cast_id]
    ring

private lemma rowPoly_eq_Q (t : ℕ) : rowPoly (t + 2) = Q t 0 := by
  induction t with
  | zero => exact rowPoly_two
  | succ t ih =>
    rw [show t + 1 + 2 = (t + 2) + 1 by omega, rowPoly_succ (t + 2) (by omega), ih,
      show t + 2 - 1 = t + 1 by omega]
    simp only [Q, add_zero]

/-- Product-rule step for the differential operator `L_c(P) = (1 + c * X) * P + X * P'`:
applying `L_{n + k + 2}` to `X * Q(a, j) * Q(i, k - j)` where `a + i = n` yields
`X * (Q(a + 1, j) * Q(i, k - j) + Q(a, j) * Q(i + 1, k - j))`. -/
private lemma diff_step_term (a i j k : ℕ) (hjk : j ≤ k) :
    (1 + C (a + i + k + 2) * X) * (X * (Q a j * Q i (k - j))) +
      X * derivative (X * (Q a j * Q i (k - j))) =
    X * (Q (a + 1) j * Q i (k - j) + Q a j * Q (i + 1) (k - j)) := by
  have hQ1 : Q (a + 1) j = (1 + C (a + j + 1) * X) * Q a j + X * derivative (Q a j) := rfl
  have hQ2 : Q (i + 1) (k - j) =
      (1 + C (i + (k - j) + 1) * X) * Q i (k - j) + X * derivative (Q i (k - j)) := rfl
  have hsum : C (a + i + k + 2) = C (a + j + 1) + C (i + (k - j) + 1) := by
    rw [← map_add]; congr 1; omega
  rw [derivative_mul, derivative_X, one_mul, derivative_mul, hQ1, hQ2, hsum]
  ring

private lemma Q_rec (n : ℕ) : ∀ k : ℕ,
    Q (n + 1) k = Q n (k + 1) +
      X * ∑ i ∈ range (n + 1),
            ∑ j ∈ range (k + 1),
              C (Nat.choose n i) * Q (n - i) j * Q i (k - j) := by
  induction n with
  | zero =>
    intro k
    simp only [Q, zero_add, derivative_one, mul_zero, add_zero, mul_one,
      range_one, sum_singleton, Nat.sub_zero, Nat.choose_zero_right, map_one,
      sum_const, card_range, nsmul_eq_mul]
    rw [← map_natCast C (k + 1), Nat.cast_id]
    ring
  | succ n ih =>
    intro k
    have hQ : Q (n + 2) k = (1 + C (n + k + 2) * X) * Q (n + 1) k + X * derivative (Q (n + 1) k) := by
      simp only [Q, show n + 1 + k + 1 = n + k + 2 by omega]
    rw [hQ, ih k, mul_add, derivative_add, mul_add]
    have hfirst : (1 + C (n + k + 2) * X) * Q n (k + 1) + X * derivative (Q n (k + 1)) =
        Q (n + 1) (k + 1) := by
      simp only [Q, show n + (k + 1) + 1 = n + k + 2 by omega]
    rw [add_add_add_comm, hfirst]
    congr 1
    set c : ℕ := n + k + 2
    have hS : (1 + C c * X) *
        (X * ∑ i ∈ range (n + 1), ∑ j ∈ range (k + 1),
          C (Nat.choose n i) * Q (n - i) j * Q i (k - j)) +
      X * derivative (X * ∑ i ∈ range (n + 1), ∑ j ∈ range (k + 1),
          C (Nat.choose n i) * Q (n - i) j * Q i (k - j)) =
      X * ∑ i ∈ range (n + 1), ∑ j ∈ range (k + 1),
          C (Nat.choose n i) *
            (Q (n - i + 1) j * Q i (k - j) + Q (n - i) j * Q (i + 1) (k - j)) := by
      rw [mul_sum, mul_sum, map_sum, mul_sum, mul_sum,
        ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [mul_sum, mul_sum, map_sum, mul_sum,
        mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hc : c = (n - i) + i + k + 2 := by dsimp [c]; omega
      have hterm := diff_step_term (n - i) i j k hjk
      rw [← hc] at hterm
      have hC : ∀ p : Polynomial ℕ, derivative (X * (C (Nat.choose n i) * p)) =
          C (Nat.choose n i) * derivative (X * p) := by
        intro p
        rw [show X * (C (Nat.choose n i) * p) = C (Nat.choose n i) * (X * p) by ring,
          derivative_C_mul]
      calc (1 + C c * X) * (X * (C (Nat.choose n i) * Q (n - i) j * Q i (k - j))) +
            X * derivative (X * (C (Nat.choose n i) * Q (n - i) j * Q i (k - j)))
          = C (Nat.choose n i) *
              ((1 + C c * X) * (X * (Q (n - i) j * Q i (k - j))) +
                X * derivative (X * (Q (n - i) j * Q i (k - j)))) := by
            rw [mul_assoc (C (Nat.choose n i)), hC]; ring
        _ = C (Nat.choose n i) *
              (X * (Q (n - i + 1) j * Q i (k - j) + Q (n - i) j * Q (i + 1) (k - j))) := by
            rw [hterm]
        _ = X * (C (Nat.choose n i) *
              (Q (n - i + 1) j * Q i (k - j) + Q (n - i) j * Q (i + 1) (k - j))) := by
            ring
    rw [hS]
    congr 1
    rw [sum_comm]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [mul_add, ← mul_assoc]
    rw [sum_add_distrib, sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.sub_zero]
    have hsplit :
        ∑ i ∈ range (n + 1),
          C (Nat.choose (n + 1) (i + 1)) * Q (n + 1 - (i + 1)) j * Q (i + 1) (k - j) =
        (∑ i ∈ range (n + 1), C (Nat.choose n i) * Q (n - i) j * Q (i + 1) (k - j)) +
        (∑ i ∈ range (n + 1), C (Nat.choose n (i + 1)) * Q (n - i) j * Q (i + 1) (k - j)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.choose_succ_succ, map_add, Nat.succ_sub_succ_eq_sub]
      ring
    rw [hsplit]
    have hshift :
        ∑ i ∈ range (n + 1), C (Nat.choose n i) * Q (n - i + 1) j * Q i (k - j) =
        C 1 * Q (n + 1) j * Q 0 (k - j) +
        ∑ i ∈ range (n + 1), C (Nat.choose n (i + 1)) * Q (n - i) j * Q (i + 1) (k - j) := by
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.sub_zero]
      rw [add_comm]
      congr 1
      rw [sum_range_succ]
      simp only [Nat.choose_succ_self, map_zero, zero_mul, add_zero]
      refine sum_congr rfl fun i hi => ?_
      have hin : i < n := mem_range.mp hi
      rw [show n - (i + 1) + 1 = n - i by omega]
    rw [hshift]
    ring

private lemma R_eq_Q : ∀ n k : ℕ, R n k = Q n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    cases n with
    | zero => unfold R Q; rfl
    | succ m =>
      rw [R, Q_rec m k, Fin.sum_univ_eq_sum_range (fun i =>
        ∑ j ∈ range (k + 1), C (Nat.choose m i) * R (m - i) j * R i (k - j))]
      congr 1
      · exact ih m (by omega) (k + 1)
      · congr 1
        refine sum_congr rfl fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
        refine sum_congr rfl fun j _ => ?_
        rw [ih (m - i) (by omega) j, ih i (by omega) (k - j)]

theorem solve : ∀ n : ℕ, 1 < n → rowPoly n = R (n - 2) 0 := by
  intro n hn
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel, rowPoly_eq_Q, R_eq_Q]

end OMA.A055356Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a055356.main :=
  OMA.A055356Proof.solve

import OMAStatements.S_mo_490088
import Mathlib

/-!
Proof of the conjecture of MathOverflow question 490088: the in-place algorithm produces
OEIS A103239.

Let W_i(x) = Sum_{t>=0} nu_(i+1+t) x^t be the generating function of the entries from position
i + 1 on, after pass i. Pass i + 1 leaves position i + 1 alone and changes two neighbouring
later entries so that

  nu'_j - (i + 2) nu'_(j-1) = nu_j - nu_(j-1)        (`run_rel`),

which in terms of generating functions is

  (1 - x) W_i = (1 - (i + 2) x) (f_i + x W_(i+1)),    f_i = nu_(i+1) after pass i   (`W_rel`).

Starting from (1 - x) W_0 = 1 and applying this N times gives

  1 = Sum_{n<N} f_n x^n / (1-x)^n Product_{j=0..n} (1 - (j+2) x) + x^N (...)    (`unroll`),

so the numbers f_n satisfy the defining identity of A103239 coefficient by coefficient
(`isA_run`). The identity determines the sequence because its n-th term is x^n times a series
with constant term 1 (`isA_unique`), and the entry at position n is final after pass n - 1
(`run_add`).

Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
-/

namespace OMA.S_mo_490088

open Finset PowerSeries

lemma acc_of_le (i : ℕ) (nu : ℕ → ℕ) : ∀ j : ℕ, j ≤ i → acc i nu j = 0
  | 0, _ => rfl
  | j + 1, h => by rw [acc, if_pos h]

lemma acc_succ (i : ℕ) (nu : ℕ → ℕ) (j : ℕ) (h : i < j + 1) :
    acc i nu (j + 1) = acc i nu j + i * (nu j + acc i nu j) := by
  rw [acc, if_neg (by omega)]

lemma run_succ_apply (i j : ℕ) : run (i + 1) j = run i j + acc (i + 1) (run i) j := rfl

/-- Pass `i + 1` does not touch the positions up to `i + 1`. -/
lemma run_succ_of_le (i j : ℕ) (h : j ≤ i + 1) : run (i + 1) j = run i j := by
  rw [run_succ_apply, acc_of_le _ _ j h, Nat.add_zero]

lemma run_add (d i j : ℕ) (h : j ≤ i + 1) : run (i + d) j = run i j := by
  induction d with
  | zero => rfl
  | succ d ih => rw [← Nat.add_assoc, run_succ_of_le _ _ (by omega), ih]

/-- The effect of pass `I + 1` on two neighbouring entries. -/
lemma run_rel (I t : ℕ) :
    (run (I + 1) (I + 2 + t) : ℚ) - ((I : ℚ) + 2) * (run (I + 1) (I + 1 + t) : ℚ) =
      (run I (I + 2 + t) : ℚ) - (run I (I + 1 + t) : ℚ) := by
  have h1 : run (I + 1) (I + 2 + t) = run I (I + 2 + t) +
      (acc (I + 1) (run I) (I + 1 + t) +
        (I + 1) * (run I (I + 1 + t) + acc (I + 1) (run I) (I + 1 + t))) := by
    rw [run_succ_apply, show I + 2 + t = (I + 1 + t) + 1 from by omega,
      acc_succ _ _ _ (by omega)]
  have h2 : run (I + 1) (I + 1 + t) =
      run I (I + 1 + t) + acc (I + 1) (run I) (I + 1 + t) := run_succ_apply _ _
  rw [h1, h2]
  push_cast
  ring

/-- The entries of the vector after pass `i`, from position `i + 1` on. -/
noncomputable def W (i : ℕ) : PowerSeries ℚ := PowerSeries.mk fun t => (run i (i + 1 + t) : ℚ)

lemma W_rel (I : ℕ) :
    (1 - X) * W I =
      (1 - C ((I : ℚ) + 2) * X) * (C (run I (I + 1) : ℚ) + X * W (I + 1)) := by
  have h1 : W (I + 1) - C ((I : ℚ) + 2) * PowerSeries.mk (fun t => (run (I + 1) (I + 1 + t) : ℚ)) =
      PowerSeries.mk (fun t => (run I (I + 2 + t) : ℚ)) - W I := by
    ext t
    simp only [W, map_sub, coeff_C_mul, coeff_mk]
    rw [show I + 1 + 1 + t = I + 2 + t from by omega]
    exact run_rel I t
  have h2 : PowerSeries.mk (fun t => (run (I + 1) (I + 1 + t) : ℚ)) =
      C (run I (I + 1) : ℚ) + X * W (I + 1) := by
    ext t
    cases t with
    | zero =>
      simp only [W, map_add, coeff_mk, coeff_zero_C, coeff_zero_X_mul, add_zero]
      rw [run_succ_of_le I (I + 1) le_rfl]
    | succ t =>
      simp only [W, map_add, coeff_mk, coeff_succ_X_mul, coeff_C, Nat.succ_ne_zero, if_false,
        zero_add]
      rw [show I + 1 + (t + 1) = I + 1 + 1 + t from by omega]
  have h3 : W I = C (run I (I + 1) : ℚ) +
      X * PowerSeries.mk (fun t => (run I (I + 2 + t) : ℚ)) := by
    ext t
    cases t with
    | zero =>
      simp only [W, map_add, coeff_mk, coeff_zero_C, coeff_zero_X_mul, add_zero]
    | succ t =>
      simp only [W, map_add, coeff_mk, coeff_succ_X_mul, coeff_C, Nat.succ_ne_zero, if_false,
        zero_add]
      rw [show I + 1 + (t + 1) = I + 2 + t from by omega]
  linear_combination (-X) * h1 - (C ((I : ℚ) + 2) * X) * h2 + h3

/-- The common factor of the terms from index `N` on. -/
noncomputable def B (N : ℕ) : PowerSeries ℚ :=
  X ^ N * ((1 - X)⁻¹) ^ N * ∏ j ∈ range N, (1 - C ((j : ℚ) + 2) * X)

lemma term_eq (n : ℕ) : term n = B n * (1 - C ((n : ℚ) + 2) * X) := by
  unfold term B
  rw [prod_range_succ]
  ring

lemma inv_mul : ((1 : PowerSeries ℚ) - X)⁻¹ * (1 - X) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

lemma B_succ (N : ℕ) : B (N + 1) * (1 - X) = B N * (1 - C ((N : ℚ) + 2) * X) * X := by
  unfold B
  rw [prod_range_succ, pow_succ, pow_succ]
  linear_combination (X ^ N * ((1 - X)⁻¹) ^ N * (∏ j ∈ range N, (1 - C ((j : ℚ) + 2) * X)) *
    (1 - C ((N : ℚ) + 2) * X) * X) * inv_mul

lemma W_zero : (1 - X) * W 0 = 1 := by
  ext n
  cases n with
  | zero => simp [W, run, sub_mul]
  | succ n => simp [W, run, sub_mul, coeff_succ_X_mul]

/-- The defining identity with a remainder, after `N` passes. -/
lemma unroll (N : ℕ) :
    (1 : PowerSeries ℚ) =
      ∑ n ∈ range N, C (run n (n + 1) : ℚ) * term n + B N * ((1 - X) * W N) := by
  induction N with
  | zero => simp [B, W_zero]
  | succ N ih =>
    have hB := B_succ N
    have hW := W_rel N
    rw [sum_range_succ, term_eq]
    calc (1 : PowerSeries ℚ)
        = ∑ n ∈ range N, C (run n (n + 1) : ℚ) * term n + B N * ((1 - X) * W N) := ih
      _ = _ := by
        rw [hW]
        linear_combination (-(W (N + 1))) * hB

lemma isA_run : IsA103239 (fun n => (run n (n + 1) : ℚ)) := by
  intro N
  show coeff N (∑ n ∈ range (N + 1), C (run n (n + 1) : ℚ) * term n) = _
  have h := unroll (N + 1)
  have hsum : ∑ n ∈ range (N + 1), C (run n (n + 1) : ℚ) * term n =
      1 - B (N + 1) * ((1 - X) * W (N + 1)) := by
    rw [eq_sub_iff_add_eq]; exact h.symm
  have hz : coeff N (B (N + 1) * ((1 - X) * W (N + 1))) = 0 := by
    unfold B
    rw [mul_assoc, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  rw [hsum, map_sub, coeff_one, hz, sub_zero]

lemma coeff_term_self (n : ℕ) : coeff n (term n) = 1 := by
  unfold term
  rw [mul_assoc, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_prod]
  simp

/-- The defining identity determines the sequence. -/
lemma isA_unique (a : ℕ → ℚ) (ha : IsA103239 a) : ∀ n : ℕ, a n = (run n (n + 1) : ℚ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := ha n
    have h2 := isA_run n
    rw [map_sum, sum_range_succ] at h1 h2
    simp only [coeff_C_mul, coeff_term_self, mul_one] at h1 h2
    have hs : ∑ k ∈ range n, a k * coeff n (term k) =
        ∑ k ∈ range n, (run k (k + 1) : ℚ) * coeff n (term k) :=
      sum_congr rfl (fun k hk => by rw [ih k (mem_range.mp hk)])
    linarith

end OMA.S_mo_490088

open OMA.S_mo_490088 in
theorem OMA.solution : type_of% @OMA.S_mo_490088.main := by
  refine ⟨?_, isA_run⟩
  intro a ha m n hn hnm
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = p + 1 + d := ⟨m - (p + 1), by omega⟩
  rw [show p + 1 + d - 1 = p + d from by omega, run_add d p (p + 1) le_rfl,
    Nat.add_sub_cancel, isA_unique a ha p]

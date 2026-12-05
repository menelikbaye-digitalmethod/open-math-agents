import OMAStatements.S_oeis_a094262
import Mathlib

namespace OMA.P_oeis_a094262

open OMA.S_oeis_a094262 Polynomial

theorem fwd_sub (k : ℕ) : ∀ (f g : ℕ → ℤ) (m : ℕ),
    fwd k (fun x => f x - g x) m = fwd k f m - fwd k g m := by
  induction k with
  | zero => intro f g m; rfl
  | succ k ih =>
    intro f g m
    show fwd k (fun x => (f (x + 1) - g (x + 1)) - (f x - g x)) m = fwd k _ m - fwd k _ m
    rw [show (fun x => (f (x + 1) - g (x + 1)) - (f x - g x)) =
      (fun x => (f (x + 1) - f x) - (g (x + 1) - g x)) from funext fun x => by ring]
    exact ih _ _ m

theorem fwd_add (k : ℕ) : ∀ (f g : ℕ → ℤ) (m : ℕ),
    fwd k (fun x => f x + g x) m = fwd k f m + fwd k g m := by
  induction k with
  | zero => intro f g m; rfl
  | succ k ih =>
    intro f g m
    show fwd k (fun x => (f (x + 1) + g (x + 1)) - (f x + g x)) m = fwd k _ m + fwd k _ m
    rw [show (fun x => (f (x + 1) + g (x + 1)) - (f x + g x)) =
      (fun x => (f (x + 1) - f x) + (g (x + 1) - g x)) from funext fun x => by ring]
    exact ih _ _ m

theorem fwd_shift (k : ℕ) : ∀ (g : ℕ → ℤ) (m : ℕ), fwd k (fun x => g (x + 1)) m = fwd k g (m + 1) := by
  induction k with
  | zero => intro g m; rfl
  | succ k ih =>
    intro g m
    exact ih (fun x => g (x + 1) - g x) m

theorem fwd_succ' (k : ℕ) (g : ℕ → ℤ) (m : ℕ) : fwd (k + 1) g m = fwd k g (m + 1) - fwd k g m := by
  show fwd k (fun x => g (x + 1) - g x) m = _
  rw [fwd_sub, fwd_shift]

theorem fwd_up (k : ℕ) (g : ℕ → ℤ) (m : ℕ) : fwd k g (m + 1) = fwd k g m + fwd (k + 1) g m := by
  rw [fwd_succ']; ring

theorem fwd_const (k : ℕ) (c : ℤ) (m : ℕ) : fwd (k + 1) (fun _ => c) m = 0 := by
  induction k generalizing m with
  | zero => show c - c = 0; ring
  | succ k ih => rw [fwd_succ', ih, ih]; ring

theorem fwd_mul (a : ℤ) (k : ℕ) : ∀ (h : ℕ → ℤ) (m : ℕ),
    fwd (k + 1) (fun x => ((x : ℤ) + a) * h x) m =
      ((m : ℤ) + a) * fwd (k + 1) h m + ((k : ℤ) + 1) * fwd k h (m + 1) := by
  induction k with
  | zero =>
    intro h m
    show (((m + 1 : ℕ) : ℤ) + a) * h (m + 1) - ((m : ℤ) + a) * h m =
      ((m : ℤ) + a) * (h (m + 1) - h m) + ((0 : ℕ) + 1 : ℤ) * h (m + 1)
    push_cast; ring
  | succ k ih =>
    intro h m
    show fwd (k + 1) (fun x : ℕ => (((x + 1 : ℕ) : ℤ) + a) * h (x + 1) - ((x : ℤ) + a) * h x) m = _
    rw [show (fun x : ℕ => (((x + 1 : ℕ) : ℤ) + a) * h (x + 1) - ((x : ℤ) + a) * h x) =
      (fun x : ℕ => ((x : ℤ) + a) * (h (x + 1) - h x) + h (x + 1)) from funext fun x => by push_cast; ring]
    rw [fwd_add, ih, fwd_shift]
    show ((m : ℤ) + a) * fwd (k + 2) h m + ((k : ℤ) + 1) * fwd (k + 1) h (m + 1) + fwd (k + 1) h (m + 1) =
      ((m : ℤ) + a) * fwd (k + 2) h m + (((k + 1 : ℕ) : ℤ) + 1) * fwd (k + 1) h (m + 1)
    push_cast; ring

theorem s2_zero_of_lt (n : ℕ) : ∀ k : ℕ, n < k → stirling2 n k = 0 := by
  induction n with
  | zero => intro k hk; obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; rfl
  | succ n ih =>
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    show (j + 1) * stirling2 n (j + 1) + stirling2 n j = 0
    rw [ih (j + 1) (by omega), ih j (by omega)]; simp

theorem s2_self (n : ℕ) : stirling2 n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (n + 1) * stirling2 n (n + 1) + stirling2 n n = 1
    rw [ih, s2_zero_of_lt n (n + 1) (by omega)]; simp

theorem s2_one (n : ℕ) : stirling2 (n + 1) 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stirling2, ih]; simp [stirling2]

/-- d n i : the i-th forward difference of the n-th diagonal at 0. -/
def d (n i : ℕ) : ℤ := fwd i (diag n) 0

theorem diag_step (n m : ℕ) : diag (n + 1) (m + 1) - diag (n + 1) m = ((m : ℤ) + 2) * diag n (m + 1) := by
  unfold diag
  rw [show m + 1 + (n + 1) = (m + n + 1) + 1 by omega, stirling2]
  rw [show m + (n + 1) = m + n + 1 by omega, show m + 1 + n = m + n + 1 by omega]
  push_cast; ring

theorem d_rec3 (n j : ℕ) :
    d (n + 1) (j + 2) = ((j : ℤ) + 3) * d n (j + 2) + 2 * ((j : ℤ) + 2) * d n (j + 1) + ((j : ℤ) + 1) * d n j := by
  unfold d
  show fwd (j + 1) (fun m => diag (n + 1) (m + 1) - diag (n + 1) m) 0 = _
  rw [show (fun m : ℕ => diag (n + 1) (m + 1) - diag (n + 1) m) = (fun m : ℕ => ((m : ℤ) + 2) * diag n (m + 1))
    from funext fun m => diag_step n m]
  rw [fwd_mul, fwd_shift, fwd_shift, fwd_up j _ 1, fwd_up j _ 0, fwd_up (j + 1) _ 0]
  push_cast; ring

theorem d_rec2 (n : ℕ) : d (n + 1) 1 = 2 * d n 1 + 2 * d n 0 := by
  unfold d
  show diag (n + 1) (0 + 1) - diag (n + 1) 0 = _
  rw [diag_step]
  show ((0 : ℕ) + 2 : ℤ) * diag n 1 = 2 * (diag n (0 + 1) - diag n 0) + 2 * diag n 0
  push_cast; ring

theorem d_zero (n : ℕ) : d (n + 1) 0 = 1 := by
  show ((stirling2 (0 + (n + 1)) (0 + 1) : ℕ) : ℤ) = 1
  rw [show 0 + (n + 1) = n + 1 by omega, s2_one]; rfl

theorem d_one_row (i : ℕ) : d 1 (i + 1) = 0 := by
  unfold d
  rw [show diag 1 = fun _ => (1 : ℤ) from funext fun m => by
    unfold diag; rw [s2_self]; rfl]
  exact fwd_const i 1 0

theorem d_vanish (n : ℕ) : ∀ i : ℕ, 2 * n + 1 ≤ i → d (n + 1) i = 0 := by
  induction n with
  | zero => intro i hi; obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩; exact d_one_row j
  | succ n ih =>
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    rw [d_rec3, ih j (by omega), ih (j + 1) (by omega), ih (j + 2) (by omega)]; ring


theorem T_eq (n k : ℕ) : T (n + 1) k = if k = 0 then 0 else d (n + 1) (k - 1) := by
  unfold T
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases h1 : k ≤ 2 * (n + 1) - 1
    · rw [if_pos ⟨by omega, h1⟩, if_neg h0]; rfl
    · rw [if_neg (by omega), if_neg h0, d_vanish n (k - 1) (by omega)]

theorem T_zero (n : ℕ) : T (n + 1) 0 = 0 := by rw [T_eq]; simp

theorem T_out (n k : ℕ) (h : 2 * n + 2 ≤ k) : T (n + 1) k = 0 := by
  unfold T; rw [if_neg (by omega)]

theorem T_rec3 (n k : ℕ) : T (n + 2) (k + 3) = ((k : ℤ) + 3) * T (n + 1) (k + 3) +
    2 * ((k : ℤ) + 2) * T (n + 1) (k + 2) + ((k : ℤ) + 1) * T (n + 1) (k + 1) := by
  rw [T_eq (n + 1), T_eq n, T_eq n, T_eq n]
  simp only [show k + 3 ≠ 0 by omega, show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, if_false]
  rw [show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, d_rec3]

theorem T_rec2 (n : ℕ) : T (n + 2) 2 = 2 * T (n + 1) 2 + 2 * T (n + 1) 1 := by
  rw [T_eq (n + 1), T_eq n, T_eq n]; simp only [show (2 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 0 by omega, if_false]
  exact d_rec2 (n + 1)

theorem T_rec1 (n : ℕ) : T (n + 2) 1 = T (n + 1) 1 := by
  rw [T_eq (n + 1), T_eq n]; simp only [show (1 : ℕ) ≠ 0 by omega, if_false, Nat.sub_self, d_zero]

theorem coeff_P (n k : ℕ) : (P n).coeff k = C (T (n + 1) k) * X ^ (2 * n + 1 - k) := by
  unfold P u z
  rw [finsetSum_coeff]
  have : ∀ j ∈ Finset.Icc 1 (2 * n + 1),
      ((T (n + 1) j : Polynomial (Polynomial ℤ)) * (C X : Polynomial (Polynomial ℤ)) ^ (2 * n + 1 - j) * X ^ j).coeff k =
        if k = j then C (T (n + 1) j) * X ^ (2 * n + 1 - j) else 0 := by
    intro j _
    rw [← C_eq_intCast, ← C_eq_intCast, ← C_pow, ← C_mul, coeff_C_mul_X_pow, Int.cast_id]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_Icc] at h
    by_cases h0 : k = 0
    · subst h0; rw [T_zero]; simp
    · rw [T_out n k (by omega)]; simp

theorem key (t : ℤ) (e e' : ℕ) (h : t = 0 ∨ e = e') :
    (C t : Polynomial ℤ) * X ^ e = C t * X ^ e' := by
  rcases h with h | h
  · subst h; simp
  · rw [h]


theorem R_eq (p : Polynomial (Polynomial ℤ)) : R p = C (X ^ 2) * (X ^ 1 * derivative p) +
    C (2 * X) * (X ^ 2 * derivative p) + X ^ 3 * derivative p := by
  unfold R u z; simp only [map_mul, map_pow, map_ofNat]; ring

theorem exp_fix (n k j : ℕ) (t : ℤ) (ht : 2 * n + 1 < k → t = 0)
    (e : ℕ) (he : k ≤ 2 * n + 1 → 2 * n + 1 - k + j = e) :
    (C t : Polynomial ℤ) * X ^ (2 * n + 1 - k) * X ^ j = C t * X ^ e := by
  rw [mul_assoc, ← pow_add]
  apply key
  by_cases h : k ≤ 2 * n + 1
  · right; exact he h
  · left; exact ht (by omega)

theorem step (n : ℕ) : R (P n) = P (n + 1) := by
  refine Polynomial.ext fun K => ?_
  rw [R_eq]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow_mul']
  rcases K with _ | _ | _ | k
  · simp [coeff_P, T_zero]
  · simp only [show (1 : ℕ) ≤ 0 + 1 by omega, show ¬ (2 : ℕ) ≤ 0 + 1 by omega,
      show ¬ (3 : ℕ) ≤ 0 + 1 by omega, if_true, if_false, coeff_derivative, coeff_P]
    rw [show 0 + 1 - 1 = 0 by omega, show 2 * (n + 1) + 1 - (0 + 1) = 2 * n + 1 + 1 by omega,
      show 2 * n + 1 - (0 + 1) = 2 * n by omega, T_rec1]
    push_cast; ring
  · simp only [show (1 : ℕ) ≤ 0 + 1 + 1 by omega, show (2 : ℕ) ≤ 0 + 1 + 1 by omega,
      show ¬ (3 : ℕ) ≤ 0 + 1 + 1 by omega, if_true, if_false, coeff_derivative, coeff_P]
    rw [show 0 + 1 + 1 - 1 = 1 by omega, show 0 + 1 + 1 - 2 = 0 by omega,
      show 2 * (n + 1) + 1 - (0 + 1 + 1) = 2 * n + 1 by omega, show 2 * n + 1 - (0 + 1) = 2 * n by omega,
      show 1 + 1 = 2 by omega]
    have e1 := exp_fix n 2 2 (T (n + 1) 2) (fun h => T_out n 2 (by omega)) (2 * n + 1) (by omega)
    have hrec : (C (T (n + 2) 2) : Polynomial ℤ) = 2 * C (T (n + 1) 2) + 2 * C (T (n + 1) 1) := by
      rw [T_rec2]; simp only [map_add, map_mul, map_ofNat]
    linear_combination (2 : Polynomial ℤ) * e1 - X ^ (2 * n + 1) * hrec
  · simp only [show (1 : ℕ) ≤ k + 1 + 1 + 1 by omega, show (2 : ℕ) ≤ k + 1 + 1 + 1 by omega,
      show (3 : ℕ) ≤ k + 1 + 1 + 1 by omega, if_true, coeff_derivative, coeff_P]
    rw [show k + 1 + 1 + 1 - 1 = k + 2 by omega, show k + 1 + 1 + 1 - 2 = k + 1 by omega,
      show k + 1 + 1 + 1 - 3 = k by omega,
      show 2 * (n + 1) + 1 - (k + 1 + 1 + 1) = 2 * n - k by omega,
      show 2 * n + 1 - (k + 1) = 2 * n - k by omega]
    have e1 := exp_fix n (k + 2 + 1) 2 (T (n + 1) (k + 2 + 1)) (fun h => T_out n _ (by omega)) (2 * n - k)
      (by omega)
    have e2 := exp_fix n (k + 1 + 1) 1 (T (n + 1) (k + 1 + 1)) (fun h => T_out n _ (by omega)) (2 * n - k)
      (by omega)
    have hrec : (C (T (n + 2) (k + 3)) : Polynomial ℤ) = ((k : Polynomial ℤ) + 3) * C (T (n + 1) (k + 3)) +
        2 * ((k : Polynomial ℤ) + 2) * C (T (n + 1) (k + 2)) + ((k : Polynomial ℤ) + 1) * C (T (n + 1) (k + 1)) := by
      rw [T_rec3]; simp only [map_add, map_mul, map_ofNat, map_natCast, map_one]
    simp only [pow_one] at e2
    rw [show 2 * n + 1 - (k + 2 + 1) = 2 * n - (k + 2) by omega] at e1
    rw [show 2 * n + 1 - (k + 1 + 1) = 2 * n - (k + 1) by omega] at e2
    push_cast
    linear_combination ((k : Polynomial ℤ) + 3) * e1 + 2 * ((k : Polynomial ℤ) + 2) * e2 - X ^ (2 * n - k) * hrec

theorem P_zero_eq : P 0 = z := by
  unfold P
  rw [show 2 * 0 + 1 = 1 by omega, Finset.Icc_self, Finset.sum_singleton]
  have h : T (0 + 1) 1 = 1 := by decide
  rw [h]; simp

end OMA.P_oeis_a094262

theorem OMA.solution : type_of% @OMA.S_oeis_a094262.main :=
  ⟨OMA.P_oeis_a094262.P_zero_eq, OMA.P_oeis_a094262.step⟩

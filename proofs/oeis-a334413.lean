import OMAStatements.S_oeis_a334413
import Mathlib

/-!
Proof of the two claims of A334413. Writing A(m) = A101803(m) and e = m*sqrt5 - m - 2A(m), which
lies in [-1, 1), the value A(3m + 2A(m) + j) is 2m + A(m) + c_j for the small j and c_j of the
block of mu(a(m)); this is a linear inequality in sqrt5 and e*(sqrt5 - 2), and the one boundary
case is excluded by the irrationality of sqrt5. Hence mu maps the prefix of length m of a onto
the prefix of length 3m + 2A(m). Since 101 and 10101 are palindromes, mu commutes with reversal,
so mu(S n) = S (n + 3); with the first three letters of a this makes every S n a prefix of a,
and the iterates of mu from 1 are the words S (3k).
-/

namespace OMA.P_oeis_a334413

open OMA.S_oeis_a334413 Real

theorem x_sq : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem x_lo : (2.236 : ℝ) < √5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem x_hi : √5 < (2.2361 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The error term of A101803 at m with candidate value k. -/
noncomputable def err (m : ℕ) (k : ℤ) : ℝ := (m : ℝ) * √5 - m - 2 * k

theorem A_eq (m : ℕ) (k : ℤ) (h1 : -1 ≤ err m k) (h2 : err m k < 1) : A101803 m = k := by
  unfold A101803 err at *
  rw [round_eq, Int.floor_eq_iff]
  unfold goldenRatio
  constructor <;> linarith

theorem A_spec (m : ℕ) : -1 ≤ err m (A101803 m) ∧ err m (A101803 m) < 1 := by
  unfold err A101803
  rw [round_eq]
  have h1 := Int.floor_le ((m : ℝ) * (goldenRatio - 1) + 1 / 2)
  have h2 := Int.lt_floor_add_one ((m : ℝ) * (goldenRatio - 1) + 1 / 2)
  unfold goldenRatio at h1 h2
  constructor <;> linarith

theorem A_nonneg (m : ℕ) : 0 ≤ A101803 m := by
  have h := (A_spec m).2
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold err at h
  have : (-1 : ℝ) < A101803 m := by nlinarith [x_lo]
  have : (-1 : ℤ) < A101803 m := by exact_mod_cast this
  omega

theorem err_ne (m : ℕ) (k : ℤ) : err m k ≠ 2 - √5 := by
  intro h
  unfold err at h
  have hirr : Irrational √5 := by
    have := Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
    simpa using this
  rw [irrational_iff_ne_rational] at hirr
  apply hirr ((m : ℤ) + 2 + 2 * k) ((m : ℤ) + 1) (by omega)
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  push_cast
  field_simp
  linarith


theorem err_succ (m : ℕ) (k : ℤ) : err (m + 1) k = err m k + √5 - 1 := by
  unfold err; push_cast; ring

theorem err_succ' (m : ℕ) (k : ℤ) : err (m + 1) (k + 1) = err m k + √5 - 3 := by
  unfold err; push_cast; ring

theorem A_succ_zero (m : ℕ) (h : err m (A101803 m) < 2 - √5) : A101803 (m + 1) = A101803 m := by
  have := A_spec m
  apply A_eq <;> rw [err_succ] <;> linarith [x_lo, x_hi]

theorem A_succ_one (m : ℕ) (h : 2 - √5 ≤ err m (A101803 m)) :
    A101803 (m + 1) = A101803 m + 1 := by
  have := A_spec m
  apply A_eq <;> rw [err_succ'] <;> linarith [x_lo, x_hi]

/-- The start of the image block of letter m. -/
noncomputable def Ln (m : ℕ) : ℕ := 3 * m + 2 * (A101803 m).toNat

theorem toNat_cast (m : ℕ) : (((A101803 m).toNat : ℕ) : ℝ) = (A101803 m : ℝ) := by
  have h : (((A101803 m).toNat : ℕ) : ℤ) = A101803 m := Int.toNat_of_nonneg (A_nonneg m)
  exact_mod_cast h

theorem err_block (m j : ℕ) (c : ℤ) :
    err (Ln m + j) (2 * m + A101803 m + c) =
      -(err m (A101803 m) * (√5 - 2)) + j * (√5 - 1) - 2 * c := by
  unfold err Ln
  push_cast
  rw [toNat_cast]
  linear_combination (m : ℝ) * x_sq

theorem A_block (m j : ℕ) (c : ℤ)
    (h1 : -1 ≤ -(err m (A101803 m) * (√5 - 2)) + j * (√5 - 1) - 2 * c)
    (h2 : -(err m (A101803 m) * (√5 - 2)) + j * (√5 - 1) - 2 * c < 1) :
    A101803 (Ln m + j) = 2 * m + A101803 m + c := by
  apply A_eq <;> rw [err_block] <;> assumption

theorem y_lo (m : ℕ) : -(√5 - 2) ≤ err m (A101803 m) * (√5 - 2) := by
  have := A_spec m
  nlinarith [x_lo]

theorem y_hi (m : ℕ) : err m (A101803 m) * (√5 - 2) < √5 - 2 := by
  have := A_spec m
  nlinarith [x_lo]

theorem y_lo' (m : ℕ) (h : 2 - √5 ≤ err m (A101803 m)) :
    4 * √5 - 9 < err m (A101803 m) * (√5 - 2) := by
  have h' : 2 - √5 < err m (A101803 m) := lt_of_le_of_ne h (Ne.symm (err_ne _ _))
  nlinarith [x_lo, x_sq]

/-- The letters of the block of m when a m = 0. -/
theorem block_zero (m : ℕ) (h : err m (A101803 m) < 2 - √5) :
    a m = 0 ∧ Ln (m + 1) = Ln m + 3 ∧ a (Ln m) = 1 ∧ a (Ln m + 1) = 0 ∧ a (Ln m + 2) = 1 := by
  have h0 := A_succ_zero m h
  have y1 := y_lo m
  have y2 := y_hi m
  have e0 : A101803 (Ln m + 0) = 2 * m + A101803 m + 0 := by
    apply A_block <;> push_cast <;> linarith [x_lo, x_hi]
  have e1 : A101803 (Ln m + 1) = 2 * m + A101803 m + 1 := by
    apply A_block <;> push_cast <;> linarith [x_lo, x_hi]
  have e2 : A101803 (Ln m + 2) = 2 * m + A101803 m + 1 := by
    apply A_block <;> push_cast <;> linarith [x_lo, x_hi]
  have e3 : A101803 (Ln m + 3) = 2 * m + A101803 m + 2 := by
    apply A_block <;> push_cast <;> linarith [x_lo, x_hi]
  simp only [Nat.add_zero] at e0
  refine ⟨by simp [a, h0], ?_, ?_, ?_, ?_⟩
  · unfold Ln; rw [h0]; ring
  · unfold a; rw [e1, e0]; ring
  · unfold a; rw [e2, e1]; ring
  · unfold a; rw [show Ln m + 2 + 1 = Ln m + 3 by ring, e3, e2]; ring

/-- The letters of the block of m when a m = 1. -/
theorem block_one (m : ℕ) (h : 2 - √5 ≤ err m (A101803 m)) :
    a m = 1 ∧ Ln (m + 1) = Ln m + 5 ∧ a (Ln m) = 1 ∧ a (Ln m + 1) = 0 ∧ a (Ln m + 2) = 1 ∧
      a (Ln m + 3) = 0 ∧ a (Ln m + 4) = 1 := by
  have h0 := A_succ_one m h
  have y1 := y_lo' m h
  have y2 := y_hi m
  have e0 : A101803 (Ln m + 0) = 2 * m + A101803 m + 0 := by
    apply A_block <;> push_cast <;> linarith [x_lo, x_hi]
  have e1 : A101803 (Ln m + 1) = 2 * m + A101803 m + 1 := by
    apply A_block <;> push_cast <;> linarith [x_lo, x_hi]
  have e2 : A101803 (Ln m + 2) = 2 * m + A101803 m + 1 := by
    apply A_block <;> push_cast <;> linarith [x_lo, x_hi]
  have e3 : A101803 (Ln m + 3) = 2 * m + A101803 m + 2 := by
    apply A_block <;> push_cast <;> linarith [x_lo, x_hi]
  have e4 : A101803 (Ln m + 4) = 2 * m + A101803 m + 2 := by
    apply A_block <;> push_cast <;> linarith [x_lo, x_hi]
  have e5 : A101803 (Ln m + 5) = 2 * m + A101803 m + 3 := by
    apply A_block <;> push_cast <;> linarith [x_lo, x_hi]
  simp only [Nat.add_zero] at e0
  have hn : 0 ≤ A101803 m := A_nonneg m
  refine ⟨by simp [a, h0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Ln; rw [h0]; omega
  · unfold a; rw [e1, e0]; ring
  · unfold a; rw [e2, e1]; ring
  · unfold a; rw [show Ln m + 2 + 1 = Ln m + 3 by ring, e3, e2]; ring
  · unfold a; rw [show Ln m + 3 + 1 = Ln m + 4 by ring, e4, e3]; ring
  · unfold a; rw [show Ln m + 4 + 1 = Ln m + 5 by ring, e5, e4]; ring

theorem Ln_zero : Ln 0 = 0 := by
  have : A101803 0 = 0 := by simp [A101803]
  simp [Ln, this]

/-- The prefix of length n of a. -/
noncomputable def pre (n : ℕ) : List ℤ := (List.range n).map a

theorem pre_mu (m : ℕ) : (pre m).flatMap mu = pre (Ln m) := by
  induction m with
  | zero => simp [pre, Ln_zero]
  | succ m ih =>
    unfold pre at *
    rw [List.range_succ, List.map_append, List.flatMap_append, ih]
    rcases lt_or_ge (err m (A101803 m)) (2 - √5) with h | h
    · obtain ⟨h0, hL, h1, h2, h3⟩ := block_zero m h
      rw [hL, List.range_add, List.map_append]
      simp [List.range_succ, mu, h0, h1, h2, h3]
    · obtain ⟨h0, hL, h1, h2, h3, h4, h5⟩ := block_one m h
      rw [hL, List.range_add, List.map_append]
      simp [List.range_succ, mu, h0, h1, h2, h3, h4, h5]

theorem mu_rev (w : List ℤ) : w.reverse.flatMap mu = (w.flatMap mu).reverse := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hc : (mu c).reverse = mu c := by unfold mu; split_ifs <;> rfl
    simp [List.flatMap_append, ih, List.reverse_append, hc]

theorem mu_S (n : ℕ) : (S n).flatMap mu = S (n + 3) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => decide
    | 1, _ => decide
    | n + 2, ih =>
      rw [S, List.flatMap_append, ih (n + 1) (by omega), mu_rev, ih n (by omega)]
      rfl

theorem a0 : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 1 := by
  have h0 : A101803 0 = 0 := by simp [A101803]
  have h1 : A101803 1 = 1 := by
    apply A_eq <;> unfold err <;> push_cast <;> linarith [x_lo, x_hi]
  have h2 : A101803 2 = 1 := by
    apply A_eq <;> unfold err <;> push_cast <;> linarith [x_lo, x_hi]
  have h3 : A101803 3 = 2 := by
    apply A_eq <;> unfold err <;> push_cast <;> linarith [x_lo, x_hi]
  simp [a, h0, h1, h2, h3]

theorem S_pre (n : ℕ) : ∃ p, S n = pre p := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨h0, h1, h2⟩ := a0
    match n, ih with
    | 0, _ => exact ⟨1, by simp [S, pre, h0]⟩
    | 1, _ => exact ⟨2, by simp [S, pre, List.range_succ, h0, h1]⟩
    | 2, _ => exact ⟨3, by simp [S, pre, List.range_succ, h0, h1, h2]⟩
    | n + 3, ih =>
      obtain ⟨p, hp⟩ := ih n (by omega)
      exact ⟨Ln p, by rw [← mu_S, hp, pre_mu]⟩

theorem S_len (n : ℕ) : n + 1 ≤ (S n).length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [S]
    | 1, _ => simp [S]
    | n + 2, ih =>
      have := ih n (by omega)
      have := ih (n + 1) (by omega)
      simp only [S, List.length_append, List.length_reverse]
      omega

theorem iter_S (k : ℕ) : iter k = S (3 * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, ih, mu_S, Nat.mul_succ]

theorem S_get (n i : ℕ) (h : i < n + 1) : (S n)[i]? = some (a i) := by
  obtain ⟨p, hp⟩ := S_pre n
  have hl := S_len n
  rw [hp] at hl ⊢
  unfold pre at hl ⊢
  simp at hl
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

end OMA.P_oeis_a334413

theorem OMA.solution : type_of% @OMA.S_oeis_a334413.main := by
  refine ⟨fun i => ⟨i, fun n hn => OMA.P_oeis_a334413.S_get n i (by omega)⟩,
    fun i => ⟨i, fun k hk => ?_⟩⟩
  rw [OMA.P_oeis_a334413.iter_S]
  exact OMA.P_oeis_a334413.S_get _ i (by omega)

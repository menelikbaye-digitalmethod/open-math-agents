import OMAStatements.S_oeis_a360145
import Mathlib
-- Problem oeis-a360145 (Schott: middle column of the reverse pyramid), shorter proof
-- Credit: @yongukpark
-- Proof: unfold the pyramid into 3^m walks; T(n,k) = 3^m n - e m 0 with e the sum of |x| over endpoints,
-- and the Euler identity for e plus the reflection identity walks = s give e m 0 = 2 * A132894(m).

namespace OMA.A360145Proof

open OMA.S_oeis_a360145

def e : ℕ → ℤ → ℤ
  | 0, i => if 0 ≤ i then i else -i
  | m + 1, i => e m (i - 1) + e m i + e m (i + 1)

def s : ℕ → ℤ → ℤ
  | 0, i => if 0 < i then 1 else if i = 0 then 0 else -1
  | m + 1, i => s m (i - 1) + s m i + s m (i + 1)

theorem s_neg (m : ℕ) : ∀ i, s m (-i) = -s m i := by
  induction m with
  | zero => intro i; simp only [s]; split_ifs <;> omega
  | succ m ih =>
    intro i
    simp only [s]
    rw [show -i - 1 = -(i + 1) by ring, show -i + 1 = -(i - 1) by ring, ih, ih, ih]
    ring

theorem e_euler (m : ℕ) : ∀ i,
    e (m + 1) i = i * s (m + 1) i + (m + 1) * (s m (i + 1) - s m (i - 1)) := by
  induction m with
  | zero => intro i; simp only [e, s]; split_ifs <;> push_cast <;> omega
  | succ m ih =>
    intro i
    have h1 := ih (i - 1)
    have h3 := ih (i + 1)
    simp only [sub_add_cancel, add_sub_cancel_right] at h1 h3
    rw [e, h1, ih, h3]
    simp only [s, sub_add_cancel, add_sub_cancel_right]
    push_cast
    ring

theorem walks_eq (m : ℕ) : ∀ h : ℕ, (walks m h : ℤ) = s m (h + 1) := by
  induction m with
  | zero => intro h; simp only [walks, s]; split_ifs <;> omega
  | succ m ih =>
    intro h
    cases h with
    | zero =>
      have := s_neg m 0
      rw [neg_zero] at this
      simp only [walks, s]
      push_cast
      rw [ih, ih]
      norm_num
      linarith
    | succ h =>
      simp only [walks, s]
      push_cast
      rw [ih, ih, ih]
      push_cast
      ring_nf

theorem horizontal_eq (m : ℕ) : ∀ h, horizontal (m + 1) h = (m + 1) * walks m h := by
  induction m with
  | zero => intro h; cases h <;> simp [horizontal, walks]
  | succ m ih => intro h; cases h <;> rw [horizontal] <;> simp only [ih, walks] <;> ring

theorem row_eq (n : ℕ) (m : ℕ) : ∀ i : ℤ, i.natAbs + m ≤ n →
    (row n m i : ℤ) = 3 ^ m * n - e m i := by
  induction m with
  | zero => intro i hi; simp only [row, e]; split_ifs <;> omega
  | succ m ih =>
    intro i hi
    simp only [row, e]
    push_cast
    rw [ih _ (by omega), ih _ (by omega), ih _ (by omega)]
    ring

end OMA.A360145Proof

open OMA.A360145Proof OMA.S_oeis_a360145 in
theorem OMA.solution : type_of% @OMA.S_oeis_a360145.main := by
  intro n k hk1 hkn
  have h1 := row_eq n (k - 1) 0 (by simp only [Int.natAbs_zero]; omega)
  have h2 : e (k - 1) 0 = 2 * (horizontal (k - 1) 0 : ℤ) := by
    rcases k with _ | _ | m
    · omega
    · simp [e, horizontal]
    · rw [Nat.add_sub_cancel, e_euler, zero_sub, s_neg, horizontal_eq]
      push_cast
      rw [walks_eq]
      ring
  refine Nat.eq_sub_of_add_eq ?_
  exact_mod_cast (by linarith : (row n (k - 1) 0 : ℤ) + 2 * (horizontal (k - 1) 0 : ℤ) =
    3 ^ (k - 1) * (n : ℤ))

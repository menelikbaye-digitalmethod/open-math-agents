import OMAStatements.S_oeis_a293013
import Mathlib

/-!
In `ZMod k`, `C(x, i) * m.descFactorial i = x.descFactorial i * C(m, i)` and `x.descFactorial i`
is the descending Pochhammer polynomial evaluated at `x`, so replacing `n + k` by `n` in the
binomial coefficient does not change the term. For `i ≤ n` the arguments of the falling factorials
also agree modulo `k`; for `i > n`, `C(n, i) = 0`.
-/

namespace OeisA293013Short
open Finset

lemma dF (k m i : ℕ) :
    (m.descFactorial i : ZMod k) = (descPochhammer (ZMod k) i).eval (m : ZMod k) :=
  (descPochhammer_eval_eq_descFactorial _ _ _).symm

lemma key (n k i m : ℕ) :
    ((n + k).choose i * m.descFactorial i : ZMod k) = n.choose i * m.descFactorial i := by
  have e : ∀ x : ℕ, (x.choose i * m.descFactorial i : ZMod k) = x.descFactorial i * m.choose i := by
    intro x; simp only [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  rw [e, e, dF, dF]; simp

end OeisA293013Short

open Finset OeisA293013Short in
theorem OMA.solution : type_of% @OMA.S_oeis_a293013.main := by
  intro n k _
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold OMA.S_oeis_a293013.a
  push_cast
  rw [sum_subset (range_mono (by omega : n + 1 ≤ n + k + 1)) fun i _ h => ?_]
  swap
  · simp [Nat.choose_eq_zero_of_lt (by simpa using h : n < i)]
  refine sum_congr rfl fun i _ => ?_
  rw [key]
  rcases lt_or_ge n i with h | h
  · simp [Nat.choose_eq_zero_of_lt h]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rcases i with _ | j
  · simp
  rw [dF, dF, show j + 1 + r + k - (j + 1) = r + k by omega, show j + 1 + r - (j + 1) = r by omega,
    show (j + 1 + r + k) * (r + k) + (j + 1) - 1 = (j + 1 + r + k) * (r + k) + j by omega,
    show (j + 1 + r) * r + (j + 1) - 1 = (j + 1 + r) * r + j by omega]
  simp

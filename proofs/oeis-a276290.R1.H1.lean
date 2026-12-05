import OMAReductions.R_oeis_a276290_R1
import Mathlib

-- Step oeis-a276290.R1.H1: hypothesis H1 of reduction oeis-a276290.R1

/-!
Every value of an orbit that reaches `3` before it is a multiple of `3`: if `T y` is a multiple
of `3` then `y` is even (for odd `y`, `(3 y + 1) / 2 ≡ 2 (mod 3)`) and `y = 2 T y`. Since
`3 * q + 1` is not a multiple of `3`, its orbit never reaches `3`.
-/

namespace OMAa276290H1

open OMA.S_oeis_a276290

lemma three_dvd_of_iter (k : ℕ) : ∀ y, T^[k] y = 3 → 3 ∣ y := by
  induction k with
  | zero => intro y h; simp at h; omega
  | succ k ih =>
    intro y h
    rw [Function.iterate_succ_apply] at h
    have h3 := ih (T y) h
    unfold T at h3
    split_ifs at h3 <;> omega

end OMAa276290H1

open OMAa276290H1 in
theorem OMA.solution : OMA.R_oeis_a276290_R1.H1 := by
  unfold OMA.R_oeis_a276290_R1.H1
  intro q _ _ k h
  have := three_dvd_of_iter k _ h
  omega

import OMAStatements.S_oeis_a245943
import Mathlib

namespace OMA.S_oeis_a245943

theorem ceil_shift (b t : ℤ) : ⌈((b+2*t : ℤ) : ℚ) / 2⌉ = ⌈(b : ℚ) / 2⌉ + t := by
  have he : ((b+2*t : ℤ) : ℚ) / 2 = (b : ℚ) / 2 + (t : ℚ) := by push_cast; ring
  rw [he, Int.ceil_add_intCast]

theorem step_shift (a b x t : ℤ) : step a (b+2*t) (x+2*t) = step a b x + 2*t := by
  unfold step
  have he : (x+2*t)%2=x%2 := by omega
  rw [he, ceil_shift]
  split <;> omega

theorem iter_shift (a b x t : ℤ) (k : ℕ) :
    (step a (b+2*t))^[k] (x+2*t) = (step a b)^[k] x + 2*t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_shift]

theorem row_shift (a b t : ℤ) (r L : ℕ) : RowLen a b r L ↔ RowLen a (b+2*t) r L := by
  have hm : (b+2*t)%2=b%2 := by omega
  have hs : start (b+2*t) r = start b r + 2*t := by simp [start,hm]; ring
  have hh : halt a (b+2*t) = halt a b + 2*t := by simp [halt,hm]; ring
  unfold RowLen
  rw [hs, hh]
  simp only [iter_shift]
  constructor <;> intro h <;> rcases h with ⟨h0,h1,h2⟩ <;> refine ⟨h0, by omega, ?_⟩
  · intro j hj1 hj2 heq; apply h2 j hj1 hj2; omega
  · intro j hj1 hj2 heq; apply h2 j hj1 hj2; omega


end OMA.S_oeis_a245943

open OMA.S_oeis_a245943

theorem OMA.solution : type_of% @OMA.S_oeis_a245943.main := by
  intro a b b' h r hr L
  have hshift : b' = b + 2*((b'-b)/2) := by omega
  rw [hshift]
  exact row_shift a b ((b'-b)/2) r L
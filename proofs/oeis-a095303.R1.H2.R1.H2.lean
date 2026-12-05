import OMAReductions.R_oeis_a095303_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a095303_R1_H2_R1.H2 := fun x y m _ ⟨r, hr⟩ hc h => by
  have e := congrArg (Nat.cast : ℕ → ZMod 8) h
  have s : (y : ZMod 8) ^ 2 = 1 := by subst hr; push_cast; generalize (r : ZMod 8) = R; revert R; decide
  push_cast at e
  obtain ⟨j, rfl | rfl⟩ := m.even_or_odd'
  · rw [pow_mul, s, one_pow] at e; revert e; generalize (x : ZMod 8) = X; revert X; decide
  · have t : (y : ZMod 8) ≠ 7 := fun t => hc.resolve_right (by simp) (by rw [← ZMod.val_natCast, t]; rfl)
    rw [pow_succ (y : ZMod 8), pow_mul, s, one_pow, one_mul] at e
    revert e t s; generalize (y : ZMod 8) = Y; generalize (x : ZMod 8) = X; revert X Y; decide

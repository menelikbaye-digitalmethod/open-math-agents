import OMAReductions.R_oeis_a095303_R1_H2_R1
import Mathlib

/-! For even `y` and `m ≥ 2`, `4 ∣ y^m`, so `y^m + 2 ≡ 2 (mod 4)`, which is not a square. -/

theorem OMA.solution : OMA.R_oeis_a095303_R1_H2_R1.H1 := by
  intro x y m _ ⟨t, ht⟩ hm h
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  have h4 : y ^ (j + 2) = 4 * (t ^ 2 * y ^ j) := by rw [ht, pow_add]; ring
  rw [h4] at h
  generalize t ^ 2 * y ^ j = k at h
  have hz := congrArg (Nat.cast : ℕ → ZMod 4) h
  push_cast at hz
  generalize (x : ZMod 4) = X at hz
  generalize (k : ZMod 4) = K at hz
  revert X K hz
  decide

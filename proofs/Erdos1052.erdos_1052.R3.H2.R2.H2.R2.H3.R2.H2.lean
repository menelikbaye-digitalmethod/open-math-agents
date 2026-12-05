import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H2

For `p % 3 = 2` we have `p ^ 2 % 3 = 1`, so for odd `e = 2 k + 1` we get `p ^ e % 3 = 2`,
hence `3 ∣ 1 + p ^ e`.
-/

-- pow_mod_three_of_one and the mod-3 computation are adapted from Lexovian's merged
-- proofs/Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H1.lean (first conjunct of that H1).
private lemma pow_mod_three_of_one (x k : ℕ) (hx : x % 3 = 1) : x ^ k % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hx]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2.H2 := by
  intro p e hp he
  obtain ⟨k, hk⟩ := he
  have hsq : (p ^ 2) % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp]
  have hpe : p ^ e % 3 = 2 := by
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, pow_mod_three_of_one _ _ hsq, hp]
  omega

import OMAReductions.R_arxiv_1801_04770_R1_H2_R1
import Mathlib

/-! Modulo `8`: an odd base satisfies `A^2 = 1`, so `A^n = A` for odd `n`; the product becomes
`(a - 2)(b - 2)`, an odd residue `≠ 1`, while odd squares are `1 (mod 8)`. -/

lemma OMA.A1801.odd_pow8 (a n : ℕ) (ha : a % 2 = 1) (hn : Odd n) : ((a : ZMod 8)) ^ n = a := by
  obtain ⟨d, rfl⟩ : ∃ d, a = 2 * d + 1 := ⟨a / 2, by omega⟩
  obtain ⟨m, rfl⟩ := hn
  push_cast
  have hsq : ∀ D : ZMod 8, (2 * D + 1) ^ 2 = 1 := by decide
  rw [pow_succ, pow_mul, hsq, one_pow, one_mul]

theorem OMA.solution : OMA.R_arxiv_1801_04770_R1_H2_R1.H2 := by
  intro a b n x ha2 hab _ _ ha hb hn h8 h
  have hz := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at hz
  rw [OMA.A1801.odd_pow8 a n ha hn, OMA.A1801.odd_pow8 b n hb hn] at hz
  have hr : ((a : ZMod 8) - 2) * ((b : ZMod 8) - 2) = (((a - 2) * (b - 2) % 8 : ℕ) : ZMod 8) := by
    rw [ZMod.natCast_mod]
    push_cast [Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 2 ≤ b by omega)]
    ring
  rw [hr] at hz
  have hodd : (a - 2) * (b - 2) % 2 = 1 := by
    have : Odd ((a - 2) * (b - 2)) :=
      Odd.mul (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))
    exact Nat.odd_iff.mp this
  have hc : (a - 2) * (b - 2) % 8 = 3 ∨ (a - 2) * (b - 2) % 8 = 5 ∨ (a - 2) * (b - 2) % 8 = 7 := by
    generalize (a - 2) * (b - 2) = P at hodd h8 ⊢
    omega
  generalize (x : ZMod 8) = X at hz
  rcases hc with e | e | e <;> rw [e] at hz <;> revert X hz <;> decide

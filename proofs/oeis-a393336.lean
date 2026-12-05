import OMAStatements.S_oeis_a393336

-- The original bit-pair proof is due to @bnb9001.
-- Starting from 1001 (of weight zero), prepend 01 or 10 in little-endian order.
-- Each pair changes the weight by one, independently of its starting position.
open OMA.S_oeis_a393336

private def Reach (z : ℤ) := ∃ n ≠ 0, ∀ p, weight (Nat.digits 2 n) p = z

private theorem reachNext {z} (b : ℕ) (hb : b < 2) (h : Reach z) :
    Reach (if b = 0 then z + 1 else z - 1) := by
  obtain ⟨n, hn, h⟩ := h
  refine ⟨b + 2 * (1 - b + 2*n), by omega, fun p => ?_⟩
  rw [Nat.digits_add 2 (by decide) b _ hb (by omega),
    Nat.digits_add 2 (by decide) (1-b) n (by omega) (Or.inr hn)]
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals simp [weight, h] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a393336.main := by
  intro z
  have h : Reach z := by
    induction z using Int.induction_on with
    | zero =>
      refine ⟨9, by decide, fun p => ?_⟩
      rw [show Nat.digits 2 9 = [1,0,0,1] by decide +kernel]
      simp [weight] <;> omega
    | succ i h => exact reachNext 0 (by decide) h
    | pred i h => exact reachNext 1 (by decide) h
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, by simpa [a, hn] using h 1⟩

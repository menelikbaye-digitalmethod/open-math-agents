import OMAStatements.S_mo_54288

open OMA.S_mo_54288

private def shells (i : ℕ) : Bool := decide (i.sqrt % 2 = 0)

private def initialRoad : Road
  | .ofNat i => shells i
  | .negSucc i => !shells i

private theorem half_count (n : ℕ) : centeredCount initialRoad n = n := by
  have pair (i : ℕ) :
      (initialRoad (i : ℤ)).toNat + (initialRoad (-(i : ℤ)-1)).toNat = 1 := by
    rw [show -(i : ℤ)-1 = Int.negSucc i by omega]
    change (shells i).toNat + (!shells i).toNat = 1
    cases shells i <;> decide
  simp [centeredCount, pair]

private theorem initial_blocks (b : Bool) (length : ℕ) (bound : ℤ) :
    ∃ start : ℤ, bound < start ∧
      ∀ x : ℤ, start ≤ x → x < start + length → initialRoad x = b := by
  let k := 2 * (bound.natAbs + length + 1) + (if b then 0 else 1)
  have parity : decide (k % 2 = 0) = b := by cases b <;> simp [k]
  have size : bound.natAbs + length < k := by cases b <;> simp [k] <;> omega
  have hk : 1 ≤ k := by omega
  have large : k ≤ k^2 := by nlinarith [Nat.mul_le_mul_left k hk]
  refine ⟨(k^2 : ℕ), ?_, ?_⟩
  · have a : bound ≤ (bound.natAbs : ℤ) := Int.le_natAbs
    exact lt_of_le_of_lt a (by exact_mod_cast (show bound.natAbs < k^2 by omega))
  · intro x lo hi
    have xpos : 0 ≤ x := le_trans (by positivity) lo
    lift x to ℕ using xpos
    have lower : k^2 ≤ x := by exact_mod_cast lo
    have upper : x < k^2 + length := by exact_mod_cast hi
    have upperShell : x < (k+1)^2 := by
      rw [show (k+1)^2 = k^2 + (k+k+1) by ring]
      omega
    have root : x.sqrt = k := (Nat.eq_sqrt'.2 ⟨lower, upperShell⟩).symm
    change decide (x.sqrt % 2 = 0) = b
    simpa [root] using parity

private theorem constant_step (s : Road) (coin : ℤ → Bool) (x : ℤ) (b : Bool)
    (left : s (x-1) = b) (mid : s x = b) (right : s (x+1) = b) :
    step s coin x = b := by
  have e : x-1+1 = x := by omega
  cases b <;> simp [step, moves, e, left, mid, right]

private theorem blocks (coins : Coins) (t : ℕ) (b : Bool) (length : ℕ) (bound : ℤ) :
    ∃ start : ℤ, bound < start ∧
      ∀ x : ℤ, start ≤ x → x < start + length → evolution initialRoad coins t x = b := by
  induction t generalizing length bound with
  | zero => exact initial_blocks b length bound
  | succ t ih =>
    obtain ⟨a, ha, h⟩ := ih (length+2) bound
    refine ⟨a+1, by omega, ?_⟩
    intro x h₁ h₂
    apply constant_step
    · apply h <;> omega
    · apply h <;> omega
    · apply h <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_54288.main :=
  ⟨initialRoad, half_count, blocks⟩

import OMAStatements.S_oeis_a332446

-- A087808 doubles on even arguments and adds one on odd ones; for p = 8k+3 both p+1 and 2p
-- reduce to 4 A087808(k) + 4. The sum of the divisors of a prime p is p + 1.
open OMA.S_oeis_a332446

theorem OMA.solution : type_of% @OMA.S_oeis_a332446.main := fun p hp _ => ⟨hp.pos, by
  have e (n) : A087808 (2*n) = 2*A087808 n ∧ A087808 (2*n+1) = A087808 n + 1 := by
    constructor <;> rw [A087808] <;> simp [Nat.mul_add_div]; rintro rfl; simp [A087808]
  simp [hp, e, show p + 1 = 2*(2*(2*(p/8)+1)) by omega, show 2*p = 2*(2*(2*(2*(p/8))+1)+1) by omega]
  ring⟩

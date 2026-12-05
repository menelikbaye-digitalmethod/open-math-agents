import OMAStatements.S_oeis_a306431

/-!
# Reduction R1 for oeis-a306431

`x ∣ 1 + ∑_{k=1}^{x-1} k ^ (x - 1)` is the Giuga condition. Split by whether `x` is
squarefree. `H1` (non-squarefree `x` never satisfy it) is the classical easy half: if
`p ^ 2 ∣ x`, the sum modulo `p` is `(x / p)` copies of a full residue sum, hence `0`, so
`G x ≡ 1 [MOD p]`. `H2` is the squarefree case, the open core of Giuga's conjecture.
-/

namespace OMA.R_oeis_a306431_R1

open OMA.S_oeis_a306431

/-- Non-squarefree `x` never divide `G x`. -/
def H1 : Prop :=
  ∀ x : ℕ, 1 < x → ¬ Squarefree x → ¬ x ∣ G x

/-- The squarefree case. -/
def H2 : Prop :=
  ∀ x : ℕ, 1 < x → Squarefree x → x ∣ G x → x.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306431.main := by
  intro h1 h2 x hx hd
  by_cases hsq : Squarefree x
  · exact h2 x hx hsq hd
  · exact absurd hd (h1 x hx hsq)

end OMA.R_oeis_a306431_R1

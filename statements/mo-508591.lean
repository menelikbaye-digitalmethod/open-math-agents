import Mathlib.Computability.RE

namespace OMA.S_mo_508591

/-- Runs the program with Gödel number `e` on input zero. -/
def evalZero (e : ℕ) : Part ℕ :=
  (Denumerable.ofNat Nat.Partrec.Code e).eval 0

/-- In the proposition from MathOverflow question 508591, a partial computable
function agrees with evaluation at zero wherever that evaluation terminates.
A total computable change of index then gives equality of partial values,
including their domains of definition. -/
theorem main : ∀ h : ℕ → Part ℕ, Partrec h →
    (∀ e v, v ∈ evalZero e → v ∈ h e) →
    ∃ s : ℕ → ℕ, Computable s ∧ ∀ e, h (s e) = evalZero e := by
  sorry

end OMA.S_mo_508591

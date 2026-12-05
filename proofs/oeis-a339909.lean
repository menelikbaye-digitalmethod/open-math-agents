import OMAStatements.S_oeis_a339909
import Mathlib

/-!
# A339909: Carmichael numbers k for which bigomega(phi(k)) < bigomega(k-1), where bigomega gives the number of prime divisors, counted with multiplicity.: the statement is false

The claim fails at the single instance (0,2). Every quantity in it is given by an
explicit, computable definition, so both sides can simply be evaluated at (0,2); they do not
satisfy the claimed relation, which refutes the universally quantified statement.

The proof specializes the claim to that instance and lets Lean evaluate it (`decide`).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a339909.main) := by
  intro h
  -- the claim specialized to (0,2)
  have hk := h 0 2
  -- evaluating both sides shows this instance is false
  revert hk
  decide

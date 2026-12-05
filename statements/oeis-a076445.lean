import Mathlib

/-!
# A076445: The smaller of a pair of powerful numbers (A001694) that differ by 2.

Source: https://oeis.org/A076445
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A076445 (Jud McCranie, Oct 15 2002), first sentence of
the comment: Erdos conjectured that there aren't three consecutive powerful numbers

Conventions:
* The sequence has offset 1 (data 25, 70225, 130576327, 189750625, 512706121225, 13837575261123,
  99612037019889, 1385331749802025, 3743165875258953025, 10114032809617941274225,
  8905398244301708746029223, 27328112908421802064005625, ...).
* A powerful number (A001694) is a positive integer m such that p^2 divides m for every prime p
  dividing m (1 is powerful); this is the predicate `Powerful`. The conjecture says that no three
  consecutive integers n, n+1, n+2 are all powerful.
-/

namespace OMA.S_oeis_a076445

/-- m is powerful (A001694). -/
def Powerful (m : ℕ) : Prop := 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

/-- The conjecture recorded in A076445. -/
theorem main : ¬ ∃ n : ℕ, Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) := by
  sorry

end OMA.S_oeis_a076445

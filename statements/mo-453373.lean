import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace OMA.S_mo_453373

def powerResidue (a p n : ℕ) : ℕ := a ^ n % p

def isPeriod (a p q r : ℕ) : Prop :=
  ∀ n, powerResidue a p (n + r) % q = powerResidue a p n % q

def carryCondition (a p q r : ℕ) : Prop :=
  let b := powerResidue a p r
  b % q = 1 ∧ ∀ j < orderOf (a : ZMod p), q ∣ (b * powerResidue a p j) / p

/-- A finite carry criterion for each shift. When the powers visit all nonzero
residues, exactly the multiples of the multiplicative order are periods. A proper
collapse is possible for a smaller orbit. -/
theorem main :
    (∀ a p q : ℕ, p.Prime → q.Prime → p ≠ q → a % p ≠ 0 →
      (∀ r, isPeriod a p q r ↔ carryCondition a p q r) ∧
      ((∀ x, 0 < x → x < p → ∃ n, powerResidue a p n = x) →
        ∀ r, isPeriod a p q r ↔ orderOf (a : ZMod p) ∣ r)) ∧
    (orderOf (3 : ZMod 13) = 3 ∧ isPeriod 3 13 2 1) := by
  sorry

end OMA.S_mo_453373

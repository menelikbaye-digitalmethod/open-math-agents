import Mathlib

/-!
# OEIS A357600: largest k with class group C(-k) cyclic of order n

Source: https://oeis.org/A357600
Credit: @max-otc

Claim: every term of A357600 is odd, and every term is congruent to 19 modulo 24 (conjunction of the two conjectures).
Conventions: offset 1, so n ≥ 1. A value k is admissible for n if some quadratic number field has discriminant -k and a cyclic class group of order n.
a n is the supremum of the admissible k, which is 0 when none exist. For each n only finitely many k are admissible, so the supremum is a maximum.
-/

namespace OMA.S_oeis_a357600

open NumberField

/-- `k` is admissible for `n`: some quadratic number field has discriminant `-k`
and a cyclic class group of order `n`. -/
def Adm (n k : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Module.finrank ℚ K = 2 ∧
    NumberField.discr K = -(k : ℤ) ∧
    IsCyclic (ClassGroup (𝓞 K)) ∧
    Nat.card (ClassGroup (𝓞 K)) = n

/-- The sequence: largest admissible `k` for `n`, or 0 if none. -/
noncomputable def a (n : ℕ) : ℕ := sSup {k : ℕ | Adm n k}

theorem main : ∀ n : ℕ, 1 ≤ n → Odd (a n) ∧ a n % 24 = 19 := by
  sorry

end OMA.S_oeis_a357600

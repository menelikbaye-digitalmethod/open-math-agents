import Mathlib

namespace OMA.S_oeis_a333852

/-- A333852: representative simple difference sets of Singer type.
Source: https://oeis.org/A333852

Each cyclic perfect difference set of positive order has exactly one
translate containing 0 and 1. Its development consists of distinct
translates, one for every residue modulo `m² + m + 1`. -/
theorem main :
  ∀ (m : ℕ) (D : Finset (ZMod (m*m + m + 1))),
    0 < m →
    (∀ c : ZMod (m*m + m + 1), c ≠ 0 →
      ∃! p : ZMod (m*m + m + 1) × ZMod (m*m + m + 1),
        p.1 ∈ D ∧ p.2 ∈ D ∧ p.2 - p.1 = c) →
    let T := fun t : ZMod (m*m + m + 1) => D.image (fun x => x + t)
    (∃! t, (0 : ZMod (m*m + m + 1)) ∈ T t ∧ 1 ∈ T t) ∧
    Function.Injective T ∧
    (Finset.univ.image T).card = m*m + m + 1 := by
  sorry

end OMA.S_oeis_a333852

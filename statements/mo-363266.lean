import Mathlib

/-!
# Class number of the number fields defined by x^n - x^(n-1) - ... - 1

Source: https://mathoverflow.net/questions/363266
Credit: @max-otc

Claim: for every n ≥ 1, the number field A_n = ℚ[x]/(f_n), with f_n(x) = x^n - ∑_{i<n} x^i, has class number one.
Convention: A_n is modelled as any number field K with a generator α (ℚ⟮α⟯ = ⊤) that is a root of f_n.
Since f_n is irreducible, this is exactly the field A_n. n starts at 1.
Not stated here: the computational evidence (n ≤ 16, and n ≤ 30 under GRH).
-/

namespace OMA.S_mo_363266

open Polynomial

/-- The polynomial f_n(x) = x^n - ∑_{i=0}^{n-1} x^i over ℚ. -/
noncomputable def f (n : ℕ) : ℚ[X] := X ^ n - ∑ i ∈ Finset.range n, X ^ i

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ (K : Type) [Field K] [NumberField K] (α : K),
    aeval α (f n) = 0 → IntermediateField.adjoin ℚ {α} = ⊤ →
    NumberField.classNumber K = 1 := by
  sorry

end OMA.S_mo_363266

import Mathlib

/-! Source: https://mathoverflow.net/questions/218623 -/

namespace OMA.S_mo_218623

/-- The signed inclusion–exclusion table indexed by least common multiples.
At each step all equal indices are combined before the next divisor is processed. -/
noncomputable def lcmTable (xs : List ℕ) : ℕ →₀ ℤ :=
  xs.foldr (fun a table => table - table.mapDomain (Nat.lcm a)) (Finsupp.single 1 1)

/-- Read the density from the signed table, omitting the empty subset contribution. -/
noncomputable def density (xs : List ℕ) : ℚ :=
  1 - (lcmTable xs).sum (fun d c => (c : ℚ) / d)

/-- The finite density inclusion–exclusion sum can be computed by retaining one signed coefficient per distinct least common multiple. -/
theorem main : ∀ xs : List ℕ,
  density xs =
    1 - (xs.sublists'.map fun ys =>
      (-1 : ℚ) ^ ys.length / ((ys.foldr Nat.lcm 1 : ℕ) : ℚ)).sum := by sorry

end OMA.S_mo_218623

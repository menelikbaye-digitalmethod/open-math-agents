import Mathlib

/-!
# OEIS A253603: smallest m with A253581(m) = n

Source: https://oeis.org/A253603
Credit: Sudharsan Rajendiran

A252867: a(n) = n for n ≤ 2, otherwise the smallest number not occurring earlier having in its binary
representation at least one bit in common with a(n-2) but none with a(n-1). A253581(n) =
A252867(n) AND A252867(n+2) (bitwise). A253603(n) is the smallest m with A253581(m) = n, and the
entry conjectures that it is defined for all n, i.e. every natural number n occurs in A253581.

Conventions: A252867 is 0-based, built as a list seeded [0, 1, 2]; bitwise AND is &&& on ℕ.
-/

namespace OMA.S_oeis_a253603

/-- The next term of A252867 after the list L. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ L ∧ m &&& L.dropLast.getLastD 0 ≠ 0 ∧ m &&& L.getLastD 0 = 0}

/-- The first k + 3 terms of A252867. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [0, 1, 2]
  | k + 1 => tab k ++ [next (tab k)]

/-- A252867(k), 0-based. -/
noncomputable def E (k : ℕ) : ℕ := (tab k).getD k 0

/-- A253581(m) = A252867(m) AND A252867(m+2). -/
noncomputable def c (m : ℕ) : ℕ := E m &&& E (m + 2)

theorem main : ∀ n : ℕ, ∃ m : ℕ, c m = n := by
  sorry

end OMA.S_oeis_a253603

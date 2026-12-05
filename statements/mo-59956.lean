import Mathlib

/-!
# "Consecutive" irreducible polynomials

Source: https://mathoverflow.net/questions/59956
Credit: @JeremyDevs

Question (MathOverflow 59956, 2011). If `P ∈ ℤ[X]` is a polynomial of degree `2`, then for any
integer `m` at least one of `P - (m+1), ..., P - (m+4)` is irreducible in `ℤ[X]`. The asker
believes a much stronger property holds: for any degree `d ≥ 2` and length `l ≥ 1` there is a
constant `C(d,l)` such that for any `P ∈ ℤ[X]` of degree `d`, in any interval
`I = {m+1, ..., m+C(d,l)}` there is a subinterval `I' = {m+j+1, ..., m+j+l}` with
`j + l ≤ C(d,l)` such that `P - a` is irreducible in `ℤ[X]` for any `a ∈ I'`. Is that property
known to be true?

`main` states the property.

Conventions:
* Degree `d` is `P.natDegree = d`; `j` is a natural number; irreducibility is `Irreducible` in
  `ℤ[X]`, as in the source.
-/

namespace OMA.S_mo_59956

open Polynomial in
/-- For `d ≥ 2` and `l ≥ 1` there is `C` such that for every `P ∈ ℤ[X]` of degree `d`, every
interval of `C` consecutive integers contains `l` consecutive integers `a` with `P - a`
irreducible. -/
theorem main : ∀ d l : ℕ, 2 ≤ d → 1 ≤ l → ∃ c : ℕ, ∀ P : ℤ[X], P.natDegree = d → ∀ m : ℤ,
    ∃ j : ℕ, j + l ≤ c ∧ ∀ a : ℤ, m + j + 1 ≤ a → a ≤ m + j + l → Irreducible (P - C a) := by
  sorry

end OMA.S_mo_59956

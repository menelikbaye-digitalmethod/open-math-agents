import Mathlib

/-!
# A241299: Leading digits of the third hyperoperation

Source: https://oeis.org/A241299
Credit: @stoyanov-x

The source conjectures that the leading decimal digits of `n^(n^n)` obey
Zipf's law.  This states that the natural density of positive `n` whose leading
digit is `d` is proportional to `1 / d` for `d = 1, ..., 9`.
-/

namespace OMA.S_oeis_a241299

/-- Initial decimal digit of `n^(n^n)`, with the source convention at `n = 0`. -/
def leadingDigit (n : Nat) : Nat :=
  if n = 0 then 0 else (Nat.digits 10 (n ^ (n ^ n))).getLast!

/-- Natural density of a set of natural numbers. -/
noncomputable def HasDensity (A : Set Nat) (r : Real) : Prop := by
  classical
  exact Filter.Tendsto
    (fun N : Nat => (((Finset.Icc 1 N).filter (fun n => n ∈ A)).card : Real) / (N : Real))
    Filter.atTop (nhds r)

/-- Zipf probability proportional to `1 / d`, normalized over the nine digits. -/
noncomputable def zipf (d : Nat) : Real :=
  (1 / (d : Real)) / ∑ k ∈ (Finset.Icc 1 9 : Finset Nat), (1 / (k : Real))

/-- OEIS A241299 conjecture. -/
theorem main :
    ∀ d ∈ (Finset.Icc 1 9 : Finset Nat), HasDensity {n : Nat | leadingDigit n = d} (zipf d) := by
  sorry

end OMA.S_oeis_a241299

import Mathlib

/-!
# Linear independence of powers of squarefree integers

Source: https://mathoverflow.net/questions/480027 (Sovanlal Mondal).
Credit: @MattGaiser

The question asks for a constant greater than 3/4 such that, for all sufficiently
large positive R and K, at least that fraction of the (R+1)^K sums have distinct
fractional parts. The sequence is the increasing enumeration of positive squarefree
integers raised to the power sqrt 2, starting with 1. Coefficients range over
0 through R inclusive. A common eventual threshold for R and K expresses the
usual meaning of both being sufficiently large.
-/

open scoped BigOperators
namespace OMA.S_mo_480027

noncomputable def s (i : ℕ) : ℝ :=
  ((Nat.nth (fun n : ℕ => 0 < n ∧ Squarefree n) i : ℕ) : ℝ) ^ Real.sqrt 2

noncomputable def values (R K : ℕ) : Finset ℝ :=
  Finset.univ.image fun a : Fin K → Fin (R + 1) =>
    Int.fract (∑ i : Fin K, (a i : ℕ) * s i)

def claim : Prop := ∃ c : ℝ, 3 / 4 < c ∧ ∃ N : ℕ, ∀ R K : ℕ,
    N ≤ R → N ≤ K → 0 < R → 0 < K →
    c * ((R + 1 : ℕ) : ℝ) ^ K ≤ (values R K).card

theorem main : claim := by
  sorry

end OMA.S_mo_480027

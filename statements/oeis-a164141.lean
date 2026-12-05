import Mathlib

/-!
# A164141: Binary strings with equally many 001 and 010 substrings.

Source: https://oeis.org/A164141
Name: Number of binary strings of length `n` with equal numbers of `001`
and `010` substrings.

Conjecture (R. J. Mathar, Dec 10 2013):

    (n+1)*a(n) + (-4*n-1)*a(n-1) + (8*n-9)*a(n-2) + (-14*n+27)*a(n-3)
      + (19*n-40)*a(n-4) + 2*(-11*n+35)*a(n-5) + 4*(5*n-22)*a(n-6)
      + 8*(-n+5)*a(n-7) = 0.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

A binary string is a function `Fin n → Bool`, and substrings are counted on
the corresponding list of bits.  The definition was simulated independently
for `0 <= n <= 8` and reproduces the listed terms
`1, 2, 4, 6, 10, 19, 33, 58, 110`, and the recurrence holds for every listed
term with `7 <= n <= 500`.  The body stays `sorry`; a person reviews the
translation before merging.
-/

noncomputable section

open scoped Classical

namespace OMA.S_oeis_a164141

/-- Number of occurrences of the substring `001` in a list of bits. -/
def cnt001 : List Bool → ℕ
  | a :: b :: c :: rest =>
      (if a = false ∧ b = false ∧ c = true then 1 else 0) + cnt001 (b :: c :: rest)
  | _ => 0

/-- Number of occurrences of the substring `010` in a list of bits. -/
def cnt010 : List Bool → ℕ
  | a :: b :: c :: rest =>
      (if a = false ∧ b = true ∧ c = false then 1 else 0) + cnt010 (b :: c :: rest)
  | _ => 0

/-- `a164141 n`: the number of binary strings of length `n` containing equally
many `001` and `010` substrings. -/
def a164141 (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Bool)).filter
    fun s => cnt001 ((List.finRange n).map s) = cnt010 ((List.finRange n).map s)).card

/-- The sequence viewed in `ℤ`, for stating the integer recurrence. -/
def a164141Z (n : ℕ) : ℤ := (a164141 n : ℤ)

theorem main :
    ∀ n : ℕ, 7 ≤ n →
      ((n : ℤ) + 1) * a164141Z n
        + (-(4 * (n : ℤ)) - 1) * a164141Z (n - 1)
        + (8 * (n : ℤ) - 9) * a164141Z (n - 2)
        + (-(14 * (n : ℤ)) + 27) * a164141Z (n - 3)
        + (19 * (n : ℤ) - 40) * a164141Z (n - 4)
        + 2 * (-(11 * (n : ℤ)) + 35) * a164141Z (n - 5)
        + 4 * (5 * (n : ℤ) - 22) * a164141Z (n - 6)
        + 8 * (-(n : ℤ) + 5) * a164141Z (n - 7) = 0 := by
  sorry

end OMA.S_oeis_a164141

import Mathlib

/-!
# OEIS A211276

`a(n)` = number of `n`-lettered words in the alphabet `{1, 2, 3}` with as many occurrences of
the substring (consecutive subword) `[1, 1]` as of `[1, 2]`.

Offset: `0, 2`
DATA: `1, 3, 7, 18, 47, 123, 328, 886, 2419, 6675, 18587, 52164, 147404, 418991, ...`

Conjecture (R. J. Mathar, May 31 2014):
`n*a(n) + 2*(-3*n+1)*a(n-1) + (7*n+6)*a(n-2) + 2*(7*n-37)*a(n-3) + 3*(-7*n+40)*a(n-4) + 6*(-n-4)*a(n-5) + 27*(-n+6)*a(n-6) + 54*(n-6)*a(n-7) = 0`.
-/

namespace OMA.S_oeis_a211276

/-- Number of consecutive occurrences of `(a, b)` in a word `w : Fin n → Fin 3`. -/
def countSub {n : ℕ} (w : Fin n → Fin 3) (a b : Fin 3) : ℕ :=
  (Finset.univ.filter (fun i : Fin (n - 1) =>
    w ⟨i.1, by omega⟩ = a ∧ w ⟨i.1 + 1, by omega⟩ = b)).card

/-- Number of `n`-letter words over `{0, 1, 2}` (representing `{1, 2, 3}`) with equal numbers
of consecutive substrings `[0, 0]` (`[1, 1]`) and `[0, 1]` (`[1, 2]`). -/
def a211276 (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin 3 => countSub w 0 0 = countSub w 0 1)).card

theorem main :
    ∀ n : ℕ, 7 ≤ n →
      (n : ℤ) * (a211276 n : ℤ) +
      2 * (-3 * (n : ℤ) + 1) * (a211276 (n - 1) : ℤ) +
      (7 * (n : ℤ) + 6) * (a211276 (n - 2) : ℤ) +
      2 * (7 * (n : ℤ) - 37) * (a211276 (n - 3) : ℤ) +
      3 * (-7 * (n : ℤ) + 40) * (a211276 (n - 4) : ℤ) +
      6 * (-(n : ℤ) - 4) * (a211276 (n - 5) : ℤ) +
      27 * (-(n : ℤ) + 6) * (a211276 (n - 6) : ℤ) +
      54 * ((n : ℤ) - 6) * (a211276 (n - 7) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a211276

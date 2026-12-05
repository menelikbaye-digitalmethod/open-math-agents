import Mathlib

/-!
# OEIS A181280: the Kauers-Koutschan closed form

Source: https://oeis.org/A181280 (OEIS Foundation, CC BY-SA 4.0).

Entry A181280 (R. H. Hardin), offset 1: Number of 4Xn binary matrices M with rows in strictly
increasing order and rows of M*Mtranspose (mod 2) in strictly decreasing order. Row 4 of A181274.
Data: 0, 0, 0, 58, 1629, 28924, 507052, 8211776, 133693904, 2140571200, ...
Formula section: a(n) = (1/3)*2^(2*n-11)*(6*n^2-219*n+820) - (1/9)*2^(n-5)*(3*n+32) -
(113/3)*(-1)^n*2^(3*n-14) + 2^(4*n-9) - (1/3)*(-1)^n*2^(2*n-11)*(13*n-164) +
(1/9)*2^(3*n-14)*(288*n-3473) (conjectured). - Manuel Kauers and Christoph Koutschan, Mar 02 2023
(arXiv:2303.02793).

Formalization notes:
* A 4 X n binary matrix is `M : Matrix (Fin 4) (Fin n) (ZMod 2)`; its rows are M 0, ..., M 3 from
  the top. The product `M * M.transpose` is computed in `ZMod 2`, that is, mod 2.
* A row is read as a word over 0 < 1 and rows are compared lexicographically from the first
  column (`rowKey`, through `Pi.Lex`). This is the order of the rows read as binary numbers with
  the first entry most significant. Strictly increasing and strictly decreasing order of the rows
  are `StrictMono` and `StrictAnti` of the row index.
* This reading reproduces the listed terms of the entry (checked by brute force for n <= 5 and by a
  transfer over the columns for n <= 16; the other readings of the rows of M * M.transpose with the
  last entry most significant give 61, 1421 at n = 4, 5 instead of 58, 1629).
* The formula takes the value 71/1024, 1/64, 1/16 at n = 1, 2, 3, where a(n) = 0, and agrees with
  every listed term from n = 4 on, so it is stated for n >= 4. Powers of 2 with an integer exponent
  that may be negative are `zpow` in the rationals.
* Prior work: the formula is Conjecture 20 of Kauers and Koutschan (J. Integer Seq. 26 (2023),
  Article 23.4.5). A finite-state proof with a Lean 4.19 formalization is published at
  github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina (folder
  binary-matrices-with-reverse-ordered-gram-rows-a181280, MIT licence, 30 Oct 2026).
-/

namespace OMA.S_oeis_a181280

/-- A row of a binary matrix as a word compared lexicographically, the first entry first. -/
def rowKey {k : ℕ} (v : Fin k → ZMod 2) : Lex (Fin k → ℕ) := toLex fun j => (v j).val

/-- A181280(n): the number of 4 X n binary matrices M with rows in strictly increasing order and
rows of M * M.transpose (mod 2) in strictly decreasing order. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin 4) (Fin n) (ZMod 2) //
    StrictMono (fun i => rowKey (M i)) ∧ StrictAnti (fun i => rowKey ((M * M.transpose) i))}

/-- The Kauers-Koutschan closed form, for n >= 4. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    (a n : ℚ) = (1 / 3) * (2 : ℚ) ^ (2 * (n : ℤ) - 11) * (6 * n ^ 2 - 219 * n + 820)
      - (1 / 9) * (2 : ℚ) ^ ((n : ℤ) - 5) * (3 * n + 32)
      - (113 / 3) * (-1) ^ n * (2 : ℚ) ^ (3 * (n : ℤ) - 14)
      + (2 : ℚ) ^ (4 * (n : ℤ) - 9)
      - (1 / 3) * (-1) ^ n * (2 : ℚ) ^ (2 * (n : ℤ) - 11) * (13 * n - 164)
      + (1 / 9) * (2 : ℚ) ^ (3 * (n : ℤ) - 14) * (288 * n - 3473) := by
  sorry

end OMA.S_oeis_a181280

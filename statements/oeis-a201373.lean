import Mathlib

/-!
# A201373: Number of n X 6 0..1 arrays with rows and columns lexicographically nondecreasing read forwards, and nonincreasing read backwards

Source: https://oeis.org/A201373
Credit: @ZachL111

The sequence is due to R. H. Hardin (Nov 30 2011); it is column 6 of A201375.

Conjectures of the entry, quoted verbatim:
* R. H. Hardin: "Empirical: a(n) = (1/453600)*n^10 + (1/2160)*n^9 + (227/60480)*n^8 -
  (73/1260)*n^7 + (1319/10800)*n^6 + (757/720)*n^5 - (881131/181440)*n^4 + (2207/540)*n^3 +
  (396407/25200)*n^2 - (6737/210)*n + 18."
* Colin Barker, May 22 2018: "G.f.: x*(2 - 15*x + 65*x^2 - 140*x^3 + 324*x^4 - 166*x^5 +
  20*x^6 - 349*x^7 + 391*x^8 - 142*x^9 + 18*x^10) / (1 - x)^11." and
  "a(n) = 11*a(n-1) - 55*a(n-2) + 165*a(n-3) - 330*a(n-4) + 462*a(n-5) - 462*a(n-6) +
  330*a(n-7) - 165*a(n-8) + 55*a(n-9) - 11*a(n-10) + a(n-11) for n>11."

Formalization notes:
* Offset 1, as in the entry (data: 2, 7, 32, 157, 786, 3739, 15574, ...). The value `a 0` (the
  empty array, counted once) is never used: Hardin's formula is stated for n ≥ 1, the g.f. has
  coefficient 0 at x^0, and the recurrence is about n > 11.
* An array is `x : Fin n → Fin 6 → Fin 2`, `x i j` being the entry in row `i` (counted from the
  top) and column `j` (counted from the left). Row `i` is the word `x i` read from left to right,
  column `j` the word `fun i => x i j` read from top to bottom. Arrays are labelled: they are not
  identified up to symmetry.
* `lexLE u v` is the lexicographic order on words of the same length: `u = v`, or `u` has the
  smaller letter at the first position where the two words differ. `bwd u` is the word `u` read
  backwards (last letter first).
* Rows lexicographically nondecreasing read forwards: `lexLE (x i) (x i')` for consecutive rows
  `i`, `i' = i + 1`. Nonincreasing read backwards: each row read backwards is at least the next
  row read backwards, `lexLE (bwd (x i')) (bwd (x i))`. The same two conditions hold for every
  column and the column to its right. Since `lexLE` is a total order, stating the conditions for
  consecutive rows (columns) is the same as stating them for all pairs.
* This is the reading of the merged statements of the same table, A201371 (n X 4) and A201372
  (n X 5). It reproduces the data: exhaustive enumeration of all 0..1 n X 6 arrays with exactly
  these definitions gives 2, 7, 32 for n = 1, 2, 3, enumeration over the arrays with
  lexicographically nondecreasing rows gives 157 for n = 4, a transfer-matrix count of the same
  definition gives all 26 listed terms (n = 1..26), and the four example arrays of the entry
  (n = 5) satisfy the conditions. For n = 1 the columns are single letters and the two column
  conditions force all six letters to be equal, hence a(1) = 2.
* Hardin's formula carries no range in the entry; it is stated in `ℚ` for every n ≥ 1, the
  indices of the sequence.
* The g.f. is the ordinary one, Sum_{n>=1} a(n) x^n, stated as an identity of formal power series
  over `ℚ` with the denominator `(1 - x)^11` cleared (it has constant coefficient 1, so it is
  invertible). The coefficient of x^0 is 0 since the sequence starts at n = 1.
* Barker's recurrence is stated in `ℤ` for every n > 11, as in the entry.
-/

namespace OMA.S_oeis_a201373

open PowerSeries Finset

/-- u ≤ v in the lexicographic order: u = v, or at the first index where they differ u is
smaller. -/
def lexLE {m q : ℕ} (u v : Fin m → Fin q) : Prop :=
  u = v ∨ ∃ i : Fin m, (∀ j : Fin m, j < i → u j = v j) ∧ u i < v i

instance {m q : ℕ} : DecidableRel (@lexLE m q) := fun u v => by unfold lexLE; infer_instance

/-- The word u read backwards. -/
def bwd {m q : ℕ} (u : Fin m → Fin q) : Fin m → Fin q := fun i => u (Fin.rev i)

/-- The array x (row i, column j) has its rows (x i) and its columns (fun i => x i j)
lexicographically nondecreasing read forwards and nonincreasing read backwards: each row is at
most the next one and its reversal at least the next one's reversal, and the same for each column
and the column to its right. -/
def good {n : ℕ} (x : Fin n → Fin 6 → Fin 2) : Prop :=
  (∀ i i' : Fin n, i.val + 1 = i'.val → lexLE (x i) (x i') ∧ lexLE (bwd (x i')) (bwd (x i))) ∧
  (∀ j j' : Fin 6, j.val + 1 = j'.val →
    lexLE (fun i => x i j) (fun i => x i j') ∧ lexLE (bwd fun i => x i j') (bwd fun i => x i j))

instance {n : ℕ} : DecidablePred (@good n) := fun x => by unfold good; infer_instance

/-- A201373(n): the number of good n X 6 arrays with entries 0..1. -/
def a (n : ℕ) : ℕ := (univ.filter (fun x : Fin n → Fin 6 → Fin 2 => good x)).card

/-- Hardin's empirical formula (n ≥ 1), Barker's g.f. and Barker's recurrence (n > 11). -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (1 / 453600) * (n : ℚ) ^ 10 + (1 / 2160) * (n : ℚ) ^ 9 +
      (227 / 60480) * (n : ℚ) ^ 8 - (73 / 1260) * (n : ℚ) ^ 7 + (1319 / 10800) * (n : ℚ) ^ 6 +
      (757 / 720) * (n : ℚ) ^ 5 - (881131 / 181440) * (n : ℚ) ^ 4 + (2207 / 540) * (n : ℚ) ^ 3 +
      (396407 / 25200) * (n : ℚ) ^ 2 - (6737 / 210) * (n : ℚ) + 18) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 11 =
      X * (2 - 15 * X + 65 * X ^ 2 - 140 * X ^ 3 + 324 * X ^ 4 - 166 * X ^ 5 + 20 * X ^ 6 -
        349 * X ^ 7 + 391 * X ^ 8 - 142 * X ^ 9 + 18 * X ^ 10) ∧
    ∀ n : ℕ, 11 < n →
      (a n : ℤ) = 11 * a (n - 1) - 55 * a (n - 2) + 165 * a (n - 3) - 330 * a (n - 4) +
        462 * a (n - 5) - 462 * a (n - 6) + 330 * a (n - 7) - 165 * a (n - 8) + 55 * a (n - 9) -
        11 * a (n - 10) + a (n - 11) := by
  sorry

end OMA.S_oeis_a201373

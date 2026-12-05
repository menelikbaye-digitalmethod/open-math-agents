import Mathlib

/-!
# OEIS A322051: agreement lengths of the knight-move Ulam-Warburton rows with their limit

Source: https://oeis.org/A322051
Credit: Sudharsan Rajendiran

A319018 is the knight-move analog of the Ulam-Warburton cellular automaton on the square grid: cells
are ON or OFF, ON cells stay ON, the 8 neighbors of a cell are the cells a knight move away, generation
1 has a single ON cell, and a cell is turned ON at generation g+1 if it has exactly one ON neighbor at
generation g. A319019 is the first differences of A319018, and A322050(n) = A319019(n)/8 (n >= 2).
Displaying A322050 as a triangle with rows of lengths 1, 2, 4, 8, ..., row k consists of
A322050(2^k + 1 + j) for 0 <= j < 2^k, and the rows converge to A322049. A322051(n) is the number of
initial terms of row n that agree with A322049 (offset 0).

Conjectured (entry, Dec 2018): for n >= 5, a(n) = 2a(n-1) - 1 if n is odd and a(n) = 2a(n-1) if n is even.
Conjectured by Colin Barker (Dec 29 2018): g.f. (1 - x - x^2 + x^3 - 2x^4 - x^5 + 2x^6)/((1 - x)(1 + x)(1 - 2x));
a(n) = (2^n + 2)/3 for even n > 3; a(n) = (2^n + 1)/3 for odd n > 3; a(n) = 2a(n-1) + a(n-2) - 2a(n-3) for n > 6.
All are stated as a conjunction; subtractions are moved across to stay in ℕ, the g.f. is a power-series
identity over ℚ with the denominator multiplied across.

Conventions: cells are ℤ × ℤ; `gen m` is the set of ON cells at generation m + 1 (so `gen 0` is the
initial single cell at the origin), and A319018(n) = (gen (n - 1)).card for n >= 1. The limiting
sequence A322049 is formalized as `limSeq j`: the eventual value of the j-th entry of row k as k grows
(0 if that entry is not eventually constant). a(n) is the largest m <= 2^n such that the first m
entries of row n agree with `limSeq`.
-/

namespace OMA.S_oeis_a322051

/-- The 8 knight-move offsets. -/
def knight : Finset (ℤ × ℤ) :=
  {(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)}

/-- The knight-move neighbors of a cell. -/
def nbrs (c : ℤ × ℤ) : Finset (ℤ × ℤ) := knight.image (fun d => c + d)

/-- `gen m`: the ON cells at generation m + 1 of the knight-move Ulam-Warburton automaton (A319018). -/
def gen : ℕ → Finset (ℤ × ℤ)
  | 0 => {(0, 0)}
  | m + 1 =>
    gen m ∪ ((gen m).biUnion nbrs).filter
      (fun c => c ∉ gen m ∧ ((nbrs c).filter (fun d => d ∈ gen m)).card = 1)

/-- A322050(n) = A319019(n)/8 = (A319018(n) - A319018(n-1))/8 for n >= 2. -/
def b (n : ℕ) : ℕ := ((gen (n - 1)).card - (gen (n - 2)).card) / 8

/-- Entry j (0 <= j < 2^k) of row k of the triangle A322050. -/
def row (k j : ℕ) : ℕ := b (2 ^ k + 1 + j)

open Classical in
/-- A322049: the limit of the rows, i.e. the eventual value of entry j of row k (0 if none). -/
noncomputable def limSeq (j : ℕ) : ℕ :=
  if h : ∃ c : ℕ, ∃ K : ℕ, ∀ k ≥ K, row k j = c then Classical.choose h else 0

open Classical in
/-- A322051(n): the number of initial terms of row n (of length 2^n) that agree with A322049. -/
noncomputable def a (n : ℕ) : ℕ := Nat.findGreatest (fun m => ∀ j < m, row n j = limSeq j) (2 ^ n)

open PowerSeries in
theorem main :
    (∀ n : ℕ, 5 ≤ n → (Odd n → a n + 1 = 2 * a (n - 1)) ∧ (Even n → a n = 2 * a (n - 1))) ∧
    (PowerSeries.mk fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 2 * X)) =
      1 - X - X ^ 2 + X ^ 3 - 2 * X ^ 4 - X ^ 5 + 2 * X ^ 6 ∧
    (∀ n : ℕ, 3 < n → Even n → 3 * a n = 2 ^ n + 2) ∧
    (∀ n : ℕ, 3 < n → Odd n → 3 * a n = 2 ^ n + 1) ∧
    (∀ n : ℕ, 6 < n → a n + 2 * a (n - 3) = 2 * a (n - 1) + a (n - 2)) := by
  sorry

end OMA.S_oeis_a322051

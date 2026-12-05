import Mathlib

/-!
# OEIS A322049: limit of the rows of the knight-move Ulam-Warburton triangle

Source: https://oeis.org/A322049
Credit: Sudharsan Rajendiran

A319018 is the knight-move analog of the Ulam-Warburton cellular automaton on the square grid: cells
are ON or OFF, ON cells stay ON, the 8 neighbors of a cell are the cells a knight move away, generation
1 has a single ON cell, and a cell is turned ON at generation g+1 if it has exactly one ON neighbor at
generation g. A322050(n) = (A319018(n) - A319018(n-1))/8 (n >= 2). Displayed as a triangle with rows of
lengths 1, 2, 4, 8, ..., row k consists of A322050(2^k + 1 + j) for 0 <= j < 2^k; A322049 (offset 0) is
the sequence to which these rows converge.

Conjectured by M. F. Hasler (Dec 18 2018): the ratio a(n)/n is unbounded. He also lists properties
suggested by experimental data; we include those stated precisely:
a(n) = 8 iff n = 2^k with k = 2 or k >= 4, and a(n) > 8 for all other n > 2;
a(n) = 33 iff n = 2^(2k+1) + 2 with k >= 2, and a(n) > 33 for all other n > 12 that are not powers of 2;
a(n) = 34 iff n = 4^k + 2 with k >= 2; a(n) = 45 iff n = 20 or n = 4^k + 1 with k >= 2;
a(n) = 46 iff n = 2^(2k+1) + 4 with k >= 2; a(n) = 49 iff n = 2^(2k+1) + 1 with k >= 2 or n = 4^k + 4
with k >= 3. Omitted as not precise (open-ended lists ending in ...): the sporadic-value table, the
rules for the values 38 and 27*2^m, and the bound a(n) > 50 for all n > 10 not mentioned above.

Conventions: cells are ℤ × ℤ; `gen m` is the set of ON cells at generation m + 1 (so `gen 0` is the
initial single cell at the origin). The limit is formalized as `limSeq j`: the eventual value of the
j-th entry of row k as k grows (0 if that entry is not eventually constant). Unboundedness of a(n)/n
is stated over ℚ for n >= 1.
-/

namespace OMA.S_oeis_a322049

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

theorem main :
    (∀ C : ℚ, ∃ n : ℕ, 0 < n ∧ C < (limSeq n : ℚ) / n) ∧
    (∀ n : ℕ, limSeq n = 8 ↔ ∃ k : ℕ, (k = 2 ∨ 4 ≤ k) ∧ n = 2 ^ k) ∧
    (∀ n : ℕ, 2 < n → (¬ ∃ k : ℕ, (k = 2 ∨ 4 ≤ k) ∧ n = 2 ^ k) → 8 < limSeq n) ∧
    (∀ n : ℕ, limSeq n = 33 ↔ ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ (2 * k + 1) + 2) ∧
    (∀ n : ℕ, 12 < n → (¬ ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ (2 * k + 1) + 2) → (¬ ∃ k : ℕ, n = 2 ^ k) →
      33 < limSeq n) ∧
    (∀ n : ℕ, limSeq n = 34 ↔ ∃ k : ℕ, 2 ≤ k ∧ n = 4 ^ k + 2) ∧
    (∀ n : ℕ, limSeq n = 45 ↔ n = 20 ∨ ∃ k : ℕ, 2 ≤ k ∧ n = 4 ^ k + 1) ∧
    (∀ n : ℕ, limSeq n = 46 ↔ ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ (2 * k + 1) + 4) ∧
    (∀ n : ℕ, limSeq n = 49 ↔
      (∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ (2 * k + 1) + 1) ∨ (∃ k : ℕ, 3 ≤ k ∧ n = 4 ^ k + 4)) := by
  sorry

end OMA.S_oeis_a322049

import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Restricted permutations of a four-column board (OEIS A264123)

R. H. Hardin counts permutations of the cells in rows 0 through n and columns
0 through 3. Colin Barker conjectured the generating function and the formula
for n > 4. The OEIS sequence starts at n = 1.

The enumeration below chooses the destination of each cell in row-major order.
Every choice specifies one permutation when the destinations are distinct and
fill the board. Each legal move stays within two rows of its source, so recording
the occupied destinations in a sliding window suffices.

Source: https://oeis.org/A264123
Credit: @darylmartis
-/

namespace OMA.S_oeis_a264123

/-- For a source in column `c`, list its possible target slots in a window
of five rows centered on the source row. Slots are numbered in row-major order. -/
def destinations (c : ℕ) : List ℕ :=
  (List.range 20).filter fun t =>
    let dr : ℤ := (t / 4 : ℕ) - (2 : ℤ)
    let dc : ℤ := (t % 4 : ℕ) - (c : ℤ)
    (dr, dc) ∈ [(0, 0), (1, -2), (-1, 2), (2, -1), (-2, 1)]

/-- Choose a distinct target for each of the four source cells. Equal masks from
different assignments occur with their respective multiplicities. -/
def rowMasks : List ℕ := do
  let p ← destinations 0
  let q ← destinations 1
  let r ← destinations 2
  let t ← destinations 3
  guard ([p, q, r, t].Nodup)
  return 2^p + 2^q + 2^r + 2^t

/-- Bits record previously used target slots. A row assignment must avoid them
and fill every remaining slot of the oldest target row before it leaves the window. -/
def successors (s : ℕ) : List ℕ :=
  rowMasks.filterMap fun r =>
    if (s &&& r) = 0 ∧ (s ||| r) % 16 = 15 then some ((s ||| r) / 16) else none

/-- Count continuations by assigning the source rows in order. The boundary
mask 255 has exactly two filled rows: initially these lie before the board;
at the end every slot before the boundary is filled and every slot beyond it is empty. -/
def completions : ℕ → ℕ → ℕ
  | 0, s => if s = 255 then 1 else 0
  | k + 1, s => ((successors s).map (completions k)).sum

def a (n : ℕ) : ℕ := completions (n + 1) 255

open PowerSeries in
theorem main :
    (mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
      (1 - 10 * X) = X * (4 + 5 * X + 126 * X ^ 2 - 27 * X ^ 3 - 3969 * X ^ 4)) ∧
    (∀ n : ℕ, 4 < n → a n = 53361 * 10 ^ (n - 5)) := by
  sorry

end OMA.S_oeis_a264123

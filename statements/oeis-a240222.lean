import Mathlib.Data.Nat.Basic

/-!
# A240222: Rectangular array giving all start values M(n, k), k >= 1, for Collatz
# sequences following the pattern (udd)^(n-1) ud, n >= 1, read by antidiagonals.

Source: https://oeis.org/A240222
Credit: @stoyanov-x

The source uses `u m = 3*m+1` when `m` is odd and `d m = m/2` when `m` is even.
The title, displayed rows, formula, and examples determine the standard reading of
the word as `(udd)^(n-1)ud`.  The array entry is `M(n,k) = 1 + 2^(2*n-1)*k`.
The displayed array includes the `k = 0` column, which the source also records
explicitly as `M(n,0) = 1`.

We encode the word by a deterministic partial runner: each listed move is
available only when its parity condition holds.  Thus `Follows n m` says that
the complete word `(udd)^(n-1)ud` can be executed starting from `m`.  The main
statement records the OEIS array's exact characterization of those starts.
-/

namespace OMA.S_oeis_a240222

/-- The two moves in the Collatz word. -/
inductive Step
  | u
  | d

/-- Execute one move when its stated parity condition holds. -/
def step : Step → ℕ → Option ℕ
  | Step.u, m => if m % 2 = 1 then some (3 * m + 1) else none
  | Step.d, m => if m % 2 = 0 then some (m / 2) else none

/-- Execute a word of moves, rejecting it as soon as a move is not legal. -/
def run : List Step → ℕ → Option ℕ
  | [], m => some m
  | s :: ss, m => (step s m).bind (run ss)

/-- The word `(udd)^(n-1)ud`, for `n >= 1`. -/
def word (n : ℕ) : List Step :=
  (List.replicate (n - 1) [Step.u, Step.d, Step.d]).flatten ++ [Step.u, Step.d]

/-- `m` is a start number for the complete word `(udd)^(n-1)ud`. -/
def Follows (n m : ℕ) : Prop :=
  (run (word n) m).isSome

/-- The array entry `M(n,k) = 1 + 2^(2n-1)k` from the OEIS entry. -/
def M (n k : ℕ) : ℕ :=
  1 + 2 ^ (2 * n - 1) * k

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ,
    (Follows n m ↔ ∃ k : ℕ, m = M n k) := by
  sorry

end OMA.S_oeis_a240222


import Mathlib

/-!
# A316232: Table read by rows: T(n, k) is the minimum number m such that (m, m) can be reached from A304027(n, k) applications of either (x, y) -> (x + 1, 2*y) or (x, y) -> (2*x, y + 1), starting from (n,k), where 0 <= k <= n.

Source: https://oeis.org/A316232
Credit: @sobrien032

Definition (Peter Kagey, 2018, revision #14): rows start at `n = 0`, and the
columns in row `n` are `k = 0, …, n`. The flattened table has offset `0,2`.
Its first index is 0, and its second term is the first greater than 1.

Starting at `(n,k)`, each move applies one of the displayed maps. A list of
moves is applied from left to right. The empty list counts as zero applications,
as in `T(0,0) = 0` and `T(n,n) = n`. We read `A304027(n,k)` as the minimum
number of applications needed to reach any diagonal pair from `(n,k)`.
`T(n,k)` is the minimum diagonal coordinate reachable in exactly that many
applications. The two numerical definitions use `sInf` on natural numbers,
which gives the minimum on nonempty sets and 0 on the empty set. The claim of
being a minimum is expressed by `IsLeast`, which requires actual attainment.

"Conjecture: T(n,k) is the minimum number m such that (m,m) can be reached from any number of applications of these maps."

The entry separately states that `T(n,k)` is divisible by 4 whenever `n` or
`k` is even. The board quotes only the conjecture about the minimum.
-/

namespace OMA.S_oeis_a316232

/-- `false` applies the first map, and `true` applies the second. -/
def move (p : ℕ × ℕ) : Bool → ℕ × ℕ
  | false => (p.1 + 1, 2 * p.2)
  | true => (2 * p.1, p.2 + 1)

/-- Apply the moves in order from the given starting pair. -/
def follow (p : ℕ × ℕ) (moves : List Bool) : ℕ × ℕ :=
  moves.foldl move p

/-- The pair `(m,m)` can be reached from `(n,k)` in exactly `d` applications. -/
def reaches (n k d m : ℕ) : Prop :=
  ∃ moves : List Bool, moves.length = d ∧ follow (n, k) moves = (m, m)

/-- A304027(n,k), the least number of applications needed to reach the diagonal. -/
noncomputable def a304027 (n k : ℕ) : ℕ :=
  sInf {d | ∃ m, reaches n k d m}

/-- A316232's table entry at row `n` and column `k`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  sInf {m | reaches n k (a304027 n k) m}

/-- The conjecture compares `T(n,k)` with diagonal values over all path lengths. -/
theorem main : ∀ n k : ℕ, k ≤ n → IsLeast {m | ∃ d, reaches n k d m} (T n k) := by
  sorry

end OMA.S_oeis_a316232

import Mathlib.Data.List.Lex
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Bounds.Basic

/-!
# A356080: The staged Recamán variant continues indefinitely

Source: https://oeis.org/A356080 (Peter Munn)
Credit: @Alienchisel

At each stage, extend the current path to the least missing number.
Choose the shortest legal route that admits a further route ending at
a new record, with lexicographic tie-breaking. Only the route to the
missing number is appended. The conjecture says that stages continue
indefinitely, so the path visits every nonnegative integer exactly once.
-/

namespace OMA.S_oeis_a356080

/-- A finite path starts at zero, has no repeats, and uses successive step sizes. -/
def ValidPath (path : List ℕ) : Prop :=
  path.head? = some 0 ∧ path.Nodup ∧
    ∀ i : ℕ, i + 1 < path.length →
      Nat.dist (path.getD i 0) (path.getD (i + 1) 0) = i + 1

/-- The route reaches the missing value and allows a further extension to a record. -/
def Suitable (path : List ℕ) (missing : ℕ) (route : List ℕ) : Prop :=
  let extended := path ++ route
  route.getLast? = some missing ∧ ValidPath extended ∧
    ∃ (lookahead : List ℕ) (record : ℕ), lookahead.getLast? = some record ∧
      ValidPath (extended ++ lookahead) ∧
      ∀ v ∈ extended ++ lookahead.dropLast, v < record

/-- Compare routes by length, then lexicographically within each length. -/
def ShortlexLE (a b : List ℕ) : Prop :=
  a.length < b.length ∨ (a.length = b.length ∧ (a = b ∨ List.Lex (· < ·) a b))

theorem main :
    ∃ stages : ℕ → List ℕ, stages 0 = [0] ∧
      ∀ n : ℕ, ∃ (missing : ℕ) (route : List ℕ),
        IsLeast {m : ℕ | m ∉ stages n} missing ∧
        Suitable (stages n) missing route ∧
        (∀ other : List ℕ, Suitable (stages n) missing other → ShortlexLE route other) ∧
        stages (n + 1) = stages n ++ route := by
  sorry

end OMA.S_oeis_a356080

import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Iterate

/-!
# OEIS A399721: the four proposed Lucas–Collatz attractors

Sources: https://oeis.org/A399721 and https://oeis.org/A130310
Conjecture: Geoffrey Caveney.

For the canonical representation, repeatedly take the largest eligible
Lucas index. The final remainders 1 and 2 use indices 1 and 0, respectively.
For k ≥ 2, L(k) ≥ 2^(k/2), since L(2) = 3, L(3) = 4, and each two-step
increase at least doubles a Lucas number. This bounds the search for an
index of weight at most m by 2*log2(m)+1. Each subtraction uses a positive
weight, so the initial value is sufficient fuel.

Dropping a trailing zero shifts every occupied index down by one.
Use the resulting value only when its canonical representation is exactly
the shifted representation. Otherwise double, also when the last bit is one.
-/

namespace OMA.S_oeis_a399721

def lucasPair : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | k + 1 =>
      let (a, b) := lucasPair k
      (b, a + b)

def lucas (k : ℕ) : ℕ := (lucasPair k).1

def greedyIndices : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _ + 1, 0 => []
  | _ + 1, 1 => [1]
  | _ + 1, 2 => [0]
  | fuel + 1, m + 3 =>
      let k := Nat.findGreatest (fun i => lucas i ≤ m + 3) (2 * (m + 3).log2 + 1)
      k :: greedyIndices fuel (m + 3 - lucas k)

def indices (n : ℕ) : List ℕ := greedyIndices n n

def step (n : ℕ) : ℕ :=
  let digits := indices n
  if 0 ∈ digits then 2 * n
  else
    let shifted := digits.map (fun k => k - 1)
    let value := (shifted.map lucas).sum
    if indices value = shifted then value else 2 * n

theorem main :
    ∀ n : ℕ, 0 < n → ∃ t : ℕ,
      let x := step^[t] n
      if n % 5 = 0 then x = 5 ∨ x = 70 else x = 2 ∨ x = 23 := by
  sorry

end OMA.S_oeis_a399721

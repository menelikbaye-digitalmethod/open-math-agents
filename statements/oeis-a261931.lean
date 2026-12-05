import Mathlib

/-!
# OEIS A261931: a(0)=1, a(1)=2, a(2n)=6n-2, a(2n+1)=min of admissible candidates

Source: https://oeis.org/A261931

OEIS: "This sequence is connected with Collatz's (3n+1)-conjecture."
Conjecture: a(2n) = 6n-2 for n >= 1.
-/

namespace OMA.S_oeis_a261931

def ok (l : List ℕ) (t : ℕ) : Bool := !l.contains t && t % 3 != 0 && t % 6 != 4

def step (l : List ℕ) (k : ℕ) : List ℕ :=
  let x := 6 * k - 2
  let l' := l ++ [x]
  let c := ([(x - 1) / 3, 2 * x, 2 * l.getLastD 0]).filter (ok l')
  l' ++ [c.min?.getD 0]

def build : ℕ → List ℕ
  | 0 => [1, 2]
  | k + 1 => step (build k) (k + 1)

def a261931 (n : ℕ) : ℕ := (build (n / 2)).getD n 0

theorem main : ∀ n : ℕ, 1 ≤ n → a261931 (2 * n) = 6 * n - 2 := by
  sorry

end OMA.S_oeis_a261931

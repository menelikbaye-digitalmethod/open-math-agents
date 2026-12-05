import Mathlib

/-!
# OEIS A336992: The number of gaps in the sets A(n), where A(0) is the empty set and A(n+1) is the union of A(n) and the Collatz orbit of the smallest natural number missing in A(n).

Source: https://oeis.org/A336992

The entry's line on sparse representations is a remark, not a mathematical conjecture.
The theorem below is a stand-in for the initial terms a(0), a(1), a(2).
Each orbit is followed until it meets the set, for at most 10000 steps.
-/

namespace OMA.S_oeis_a336992

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

def addOrbit : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, s => s
  | f + 1, m, s => bif s.contains m then s else addOrbit f (T m) (m :: s)

def missing : ℕ → ℕ → List ℕ → ℕ
  | 0, k, _ => k
  | f + 1, k, s => bif s.contains k then missing f (k + 1) s else k

def A : ℕ → List ℕ
  | 0 => []
  | n + 1 => addOrbit 10000 (missing ((A n).length + 1) 0 (A n)) (A n)

def a (n : ℕ) : ℕ := (A n).countP (fun x => !(A n).contains (x + 1)) - 1

theorem main : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 1 := by
  sorry

end OMA.S_oeis_a336992

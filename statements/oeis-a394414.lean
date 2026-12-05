import Mathlib

/-!
# OEIS A394414: the prime terms in A394413, in order of appearance

Source: https://oeis.org/A394414
Credit: Sudharsan Rajendiran

A394413: `b(1) = 1`, `b(2) = 2`; for `n > 2`, `b(n)` is an unused positive number that shares a
factor with `b(n-1)` while being as close as possible to `b(n-2)`; if two such numbers exist then
the smaller is chosen. A394414 lists the prime terms of A394413 in order of appearance. It is
conjectured (A394414) that the sequence eventually contains all primes, i.e. every prime occurs
in A394413. We state: for every prime `p` there is `n ≥ 1` with `b(n) = p`.

Conventions: `pre n` is the list `[b(1), ..., b(n+2)]`; sharing a factor means `gcd > 1`;
closeness is `Nat.dist`. The greedy step first takes the least distance `d` to `b(n-2)` among the
admissible candidates, then the least candidate at distance `d`. A candidate always exists (an
unused multiple of `b(n-1)`). `b 0 = 0` is a junk value (offset 1).
-/

namespace OMA.S_oeis_a394414

/-- The admissible candidates after the list `L`: unused positive numbers sharing a factor with
the last term. -/
def cand (L : List ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getLastD 0)}

/-- The next term of A394413 after the list `L` (of length at least 2). -/
noncomputable def next (L : List ℕ) : ℕ :=
  let c := L.getD (L.length - 2) 0
  let d := sInf ((fun m => Nat.dist m c) '' cand L)
  sInf {m : ℕ | m ∈ cand L ∧ Nat.dist m c = d}

/-- `pre n = [b(1), ..., b(n+2)]`. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [1, 2]
  | n + 1 => pre n ++ [next (pre n)]

/-- A394413(n) for `n ≥ 1` (junk value `0` at `n = 0`). -/
noncomputable def b (n : ℕ) : ℕ :=
  if n = 0 then 0 else (pre n).getD (n - 1) 0

theorem main : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ b n = p := by
  sorry

end OMA.S_oeis_a394414

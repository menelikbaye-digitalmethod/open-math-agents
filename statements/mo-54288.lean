import Mathlib

/-!
# Infinite people on a road
Source: https://mathoverflow.net/questions/54288 and its linked original discussion.
An explicit negative answer to global, finite-time coalescence on the infinite line.
Under one initial configuration of density exactly one half, at every finite time
arbitrarily far to the right there are both completely full and completely empty
intervals of arbitrary prescribed length. Thus, for any fixed observation window
and any density cutoff strictly between zero and one, the dense windows never
form a single interval. The result holds for every realization of the coins.
-/
namespace OMA.S_mo_54288

abbrev Road := ℤ → Bool
abbrev Coins := ℕ → ℤ → Bool

/-- Coin permission only matters for an occupied site with a vacant successor
that does not satisfy the deterministic clearance condition. -/
def moves (s : Road) (coin : ℤ → Bool) (x : ℤ) : Bool :=
  s x && !s (x+1) && ((!s (x-1) && !s (x+2)) || coin x)

def step (s : Road) (coin : ℤ → Bool) (x : ℤ) : Bool :=
  (s x && !moves s coin x) || moves s coin (x-1)

def evolution (initial : Road) (coins : Coins) : ℕ → Road
  | 0 => initial
  | t+1 => step (evolution initial coins t) (coins t)

/-- The displayed count is the number of people in the 2n sites [-n,n). -/
def centeredCount (s : Road) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n,
    ((s (i : ℤ)).toNat + (s (-(i : ℤ)-1)).toNat)

theorem main : ∃ initial : Road, (∀ n, centeredCount initial n = n) ∧
    ∀ (coins : Coins) (t : ℕ) (b : Bool) (length : ℕ) (bound : ℤ),
      ∃ start : ℤ, bound < start ∧
        ∀ x : ℤ, start ≤ x → x < start + length → evolution initial coins t x = b := by
  sorry

end OMA.S_mo_54288

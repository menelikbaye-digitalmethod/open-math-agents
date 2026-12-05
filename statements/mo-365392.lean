import Mathlib

/-! Source: https://mathoverflow.net/questions/365392 -/

namespace OMA.S_mo_365392

/-- A sequence of consecutive odd primes, recording the successive half-gaps. -/
inductive GapChain : ℕ → ℕ → List ℕ → Prop
  | single (p : ℕ) (hp : p.Prime) (ho : 3 ≤ p) : GapChain p p []
  | step {p q s k ks} (hp : p.Prime) (ho : 3 ≤ p) (hk : 0 < k)
      (he : q = p + 2 * k) (hgap : ∀ j, p < j → j < q → ¬j.Prime)
      (tail : GapChain q s ks) : GapChain p s (k :: ks)

noncomputable def gapWeight (halfGap : ℕ) : ℕ := Nat.nth Nat.Prime (halfGap - 1)

def GoldbachRadius (n r : ℕ) : Prop :=
  0 < r ∧ (n - r).Prime ∧ (n + r).Prime

def FixedPoint (n : ℕ) : Prop :=
  4 ≤ n ∧ ¬n.Prime ∧
    ∃ (r : ℕ) (halfGaps : List ℕ),
      IsLeast {s | GoldbachRadius n s} r ∧
      GapChain (n - r) (n + r) halfGaps ∧
      (halfGaps.map gapWeight).prod = 2 * r

/-- There are arbitrarily large fixed points of the prime-gap transform
if and only if there are arbitrarily large twin primes. -/
theorem main :
    (∀ N : ℕ, ∃ n ≥ N, FixedPoint n) ↔
    (∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ (p + 2).Prime) := by sorry

end OMA.S_mo_365392

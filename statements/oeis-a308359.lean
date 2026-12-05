import Mathlib

/-!
# OEIS A308359: fixed polyominoes by number of cells and width

Source: https://oeis.org/A308359
Credit: @max-otc

Claim: T(n,w) is the number of fixed polyominoes with n cells and bounding-box width w. Conjecture: T(n,n-2) = 8*n^2 - 51*n + 86 for n >= 5.
Conventions: a fixed polyomino is a finite, 4-connected set of cells in ℤ×ℤ, normalized by translation so that min x = 0 and min y = 0. Width is (max x) + 1.
-/

namespace OMA.S_oeis_a308359

/-- Two cells are edge-adjacent. -/
def Adj (a b : ℤ × ℤ) : Prop := |a.1 - b.1| + |a.2 - b.2| = 1

/-- Normalized fixed polyominoes with n cells and width w. -/
def polySet (n w : ℕ) : Set (Finset (ℤ × ℤ)) :=
  {S | S.card = n ∧
    (∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧ (∃ p ∈ S, p.1 = 0) ∧ (∃ p ∈ S, p.2 = 0) ∧
    (∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (fun a b => b ∈ S ∧ Adj a b) p q) ∧
    (∀ p ∈ S, p.1 < (w : ℤ)) ∧ (∃ p ∈ S, p.1 + 1 = (w : ℤ))}

/-- T n w: the number of fixed n-ominoes of width w. -/
noncomputable def T (n w : ℕ) : ℕ := (polySet n w).ncard

theorem main : ∀ n : ℕ, 5 ≤ n → (T n (n - 2) : ℤ) = 8 * (n : ℤ) ^ 2 - 51 * n + 86 := by
  sorry

end OMA.S_oeis_a308359

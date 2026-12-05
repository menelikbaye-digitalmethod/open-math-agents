import Mathlib

/-!
# A278743: eventual scaling of the greedy carry-free sequence

Source: https://oeis.org/A278743. Rémy Sigrist, November 27, 2016, with the
eventual-scaling formulation corrected December 24, 2016.
Credit: @hristovassilev

For each base B ≥ 2, the sequence begins with its least positive term and
repeatedly chooses the least larger integer that creates no carry in the
running base-B sum. A fresh high power of B is always available. Its
order A278743(B) is the least positive lag of an eventual scaling by a power
of B. The positive exponent expresses growth of a strictly increasing
sequence. Existence of an admissible positive lag is part of the conjecture.

The separate entry A280052 gives numerical scaling exponents in specific bases.
-/

namespace OMA.S_oeis_a278743

/-- All pairs of corresponding digits can be added without a carry. -/
def NoCarry (B s x : ℕ) : Prop :=
  ∀ i : ℕ, (Nat.digits B s).getD i 0 + (Nat.digits B x).getD i 0 < B

/-- Current term and cumulative sum, with a dummy state before the first term. -/
noncomputable def state (B : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let prev := state B k
    let x := sInf {x : ℕ | prev.1 < x ∧ NoCarry B prev.2 x}
    (x, prev.2 + x)

/-- The k-th term, with indexing starting at one. -/
noncomputable def c (B k : ℕ) : ℕ := (state B k).1

/-- Candidate orders are strictly positive, as is the power's exponent. -/
def IsScalingOrder (B L : ℕ) : Prop :=
  0 < L ∧ ∃ k₀ h : ℕ, 0 < h ∧ ∀ k : ℕ, k₀ < k → c B (k + L) = c B k * B ^ h

/-- The order tabulated by A278743, if there is a scaling order. -/
noncomputable def order (B : ℕ) : ℕ := sInf {L : ℕ | IsScalingOrder B L}

theorem main : ∀ B : ℕ, 2 ≤ B → IsScalingOrder B (order B) := by
  sorry

end OMA.S_oeis_a278743

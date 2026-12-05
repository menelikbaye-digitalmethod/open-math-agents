import Mathlib

/-!
# Crossing bound implies Reidemeister move bound?

Source: https://mathoverflow.net/questions/165367 (Herng Yi, 7 May 2014)
Credit: @sobrien032

Question (MathOverflow 165367). Galatolo claims that a bound `F` on the number of
crossings met while converting an unknot diagram to the trivial diagram yields a bound on
the number of Reidemeister moves, and writes
`f(n) < 2^{2 F(n) (log 2 F(n) + 1)}`. The question asks whether this is
`f(n) < 2^{2 F(n) (log_2 F(n) + 1)}`, and how a crossing bound can control moves when a
type III move does not change the number of crossings.

`main` states the affirmative answer for that base-2 reading: every finite sequence of
steps whose crossing numbers change as a Reidemeister move must, and which stays within
`K` crossings, has a shortcut with strictly fewer than `(2 K)^{2 K}` steps. For `K ≥ 1`
one has `2^{2 K (log_2 K + 1)} = (2 K)^{2 K}`.

Conventions:
* A diagram is a pointed Gauss diagram: `2 k` visits along an oriented curve, a
  fixed-point-free involution pairing the two visits to each crossing, a sign bit, and an
  over/under bit. This is the standard combinatorial encoding of an oriented diagram. It
  also contains virtual diagrams, so a bound on sequences of these codes bounds sequences
  of classical diagrams.
* `ReidemeisterStep` is the crossing-number footprint of the three Reidemeister moves:
  type I changes the crossing number by 1, type II by 2, and type III preserves it and
  uses at least 3 crossings. Every geometric Reidemeister move is a step of this kind.
  The witness below is a shortcut of the input sequence, so each of its steps already
  occurs in the input. A shortcut of a geometric Reidemeister sequence is again one.
* The same counting shows why a run of type III moves cannot be arbitrarily long: a
  shortcut never repeats a diagram, and there are few diagrams of bounded crossing number.
* For `K = 0` the real logarithm is undefined. The closed form `(2 K)^{2 K}` is the Lean
  value `0 ^ 0 = 1`, so the claim asks for strictly fewer than 1 step, i.e. no step.
  That is the right reading: a sequence that never uses a crossing is already trivial.
* Dropped: the request for a reference or a simpler exposition, and the historical
  remarks. The asker's weaker count with exponent `log_2 k + 3` is the estimate they
  already gave, not the bound the question asks to derive. Knot type is not an extra
  hypothesis: an unknotting sequence is a sequence of steps from the given diagram to the
  trivial diagram, and `main` bounds every such sequence.
-/

namespace OMA.S_mo_165367

/-- Pointed Gauss data on `k` crossings: the pairing of the `2 k` visits, a sign,
and an over/under bit `above` for each crossing in the canonical order of the pairing. -/
structure Gauss (k : ℕ) where
  partner : Fin (2 * k) → Fin (2 * k)
  partner_invol : ∀ i, partner (partner i) = i
  partner_ne : ∀ i, partner i ≠ i
  sgn : Fin k → Bool
  above : Fin k → Bool

/-- A diagram, bundled with its crossing number. -/
structure Diagram where
  crossings : ℕ
  data : Gauss crossings

/-- The trivial diagram: an embedded circle, with no crossings. -/
def trivial : Diagram where
  crossings := 0
  data := {
    partner := Fin.elim0
    partner_invol := fun i => Fin.elim0 i
    partner_ne := fun i => Fin.elim0 i
    sgn := Fin.elim0
    above := Fin.elim0
  }

/-- Crossing-number footprint of one Reidemeister move.

Type I changes the crossing number by `1`, type II by `2`, and type III preserves it
on a diagram with at least three crossings. -/
def ReidemeisterStep (D E : Diagram) : Prop :=
  Nat.dist D.crossings E.crossings = 1 ∨ Nat.dist D.crossings E.crossings = 2 ∨
    (D.crossings = E.crossings ∧ 3 ≤ D.crossings)

/-- Two successive entries of a list. -/
def Consecutive (s : List Diagram) (a b : Diagram) : Prop :=
  ∃ i : ℕ, s[i]? = some a ∧ s[i + 1]? = some b

/-- A crossing bound gives Galatolo's move bound, with logarithm base 2.

A sequence of Reidemeister steps through diagrams of at most `K` crossings has a shortcut,
using only steps that already occur in the sequence, of length strictly less than
`(2 K) ^ (2 K)`. -/
theorem main :
    ∀ K : ℕ, ∀ s : List Diagram,
      List.IsChain ReidemeisterStep s →
      (∀ D ∈ s, D.crossings ≤ K) →
      ∃ t : List Diagram,
        List.IsChain ReidemeisterStep t ∧
        t.head? = s.head? ∧
        t.getLast? = s.getLast? ∧
        List.IsChain (Consecutive s) t ∧
        t.Nodup ∧
        t.length - 1 < (2 * K) ^ (2 * K) := by
  sorry

end OMA.S_mo_165367

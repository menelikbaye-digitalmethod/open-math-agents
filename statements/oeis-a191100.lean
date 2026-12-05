import Mathlib
import Mathlib.RingTheory.Radical.NatInt

/-!
# A191100: [Squarefree part of (ABC)]/C for A=3, C=A+B, as a function of B, rounded to nearest integer.

Source: https://oeis.org/A191100
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a191100

/-- The squarefree part of a natural number, written `SQP` in the OEIS entry. -/
noncomputable def sqp (n : ℕ) : ℕ :=
  UniqueFactorizationMonoid.radical n

/-- A positive, coprime triple `(A, B, C)` with `A + B = C`.

The OEIS source uses the letters `A`, `B`, and `C`; they are called `a`, `b`, and `c`
here to avoid collision with Lean's universe syntax. -/
def IsAbcTriple (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b

/-- The Oesterlé--Masser ABC conjecture.

This is the standard finite-exceptions form explicitly described in the source:
for every `epsilon > 0`, all but finitely many coprime triples satisfy
`C <= SQP(A*B*C)^(1 + epsilon)`.  The finitely many possible exceptions are
bounded by `B`. -/
def abcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ B : ℕ, ∀ a b c : ℕ, IsAbcTriple a b c →
      B < c → (c : ℝ) ≤ (sqp (a * b * c) : ℝ) ^ (1 + ε)

theorem main : abcConjecture := by
  sorry

end OMA.S_oeis_a191100


import Mathlib

/-!
# Density of a difference set of a set with zero upper Banach density

Source: https://mathoverflow.net/questions/108420
Credit: @xor2k

The question (MathOverflow 108420; title: Density of a difference set of a set wih zero upper
Banach density) reads:
  The upper Banach density of a subset A of N is defined
    d^*(A) = limsup_{M-N -> infinity} |A cap [M, M+1, ..., N]| / (M-N)
  also the the upper density and lower density of a set A is defined as following respectively
    upper d(A) = limsup_{n -> infinity} |A cap [1, ..., n]| / n
    lower d(A) = liminf_{n -> infinity} |A cap [1, ..., n]| / n.
  It is known that if d^*(A) > 0, then A-A is Delta^*. It means that A-A has non-empty
  intersection with difference set of any sequence.
  Now I want to know that Is there any subset A of N such that upper d(A-A) = 1?

What is stated: the answer YES, for a set A of zero upper Banach density as the title asks (for
A = N itself the question of the body would be trivial, so the condition of the title is part
of the question). The known fact about Delta^* sets is a premise and is not stated.

Reading choices:
* The interval [M, ..., N] in the definition of d^* is read with M <= N and denominator N - M
  (the text writes M - N, which would be negative).
* d^*(A) = 0 is written without limsup: for every eps > 0 there is L such that every interval
  [M, N] with N - M >= L contains at most eps * (N - M) elements of A. Since the ratios are
  nonnegative, this says exactly that the limsup of the question is 0.
* A - A is the set of all integers a - b with a, b in A; its upper density counts the elements
  of A - A in [1, ..., n], as the definition of upper d in the question does; it is a limsup in
  the real numbers (the ratios lie in [0, 1], so the limsup is a genuine one).
-/

namespace OMA.S_mo_108420

/-- The difference set `A - A = {a - b : a, b ∈ A}` as a set of integers. -/
def diffSet (A : Set ℕ) : Set ℤ := {d | ∃ a ∈ A, ∃ b ∈ A, d = (a : ℤ) - b}

/-- `d^*(A) = 0`: for every `ε > 0`, every interval `[M, N]` that is long enough contains at most
`ε (N - M)` elements of `A`. -/
def HasZeroUpperBanachDensity (A : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ M N : ℕ, M + L ≤ N →
    ((A ∩ Set.Icc M N).ncard : ℝ) ≤ ε * ((N : ℝ) - M)

/-- The upper density `limsup_{n → ∞} |S ∩ [1, n]| / n` of a set of integers. -/
noncomputable def upperDensity (S : Set ℤ) : ℝ :=
  Filter.limsup (fun n : ℕ => ((S ∩ Set.Icc (1 : ℤ) n).ncard : ℝ) / n) Filter.atTop

/-- There is a set `A` of natural numbers with zero upper Banach density whose difference set
`A - A` has upper density `1`. -/
theorem main : ∃ A : Set ℕ, HasZeroUpperBanachDensity A ∧ upperDensity (diffSet A) = 1 := by
  sorry

end OMA.S_mo_108420

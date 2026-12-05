import Mathlib

/-!
# The printed formulas in OEIS A380971

Source: https://oeis.org/A380971, Mikhail Kurkov, 10 February 2025.
The entry defines b by https://oeis.org/A380944 and cites the finite sum at
https://oeis.org/A380179. The middle conjunct reproduces the accompanying
all-ones identity so that every displayed claim is represented. The two
main conjectures are the first and third conjuncts. Coefficients outside a
row are zero. Finite sums with an upper bound below the lower bound are empty.
-/
namespace OMA.S_oeis_a380971

/-- Binary weight, in the same form used for the project's accepted A380944 statement. -/
def wt (n : Nat) : Nat := (Nat.digits 2 n).count 1

/-- Coefficient of `x^j` in `R(n,x)`. The even step uses the binomial theorem.
The source's sum over `1 ≤ j ≤ wt(n/2)` and the subtracted leading monomial
imply that all higher coefficients vanish at this step. -/
def T (n j : Nat) : Nat :=
  if _h : n = 0 then 0 else
    if j = 0 then 0 else
      if n % 2 = 1 then T (n / 2) (j - 1) else
        let w := wt (n / 2)
        if j ≤ w then w * Nat.choose w (j - 1) + j * T (n / 2) j else 0
termination_by n
decreasing_by all_goals omega

/-- Two-index recurrence defining A380944. In the even branch the recurrence
for `b(2t+1,j)` is substituted to make descent in the first argument explicit. -/
def B (n j : Nat) : Int :=
  if _h : n = 0 then (if j = 0 then 1 else 0) else
    if j = 0 then 1 else
      let pair := B (n / 2) j + B (n / 2) (j - 1)
      if n % 2 = 1 then pair else ((wt (n / 2) : Int) - j + 1) * pair
termination_by n
decreasing_by all_goals omega

def b (n : Nat) : Int := B n (wt n)

/-- The defining formula of A380179, evaluated in the rational numbers. -/
def triangle (n k : Nat) : Rat :=
  -(Nat.choose (n + 1) k : Rat) + ∑ i ∈ Finset.range (k + 1),
    ∑ j ∈ Finset.range (i + 2),
      (i + 1 : Rat) ^ (n - i + j) * (-1 : Rat) ^ (k - i) /
        ((j.factorial : Rat) * ((k - i).factorial : Rat))

def firstRHS (m k : Nat) : Int :=
  b (2 ^ m * (2 ^ wt k - 1)) + ∑ i ∈ Finset.Icc 1 (wt k),
    (i + 1 : Int) ^ m * (T k i : Int) * (-1 : Int) ^ (wt k - i)

def secondRHS (n k : Nat) : Rat :=
  ∑ i ∈ Finset.range (2 ^ (n + 1)),
    if wt i ≤ k + 1 then (T i (k + 1) : Rat) * (-1 : Rat) ^ ((wt i : Int) - k + 1)
    else 0

/-- First printed conjecture, with both variables quantified over nonnegative integers. -/
def firstConjecture : Prop := ∀ m k : Nat, b (2 ^ m * (2 * k + 1)) = firstRHS m k

/-- Second printed conjecture, for every `0 ≤ k < n`. -/
def secondConjecture : Prop := ∀ n k : Nat, k < n → triangle n k = secondRHS n k


/-- The A380944 auxiliary identity reproduced between the two A380971 claims. -/
def allOnesIdentity : Prop := ∀ m n : Nat,
  b (2 ^ m * (2 ^ n - 1)) = (n + 1 : Int) ^ m - (n : Int) * (n.factorial : Int) *
    ((∑ i ∈ Finset.range (m + 1 - (n + 1)), Nat.stirlingSecond (n + 1 + i) (n + 1)) : Int)

theorem main : firstConjecture ∧ allOnesIdentity ∧ secondConjecture := by
  sorry

end OMA.S_oeis_a380971

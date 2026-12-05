import Mathlib

/-!
# OEIS A172120: Ties for the maximum quality at a fixed sum

Source: https://oeis.org/A172120 (Artur Jasinski, 2010).

The entry lists the positive integers `k` for which at least two distinct admissible
choices of `a` attain the maximum of the displayed logarithmic ratio. The relation
to the abc conjecture is a remark, not a hypothesis or a separate conjecture.

The finite scan `termsThrough B` lists all terms up to an arbitrary value bound `B`,
in increasing order. Its first entry has OEIS index 1. This describes membership
without making any assertion about infinitude. The scan compares radicals exactly:
at fixed `k` with admissible choices, both logarithms are positive, so maximizing
the ratio is equivalent to minimizing its squarefree kernel.
-/

namespace OMA.S_oeis_a172120

/-- The allowed positive first summands for a fixed sum. -/
def Admissible (k a : ℕ) : Prop :=
  0 < a ∧ a < k - a ∧ Nat.gcd (Nat.gcd a (k - a)) k = 1

/-- The squarefree kernel of the triple product, computed from its distinct prime factors. -/
def kernel (k a : ℕ) : ℕ :=
  ∏ p ∈ (a * (k - a) * k).primeFactors, p

/-- The logarithmic ratio from the OEIS entry. -/
noncomputable def quality (k a : ℕ) : ℝ :=
  Real.log (k : ℝ) / Real.log (kernel k a : ℝ)

/-- The increasing scan up to and including `B`, retaining sums with a tied minimum kernel. -/
def termsThrough (B : ℕ) : List ℕ :=
  (List.range (B + 1)).filter fun k =>
    let candidates := (Finset.Icc 1 ((k - 1) / 2)).filter
      (fun a => Nat.gcd (Nat.gcd a (k - a)) k = 1)
    let minKernel := (candidates.image (kernel k)).min
    decide (2 ≤ (candidates.filter (fun a => (kernel k a : WithTop ℕ) = minKernel)).card)

/-- A value is listed exactly when the maximum is attained at two distinct admissible summands. -/
theorem main :
    ∀ B k : ℕ, k ∈ termsThrough B ↔
      k ≤ B ∧ ∃ a b : ℕ, a ≠ b ∧ Admissible k a ∧ Admissible k b ∧
        ∀ x : ℕ, Admissible k x → quality k x ≤ quality k a ∧ quality k x ≤ quality k b := by
  sorry

end OMA.S_oeis_a172120

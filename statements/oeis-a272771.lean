import Mathlib

/-!
# A272771: Smallest k in the interval [prime(n), 2*prime(n)], such that k has the maximal number of divisors in this interval.

Source: https://oeis.org/A272771
Credit: @sobrien032

Vladimir Shevelev's sequence has offset 1 (OEIS offset 1,1), with `prime 1 = 2`.
For each index n ≥ 1, count all positive divisors of each integer in the closed interval
[prime(n), 2*prime(n)], including 1 and the integer itself. The term a(n) is the smallest
integer in the interval attaining the largest count. For example, a(5) = 12 because
12, 18 and 20 tie at six divisors in [11, 22].

"Conjecturally the different values of the sequence are highly composite numbers (A002182, n>=3)."

The conjecture says that each value of a(n) belongs to the indicated tail of A002182.
That sequence lists the positive strict divisor-count records in increasing order, with
offset 1 and first terms 1, 2, 4. Its indices from 3 onward therefore correspond to
strict records at least 4. The A272771 index still starts at 1.
-/

namespace OMA.S_oeis_a272771

/-- The n-th prime in increasing order, with index 1 for the prime 2. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The number of positive divisors, given by A000005 on positive inputs. -/
def divisorCount (k : ℕ) : ℕ := k.divisors.card

/-- The integers in the closed interval with maximal divisor count. -/
def isMaximizer (p k : ℕ) : Prop :=
  k ∈ Finset.Icc p (2 * p) ∧
    ∀ j ∈ Finset.Icc p (2 * p), divisorCount j ≤ divisorCount k

open Classical in
/-- A272771(n), the least maximizer in the interval for the n-th prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.find (show ∃ k, isMaximizer (prime n) k from
    Finset.exists_max_image (Finset.Icc (prime n) (2 * prime n)) divisorCount
      ⟨prime n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)

/-- A002182 membership, expressed as a strict record among positive integers. -/
def highlyComposite (k : ℕ) : Prop :=
  0 < k ∧ ∀ j : ℕ, 0 < j → j < k → divisorCount j < divisorCount k

/-- Every A272771 value is in the tail of A002182 starting at its third term. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 4 ≤ a n ∧ highlyComposite (a n) := by
  sorry

end OMA.S_oeis_a272771

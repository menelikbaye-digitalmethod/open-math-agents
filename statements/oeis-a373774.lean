import Mathlib

/-!
# OEIS A373774: number of primes up to 10^n dividing every Fibonacci-type sequence

Source: https://oeis.org/A373774
Credit: Sudharsan Rajendiran

A373774(n) (offset 1) is the number of terms of A000057 that are at most 10^n, where A000057 lists
the primes that divide at least one term of every Fibonacci sequence, i.e. every integer sequence s
with s(k+2) = s(k+1) + s(k) for all k (starting from any two integers). The entry records the
conjecture (attributed to Kumar, under GRH) that a(n)/A006880(n) tends to (10/19) times Artin's
constant A005596 = Product_{p prime} (1 - 1/(p^2 - p)) = 0.3739558136..., i.e. to
0.1968188492732643621... Here A006880(n) = pi(10^n) is the number of primes at most 10^n.

We state the limit claim itself (without assuming GRH). Conventions: a Fibonacci sequence is
s : ℕ → ℤ with s (k + 2) = s (k + 1) + s k for all k; Artin's constant is the infinite product
over `Nat.Primes` as a `tprod` in ℝ.
-/

namespace OMA.S_oeis_a373774

/-- A000057 membership: p is a prime dividing at least one term of every Fibonacci sequence. -/
def IsA000057 (p : ℕ) : Prop :=
  p.Prime ∧ ∀ s : ℕ → ℤ, (∀ k, s (k + 2) = s (k + 1) + s k) → ∃ k, (p : ℤ) ∣ s k

open Classical in
/-- A373774(n): the number of terms of A000057 in [1, 10^n]. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (10 ^ n)).filter IsA000057).card

/-- A006880(n): the number of primes at most 10^n. -/
def piPow (n : ℕ) : ℕ := Nat.primeCounting (10 ^ n)

/-- Artin's constant (A005596): Product over primes p of (1 - 1/(p^2 - p)). -/
noncomputable def artin : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) ^ 2 - ((p : ℕ) : ℝ)))

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (piPow n : ℝ)) Filter.atTop
      (nhds ((10 / 19 : ℝ) * artin)) := by
  sorry

end OMA.S_oeis_a373774

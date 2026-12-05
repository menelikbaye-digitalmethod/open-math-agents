import Mathlib

/-!
# A282251: Even integers not of the form p + prime(prime(q)) with distinct summands, where p and q are prime.

Source: https://oeis.org/A282251
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A282251 (Andrei-Lucian Dragoi, Feb 10 2017), Conjecture
1: Conjecture 1: This sequence is finite and its largest term is smaller than 2*e^8.

Conventions:
* The sequence has offset 1 (data 2, 4, 6, 10, 20, 26, 32, 56, 80, 86, 116, 122, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* The terms are the positive even integers n that are not p + prime(prime(q)) with p and q prime
  and p != prime(prime(q)) (predicate `T`; the data start at 2). e is the real exponential
  constant, `Real.exp 1`, so 2*e^8 is `2 * Real.exp 8`. Only Conjecture 1 is formalized.
-/

namespace OMA.S_oeis_a282251

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- n is a term of A282251. -/
def T (n : ℕ) : Prop :=
  0 < n ∧ Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ pr (pr q) ∧ n = p + pr (pr q)

/-- The conjecture recorded in A282251. -/
theorem main : Set.Finite {n : ℕ | T n} ∧ ∀ n : ℕ, T n → (n : ℝ) < 2 * Real.exp 8 := by
  sorry

end OMA.S_oeis_a282251

import Mathlib

/-!
# OEIS A376256: Numbers which are the minimum of a cycle in the map x -> phi(sigma(x))

Source: https://oeis.org/A376256
Credit: Sudharsan Rajendiran

A376256 lists the numbers `m` which are the minimum of a cycle of the map `x ↦ φ(σ(x))`.
The entry (Richard R. Forberg, Sep 2024) notes that there are no further terms below 254731536,
that the status of 254731536 is unknown, and conjectures that 254731536 is not a term.
We state this conjecture.

Conventions: `f x = Nat.totient (σ₁ x)`; `m` is the minimum of a cycle of `f` when some iterate
`f^[k] m` with `k > 0` returns to `m` and every iterate `f^[i] m` is at least `m` (the forward
orbit of `m` is then exactly its cycle).
-/

namespace OMA.S_oeis_a376256

/-- The map `x ↦ φ(σ(x))`. -/
def f (x : ℕ) : ℕ := Nat.totient (ArithmeticFunction.sigma 1 x)

/-- `m` is the minimum of a cycle of `f`. -/
def IsCycleMin (m : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ f^[k] m = m ∧ ∀ i : ℕ, m ≤ f^[i] m

theorem main : ¬ IsCycleMin 254731536 := by
  sorry

end OMA.S_oeis_a376256

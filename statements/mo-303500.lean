import Mathlib

/-!
# Does every n x n x n Latin cube contain a Latin transversal?

Source: https://mathoverflow.net/questions/303500
Credit: @JeremyDevs

Question (MathOverflow 303500, Zhi-Wei Sun, 2018). Let `n` be any positive integer. Does every
`n × n × n` Latin cube contain a Latin transversal? (Sun proved this for the subcubes of the
Cayley addition table of `ℤ/Nℤ` and conjectured in 2008 that the answer is positive.)

`main` states the affirmative answer.

Conventions:
* A Latin cube of order `n` is a map `f : Fin n → Fin n → Fin n → Fin n` (symbols `Fin n`) such
  that every line (two coordinates fixed) contains each symbol exactly once.
* A Latin transversal is a set of `n` cells `(i, σ i, τ i)`, no two of which agree in any
  coordinate (`σ, τ` permutations), whose entries are pairwise distinct.
-/

namespace OMA.S_mo_303500

/-- `f` is a Latin cube: each line contains every symbol exactly once. -/
def IsLatinCube (n : ℕ) (f : Fin n → Fin n → Fin n → Fin n) : Prop :=
  (∀ j k, Function.Bijective fun i => f i j k) ∧ (∀ i k, Function.Bijective fun j => f i j k) ∧
    ∀ i j, Function.Bijective fun k => f i j k

/-- Every Latin cube of order `n ≥ 1` has a Latin transversal. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ f : Fin n → Fin n → Fin n → Fin n, IsLatinCube n f →
    ∃ σ τ : Equiv.Perm (Fin n), Function.Injective fun i => f i (σ i) (τ i) := by
  sorry

end OMA.S_mo_303500

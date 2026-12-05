import Mathlib

/-!
# m-thick sets with small n-fold sumsets in finite cyclic groups

Source: https://mathoverflow.net/questions/299049
Credit: @jarrettbranch

The question: *Is it true that for every positive integers n,m there exists a subset A_{n,m} of a
finite cyclic group G having the following two properties: (Σ_n) the n-fold sum
A^{+n} = {x_1+...+x_n : x_1,...,x_n ∈ A} does not coincide with G; (T_m) the set A is m-thick in the
sense that for any subset B ⊂ G of cardinality |B| ≤ m there exists g ∈ G such that g+B ⊂ A?* (The
answer is known to be affirmative for `m = 2`.)

Conventions:
* A finite cyclic group is `ZMod N` for some `N ≥ 1`. (`N = 0` would give `ℤ`, where the question
  is trivial, as the asker remarks.)
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_299049

/-- The `n`-fold sumset of `A` in `ZMod N`. -/
def nfoldSum (N n : ℕ) (A : Set (ZMod N)) : Set (ZMod N) :=
  {s | ∃ x : Fin n → ZMod N, (∀ i, x i ∈ A) ∧ s = ∑ i, x i}

/-- `A` is `m`-thick: every set `B` of at most `m` elements has a translate `g + B ⊆ A`. -/
def Thick (N m : ℕ) (A : Set (ZMod N)) : Prop :=
  ∀ B : Finset (ZMod N), B.card ≤ m → ∃ g : ZMod N, ∀ b ∈ B, g + b ∈ A

/-- The question of mo-299049, in the affirmative: for all positive `n, m` some subset of a finite
cyclic group has `n`-fold sumset different from the group and is `m`-thick. -/
theorem main : ∀ n m : ℕ, 0 < n → 0 < m →
    ∃ N : ℕ, 0 < N ∧ ∃ A : Set (ZMod N), nfoldSum N n A ≠ Set.univ ∧ Thick N m A := by
  sorry

end OMA.S_mo_299049

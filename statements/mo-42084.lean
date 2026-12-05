import Mathlib

/-!
# Counting and understanding commuting functions

Source: https://mathoverflow.net/questions/42084 (Jeff Norden, 13 October 2010).
Credit: @lightsmite

The question asks for references on `cp(n)`, the number of ordered pairs `⟨f, g⟩` of functions
from a set of size `n` to itself with `f ∘ g = g ∘ f` (OEIS A181162). It makes two precise
claims, both stated here as one conjunction:

1. "With some work, we can now show that `cp(n)` is always divisible by `n`."
   (Fix a positive integer `n`.)
2. The "strange fact about the symmetric group `Sₙ`": fix a permutation `σ ∈ Sₙ` and suppose
   that the size of the centralizer of `σ` does not divide `(n-1)!`. Then one of the following
   must hold:
   * there is a prime divisor `p` of `n` such that each of the cycles of `σ` is either a fixed
     point or a cycle of size `p`;
   * `n` is a multiple of 4 and each cycle of `σ` has size 1, 2, or 4.

Formalization notes:
* The set of size `n` is `Fin n`; `cp n` counts ordered pairs, as in the source.
* `n` ranges over positive integers, as the source fixes. (For `n = 0`, `cp 0 = 1` is not
  divisible by `0`.)
* The centralizer of `σ` is `{τ | τ * σ = σ * τ}` in `Equiv.Perm (Fin n)`; `(n - 1).factorial`
  is `(n-1)!`, with `n ≥ 1` so the subtraction does not truncate.
* `σ.cycleType` is the multiset of lengths of the nontrivial cycles of `σ` (fixed points are not
  listed), so "each cycle is a fixed point or a `p`-cycle" is `∀ k ∈ σ.cycleType, k = p`, and
  "each cycle has size 1, 2 or 4" is `∀ k ∈ σ.cycleType, k = 2 ∨ k = 4`.
* Checked numerically before writing: `cp n` for `n = 0..4` is `1, 1, 10, 141, 2824`, matching
  A181162; claim 2 has no counterexample among all cycle types with `n ≤ 40`.
-/

namespace OMA.S_mo_42084

/-- `cp n`: the number of ordered pairs `(f, g)` of maps `Fin n → Fin n` with `f ∘ g = g ∘ f`. -/
def cp (n : ℕ) : ℕ :=
  Fintype.card {fg : (Fin n → Fin n) × (Fin n → Fin n) // fg.1 ∘ fg.2 = fg.2 ∘ fg.1}

/-- The size of the centralizer of `σ` in the symmetric group on `Fin n`. -/
def centralizerCard {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  Fintype.card {τ : Equiv.Perm (Fin n) // τ * σ = σ * τ}

theorem main :
    (∀ n : ℕ, 0 < n → n ∣ cp n) ∧
    (∀ n : ℕ, 0 < n → ∀ σ : Equiv.Perm (Fin n),
      ¬ centralizerCard σ ∣ (n - 1).factorial →
        (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k ∈ σ.cycleType, k = p) ∨
        (4 ∣ n ∧ ∀ k ∈ σ.cycleType, k = 2 ∨ k = 4)) := by
  sorry

end OMA.S_mo_42084

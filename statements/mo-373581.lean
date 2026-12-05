import Mathlib

/-!
# Is there a short proof for the permutation invariance of this combinatorial map?

Source: https://mathoverflow.net/questions/373581 (Sebastien Palcoux, 8 October 2020).

For a positive integer `n` and integers `c₁, c₂, c₃, c₄` with `1 ≤ cᵢ ≤ n`, the question defines

`fₙ(c₁, c₂, c₃, c₄) = δ(c₁, c₂) δ(c₃, c₄) - # { |2n + 1 - 2|x|| : x ∈ {c₁ + c₂, c₃ + c₄, c₁ - c₂, c₃ - c₄} }`

where `δ` is the Kronecker delta and `#` is the number of distinct values. The problem is to show
that `fₙ` is invariant under every permutation `σ ∈ S₄` of its four arguments,
`fₙ(c₁, c₂, c₃, c₄) = fₙ(c_{σ(1)}, c_{σ(2)}, c_{σ(3)}, c_{σ(4)})`; the question checked it by
computer for `n < 100` and asks for a proof. `main` states this invariance for every `n`.

Conventions: the arguments are indexed by `Fin 4` (so `c 0, c 1, c 2, c 3` are `c₁, c₂, c₃, c₄`),
and permuting them by `σ` is `c ∘ σ`.
-/

namespace OMA.S_mo_373581

/-- The map `fₙ` of the question. -/
def f (n : ℕ) (c : Fin 4 → ℤ) : ℤ :=
  (if c 0 = c 1 then 1 else 0) * (if c 2 = c 3 then 1 else 0) -
    ((({c 0 + c 1, c 2 + c 3, c 0 - c 1, c 2 - c 3} : Finset ℤ).image
      fun x => abs (2 * (n : ℤ) + 1 - 2 * |x|)).card : ℤ)

/-- `fₙ` is invariant under all permutations of its four arguments in `{1, …, n}`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ c : Fin 4 → ℤ, (∀ i, 1 ≤ c i ∧ c i ≤ n) →
      ∀ σ : Equiv.Perm (Fin 4), f n (c ∘ σ) = f n c := by
  sorry

end OMA.S_mo_373581

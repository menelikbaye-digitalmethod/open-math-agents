import Mathlib

/-!
# Sums of injective modules (MathOverflow 7279)

Source: https://mathoverflow.net/questions/7279
-- Credit: @max-otc

Leonid Positselski asks under what assumptions on a noncommutative ring `R` a countable
direct sum of injective left `R`-modules necessarily has finite injective dimension.
Mark Hovey comments that this question is equivalent to asking when the left modules of finite
injective dimension are closed under countable direct sums. Positselski's reply gives a
counterexample: over a Noetherian ring having modules of arbitrarily high finite injective
dimension, a countable sum of such modules has infinite injective dimension.

Claim stated here (Hovey's equivalence), for every ring `R`:
every countable direct sum of injective left `R`-modules has finite injective dimension
if and only if
every countable direct sum of left `R`-modules of finite injective dimension has finite
injective dimension.

Conventions: `InjDimLE R n M` means that the left `R`-module `M` has injective dimension
at most `n`: for `n = 0` it is injective, and for `n + 1` it embeds in an injective module
whose cokernel has injective dimension at most `n`.
-/

universe u

namespace OMA.S_mo_7279

/-- `InjDimLE R n M`: the left `R`-module `M` has injective dimension at most `n`. -/
def InjDimLE (R : Type u) [Ring R] : ℕ → (M : Type u) → [AddCommGroup M] → [Module R M] → Prop
  | 0, M, _, _ => Module.Injective R M
  | n + 1, M, _, _ =>
      ∃ (I : Type u) (_ : AddCommGroup I) (_ : Module R I),
        ∃ f : M →ₗ[R] I, Function.Injective f ∧ Module.Injective R I ∧
          InjDimLE R n (I ⧸ LinearMap.range f)

theorem main : ∀ (R : Type u) [Ring R],
    (∀ (M : ℕ → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, Module.Injective R (M i)) →
          ∃ n : ℕ, InjDimLE R n (DirectSum ℕ M)) ↔
    (∀ (M : ℕ → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, ∃ n : ℕ, InjDimLE R n (M i)) →
          ∃ n : ℕ, InjDimLE R n (DirectSum ℕ M)) := by
  sorry

end OMA.S_mo_7279

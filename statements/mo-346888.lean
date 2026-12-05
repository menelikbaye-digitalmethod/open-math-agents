import Mathlib

/-!
# Pointwise subsequence convergence and the splitting number

Source: https://mathoverflow.net/questions/346888
Credit: @marcusbuffett

For an infinite index set `A`, every sequence of functions on `A` into
a Polish metric space with pointwise totally bounded range has a
pointwise convergent subsequence exactly when no splitting family is
indexed by `A`. Thus the least cardinality of the domain for which the
property fails is the splitting number. A splitting family is written
using increasing enumerations of infinite subsets of the naturals.
-/

namespace OMA.S_mo_346888

open Filter Set

def IsSplittingFamily {A : Type} (s : A → Set ℕ) : Prop :=
  ∀ σ : ℕ → ℕ, StrictMono σ →
    ∃ a, (∃ᶠ n in atTop, σ n ∈ s a) ∧ (∃ᶠ n in atTop, σ n ∉ s a)

theorem main :
    ∀ (A : Type) [Infinite A],
      (∀ (X : Type) [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
        (f : ℕ → A → X),
        (∀ a, TotallyBounded (range fun n => f n a)) →
        ∃ (σ : ℕ → ℕ) (g : A → X), StrictMono σ ∧
          ∀ a, Tendsto (fun n => f (σ n) a) atTop (nhds (g a))) ↔
      ¬ ∃ s : A → Set ℕ, IsSplittingFamily s := by
  sorry

end OMA.S_mo_346888

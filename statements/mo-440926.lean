import Mathlib

/-!
# Can every Borel set be partitioned into $\leq\!\aleph_1$ $F_{\sigma \delta}$ sets?

Source: https://mathoverflow.net/questions/440926
Credit: @jwr404

We formalize the headline question (Question 2 of the post): can every Borel subset `B ⊆ ℝ`
be partitioned into at most `ℵ₁` `F_{σδ}` subsets of `ℝ`? (Countable Borel sets are trivially
partitioned into at most `ℵ₀ ≤ ℵ₁` singletons, which are closed and hence `F_{σδ}`, so this
is equivalent to Question 2 for uncountable Borel sets. We leave out Question 1 on `G_δ` sets
and Question 3 on (co)analytic sets of bounded Borel complexity.)
-/

namespace OMA.S_mo_440926

open Cardinal

/-- A subset of `ℝ` is `F_σ` if it is a countable union of closed sets. -/
def IsFσ (S : Set ℝ) : Prop :=
  ∃ C : ℕ → Set ℝ, (∀ n, IsClosed (C n)) ∧ S = ⋃ n, C n

/-- A subset of `ℝ` is `F_{σδ}` if it is a countable intersection of `F_σ` sets. -/
def IsFσδ (S : Set ℝ) : Prop :=
  ∃ F : ℕ → Set ℝ, (∀ n, IsFσ (F n)) ∧ S = ⋂ n, F n

theorem main :
    ∀ B : Set ℝ, MeasurableSet B →
      ∃ P : Set (Set ℝ),
        #P ≤ aleph 1 ∧
        (∀ S ∈ P, S.Nonempty ∧ IsFσδ S) ∧
        P.PairwiseDisjoint id ∧
        ⋃₀ P = B := by
  sorry

end OMA.S_mo_440926

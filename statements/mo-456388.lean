import Mathlib

/-!
# The Dunford–Pettis property and multiplier algebras

Source: https://mathoverflow.net/questions/456388

The question concerns a weakly null sequence in the dual and a weak-star
null sequence in the multiplier algebra. The dual Dunford–Pettis
hypothesis uses the sequential characterization by pairings with weakly
null sequences in the bidual.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_456388

open Filter
open scoped Topology

/-- Weak nullity tested by every continuous linear functional. -/
def WeaklyNull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (u : ℕ → E) : Prop :=
  ∀ f : StrongDual ℂ E, Tendsto (fun n => f (u n)) atTop (𝓝 0)

/-- Sequential characterization of the Dunford–Pettis property for the dual of `A`. -/
def DualHasDunfordPettis (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ (y : ℕ → StrongDual ℂ A) (x : ℕ → StrongDual ℂ (StrongDual ℂ A)),
    WeaklyNull y → WeaklyNull x → Tendsto (fun n => x n (y n)) atTop (𝓝 0)

/-- A bidual element is a multiplier when its left and right products with every
element of `A` are represented by elements of `A`. The two products are expressed
by transposing the corresponding multiplication maps on `A`. -/
def IsMultiplier {A : Type*} [NonUnitalCStarAlgebra A]
    (x : StrongDual ℂ (StrongDual ℂ A)) : Prop :=
  ∀ a : A, ∃ b c : A, ∀ f : StrongDual ℂ A,
    x (f.comp ((ContinuousLinearMap.mul ℂ A).flip a)) = f b ∧
    x (f.comp (ContinuousLinearMap.mul ℂ A a)) = f c

/-- Pairings tend to zero under the stated weak and weak-star convergence hypotheses. -/
theorem main :
    ∀ (A : Type*) [NonUnitalCStarAlgebra A], DualHasDunfordPettis A →
      ∀ (y : ℕ → StrongDual ℂ A) (x : ℕ → StrongDual ℂ (StrongDual ℂ A)),
        WeaklyNull y → (∀ n, IsMultiplier (x n)) →
        (∀ f : StrongDual ℂ A, Tendsto (fun n => x n f) atTop (𝓝 0)) →
        Tendsto (fun n => x n (y n)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_456388

import Mathlib

/-!
# Transfinite divisibility in right modules

Source: https://mathoverflow.net/questions/360060
Credit: @Rainbows4Blood

A right module over a unital ring is represented as a left module over its
opposite ring. All module carriers, indexing sets, and ordinals are taken
relative to the same universe.
-/

namespace OMA.S_mo_360060

universe u

/-- The underlying set of the stage at ordinal `α`. The image of a stage under
right multiplication by `s` need only be an additive subgroup. -/
noncomputable def stage {R : Type u} [Ring R] (s : R)
    (M : ModuleCat.{u} Rᵐᵒᵖ) (α : Ordinal.{u}) : Set M :=
  Ordinal.limitRecOn (motive := fun _ => Set M) α Set.univ
    (fun _ S => (fun x : M => MulOpposite.op s • x) '' S)
    (fun β _ earlier => {x | ∀ γ, ∀ h : γ < β, x ∈ earlier γ h})

/-- Condition 1. The chain of images on the regular right module fails to
stabilize at every finite stage. -/
def infiniteRegularRank (R : Type u) [Ring R] : Prop :=
  ∃ s : R, ∀ n : ℕ,
    Set.range (fun x : R => x * s ^ n) ≠ Set.range (fun x : R => x * s ^ (n+1))

/-- Condition 3. A single ring element has modules of unbounded divisibility
rank. Unequal consecutive stages at `α` mean the rank is greater than `α`. -/
def unboundedRanks (R : Type u) [Ring R] : Prop :=
  ∃ s : R, ∀ α : Ordinal.{u}, ∃ M : ModuleCat.{u} Rᵐᵒᵖ, stage s M α ≠ stage s M (α+1)

/-- Pointed modules are weakly equivalent if each distinguished element can
be sent to the other by a right-linear map. -/
def weaklyEquivalent {R : Type u} [Ring R] (M N : ModuleCat.{u} Rᵐᵒᵖ)
    (x : M) (y : N) : Prop :=
  (∃ f : M →ₗ[Rᵐᵒᵖ] N, f x = y) ∧ (∃ g : N →ₗ[Rᵐᵒᵖ] M, g y = x)

/-- Condition 4. Every set-indexed family of pointed modules misses a weak
equivalence class. -/
def properClassOfPointedModules (R : Type u) [Ring R] : Prop :=
  ∀ (I : Type u) (M : I → ModuleCat.{u} Rᵐᵒᵖ) (x : ∀ i, M i),
    ∃ (N : ModuleCat.{u} Rᵐᵒᵖ) (y : N), ∀ i, ¬ weaklyEquivalent (M i) N (x i) y

/-- Question 1 asks for the implication from condition 1 to condition 3 in
the noncommutative case. Question 2 asks for the implication from condition
4 to condition 3 for an arbitrary unital ring. -/
theorem main :
    ∀ (R : Type u) [Ring R],
      ((∃ a b : R, a * b ≠ b * a) → infiniteRegularRank R → unboundedRanks R) ∧
      (properClassOfPointedModules R → unboundedRanks R) := by
  sorry

end OMA.S_mo_360060

import Mathlib

/-! # Base decomposition of matroids
Source: https://mathoverflow.net/questions/241766 -/

namespace OMA.S_mo_241766

/-- A system of distinct representatives of `I` whose represented set is `B`. -/
def Represents {α : Type*} {k : ℕ} (I : Fin k → Set α) (B : Set α)
    (b : Fin k → α) : Prop :=
  Function.Injective b ∧ Set.range b = B ∧ ∀ i, b i ∈ I i

/-- The complement of the union of any `J` has rank at most `k - |J|`,
expressed by bounding every independent subset of that complement. -/
def RankTest {α : Type*} (M : Matroid α) {k : ℕ} (I : Fin k → Set α) : Prop :=
  ∀ J : Finset (Fin k), ∀ A : Set α, M.Indep A →
    A ⊆ M.E \ (⋃ i ∈ J, I i) → A.ncard ≤ k - J.card

/-- No nonidentity permutation of the representatives remains compatible
with the slots. Equivalently, there is no alternating cycle. -/
def Rigid {α : Type*} {k : ℕ} (I : Fin k → Set α) (b : Fin k → α) : Prop :=
  ∀ p : Equiv.Perm (Fin k), (∀ i, b (p i) ∈ I i) → p = 1

/-- Hall's rank characterization of generating independent sets, together
with the permutation obstruction characterizing uniqueness. The ground set
need not be finite; the matroid has finite rank `k`. -/
theorem main :
    ∀ {α : Type*} (M : Matroid α) (k : ℕ),
      (∀ B, M.IsBase B → B.Finite ∧ B.ncard = k) →
      ∀ I : Fin k → Set α, (∀ i, M.Indep (I i)) →
        ((∀ B, M.IsBase B → ∃ b, Represents I B b) ↔ RankTest M I) ∧
        ((∀ B, M.IsBase B → ∃! b, Represents I B b) ↔
          RankTest M I ∧ ∀ B, M.IsBase B → ∀ b, Represents I B b → Rigid I b) := by sorry

end OMA.S_mo_241766

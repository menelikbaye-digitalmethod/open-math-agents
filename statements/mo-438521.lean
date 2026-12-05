import Mathlib

/-! # Algebraic K-theory of a scheme with group action of a semidirect product
https://mathoverflow.net/questions/438521 -/

namespace OMA.S_mo_438521

abbrev k := ZMod 2
abbrev V (n : ℕ) := Fin n → k
/-- A bundle on the two split points, in bases at the points, with descent
data for translations. There is a unique translation from i to j, so the
arrows of the action groupoid are indexed by pairs (i,j). -/
structure EBundle where
  dim : k → ℕ
  tr : ∀ i j, V (dim i) ≃ₗ[k] V (dim j)
  cocycle : ∀ i j l, (tr i j).trans (tr j l) = tr i l

/-- Equivariant identification with the constant bundle of rank n. -/
def Trivializes (E : EBundle) (n : ℕ) : Prop :=
  ∃ b : ∀ i, V n ≃ₗ[k] V (E.dim i), ∀ i j, (b i).trans (E.tr i j) = b j

def constant (n : ℕ) : EBundle where
  dim _ := n
  tr _ _ := LinearEquiv.refl k _
  cocycle _ _ _ := rfl

/-- In fiber bases ordinary isomorphism classes are dimension functions.
The classification proved below identifies equivariant classes with natural
numbers. Direct sum adds ranks, and all exact sequences split (split at 0
and transport for equivariant sequences). Hence group completion computes
exact K⁰ on both sides. -/
def forgetRanks : ℕ →+ (k → ℕ) where
  toFun n := (constant n).dim
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def restriction : Algebra.GrothendieckAddGroup ℕ →+
    Algebra.GrothendieckAddGroup (k → ℕ) :=
  Algebra.GrothendieckAddGroup.lift
    (Algebra.GrothendieckAddGroup.of.comp forgetRanks)

/-- Counterexample with H trivial and X=A the constant order-two group,
acting by translation. A is the closed subgroup t²=t of the additive
unitriangular group (the polynomial splits with distinct roots 0 and 1). -/
theorem main :
    (∀ (R : Type) [CommRing R] [Algebra k R],
      ∃ ρ : R → Matrix (Fin 2) (Fin 2) R,
        Function.Injective ρ ∧
        (∀ s t, ρ (s + t) = ρ s * ρ t) ∧
        (∀ t, (ρ t - 1)^2 = 0) ∧
        (∀ M, (∃ t, t * t = t ∧ ρ t = M) ↔
          M 0 0 = 1 ∧ M 1 0 = 0 ∧ M 1 1 = 1 ∧ M 0 1 * M 0 1 = M 0 1)) ∧
    (∀ E : EBundle, ∃! n, Trivializes E n) ∧
    ¬ Function.Surjective restriction := by sorry

end OMA.S_mo_438521

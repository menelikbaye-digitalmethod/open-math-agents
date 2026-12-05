import Mathlib

namespace OMA.S_wp_dade_s_conjecture

open scoped BigOperators

universe u

/-- An irreducible complex character identified by its values, with its positive degree. -/
structure IrreducibleCharacter (G : Type u) [Group G] where
  degree : ℕ
  positive : 0 < degree
  values : G → ℂ
  realized : ∃ ρ : Representation ℂ G (Fin degree → ℂ),
    ρ.IsIrreducible ∧ values = ρ.character

abbrev AlgebraicIntegers := integralClosure ℤ ℂ

def Congruent (P : Ideal AlgebraicIntegers) (x y : ℂ) : Prop :=
  ∃ a : AlgebraicIntegers, a ∈ P ∧ (a : ℂ) = x - y

noncomputable def centralValue {G : Type u} [Group G] (χ : IrreducibleCharacter G)
    (g : G) : ℂ :=
  (Nat.card {h : G // IsConj g h} : ℂ) * χ.values g / (χ.degree : ℂ)

def SameBlock {G : Type u} [Group G] (P : Ideal AlgebraicIntegers)
    (χ ψ : IrreducibleCharacter G) : Prop :=
  ∀ g, Congruent P (centralValue χ g) (centralValue ψ g)

/-- The class sum restricted from G to H, evaluated at the local central character. -/
noncomputable def restrictedCentralValue {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (φ : IrreducibleCharacter H) (g : G) : ℂ := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  exact (∑ h : H, if IsConj g (h : G) then φ.values h else 0) / (φ.degree : ℂ)

def InducesToBlock {G : Type u} [Group G] [Finite G] (P : Ideal AlgebraicIntegers)
    (H : Subgroup G) (φ : IrreducibleCharacter H) (χ : IrreducibleCharacter G) : Prop :=
  ∀ g, Congruent P (restrictedCentralValue H φ g) (centralValue χ g)

noncomputable def defect {G : Type u} [Group G] (p : ℕ) (χ : IrreducibleCharacter G) : ℕ :=
  padicValNat p (Nat.card G) - padicValNat p χ.degree

def TrivialPCore {G : Type u} [Group G] (p : ℕ) : Prop :=
  ∀ P : Subgroup G, P.Normal → IsPGroup p P → P = ⊥

/-- The chain starts at the trivial subgroup, which is kept implicit. -/
def IsPChain {G : Type u} [Group G] (p : ℕ) (C : List (Subgroup G)) : Prop :=
  C.Pairwise (· < ·) ∧ ∀ P ∈ C, P ≠ ⊥ ∧ IsPGroup p P

noncomputable def chainNormalizer {G : Type u} [Group G] (C : List (Subgroup G)) : Subgroup G :=
  C.foldr (fun P H => Subgroup.normalizer (P : Set G) ⊓ H) ⊤

noncomputable def localCount {G : Type u} [Group G] [Finite G] (p d : ℕ)
    (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G) (H : Subgroup G) : ℕ :=
  Nat.card {φ : IrreducibleCharacter H // defect p φ = d ∧ InducesToBlock P H φ χ}

/-- Multiplication by the chain stabilizer's order turns each conjugacy orbit's
total weight into the same factor, the order of G. -/
noncomputable def alternatingCount {G : Type u} [Group G] [Finite G]
    (p d : ℕ) (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G) : ℤ := by
  classical
  exact ∑ᶠ C : List (Subgroup G), if IsPChain p C then
    let H := chainNormalizer C
    (-1 : ℤ)^C.length * (Nat.card H : ℤ) * (localCount p d P χ H : ℤ)
  else 0

/-- The ordinary blockwise form of Dade's conjecture. -/
theorem main :
    ∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime → TrivialPCore (G := G) p →
      ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
      ∀ (χ : IrreducibleCharacter G),
        (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
        ∀ d : ℕ, alternatingCount p d P χ = 0 := by
  sorry

end OMA.S_wp_dade_s_conjecture

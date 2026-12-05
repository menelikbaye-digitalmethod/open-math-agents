import Mathlib

/-!
# Ordinary character tables and permutation characters

Source: https://mathoverflow.net/questions/80969 .
Counterexample due to Tim Dokchitser, https://mathoverflow.net/questions/80969#comment207627_80969 .
The groups of order eight are identified as sets by matching rotations to powers
of a and reflections to the other coset. This identifies all ordinary complex
characters on every finite-dimensional coordinate space. In particular, it
identifies the irreducible rows: irreducible characters are the nonzero characters
of squared norm one, and the element bijection preserves that norm. Nevertheless
the explicitly given four-point permutation character on the square has no
permutation realization on the quaternion side.
-/

namespace OMA.S_mo_80969

abbrev D := DihedralGroup 4
abbrev Q := QuaternionGroup 2

def elementEquiv : DihedralGroup 4 ≃ QuaternionGroup 2 where
  toFun
    | .r i => .a i
    | .sr i => .xa i
  invFun
    | .a i => .r i
    | .xa i => .sr i
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro (i | i) <;> rfl

def fixedCount {d : ℕ} (p : Equiv.Perm (Fin d)) : ℕ :=
  (Finset.univ.filter fun i => p i = i).card

def permChar (G : Type*) [Group G] (f : G → ℕ) : Prop :=
  ∃ d : ℕ, ∃ ρ : G →* Equiv.Perm (Fin d), ∀ g, fixedCount (ρ g) = f g

def reflectionChar : D → ℕ
  | .r i => if i = 0 then 4 else 0
  | .sr i => if i = 0 ∨ i = 2 then 2 else 0

def quaternionChar : Q → ℕ
  | .a i => if i = 0 then 4 else 0
  | .xa i => if i = 0 ∨ i = 2 then 2 else 0


theorem main :
    (∀ d : ℕ, ∃ e : Representation ℂ D (Fin d → ℂ) ≃ Representation ℂ Q (Fin d → ℂ),
      (∀ ρ g, (e ρ).character (elementEquiv g) = ρ.character g) ∧
      (∀ ρ, Representation.IsIrreducible (e ρ) ↔ Representation.IsIrreducible ρ)) ∧
    (∀ g : D, quaternionChar (elementEquiv g) = reflectionChar g) ∧
    permChar D reflectionChar ∧ ¬ permChar Q quaternionChar := by
  sorry

end OMA.S_mo_80969

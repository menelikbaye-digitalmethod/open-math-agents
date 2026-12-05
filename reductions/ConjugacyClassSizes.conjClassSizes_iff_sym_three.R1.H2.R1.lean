import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1

/-!
# Reduction ConjugacyClassSizes.conjClassSizes_iff_sym_three.R1.H2.R1

A finite nontrivial centerless group cannot be a 2-group (since nontrivial finite
p-groups have nontrivial center), so its order has an odd prime divisor `p ≥ 3`.
Combined with `Even (Nat.card G)`, this forces `6 ≤ Nat.card G` (ruling out all
groups of order `< 6`). Moreover, `Subgroup.center G = ⊥` with `Nontrivial G`
implies `G` is non-abelian, and rationality at `n = Nat.card G - 1` yields that
every element is conjugate to its inverse.
-/

namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1

open ConjugacyClassSizes

def H1 : Prop :=
  (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], HasDistinctConjClassSizes G →
    (∀ (x : G) (n : ℕ), (Nat.card G).Coprime n → IsConj x (x ^ n)) →
    Subgroup.center G = ⊥ → Even (Nat.card G) →
    6 ≤ Nat.card G →
    (∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G) →
    (∃ g h : G, g * h ≠ h * g) →
    (∀ x : G, IsConj x x⁻¹) →
    Nonempty (G ≃* Equiv.Perm (Fin 3))) →
  (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], HasDistinctConjClassSizes G →
    (∀ (x : G) (n : ℕ), (Nat.card G).Coprime n → IsConj x (x ^ n)) →
    Subgroup.center G = ⊥ → Even (Nat.card G) →
    Nonempty (G ≃* Equiv.Perm (Fin 3)))

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], HasDistinctConjClassSizes G →
    (∀ (x : G) (n : ℕ), (Nat.card G).Coprime n → IsConj x (x ^ n)) →
    Subgroup.center G = ⊥ → Even (Nat.card G) →
    6 ≤ Nat.card G →
    (∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G) →
    (∃ g h : G, g * h ≠ h * g) →
    (∀ x : G, IsConj x x⁻¹) →
    Nonempty (G ≃* Equiv.Perm (Fin 3))

theorem main : H1 → H2 → OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1

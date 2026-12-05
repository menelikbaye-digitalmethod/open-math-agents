import Mathlib

/-!
# Nonzero Laurent and rational identities of complex matrix algebras

Source: https://mathoverflow.net/questions/331644
Credit: @marcusbuffett
-/

namespace OMA.S_mo_331644

open Equiv

abbrev Degree (n : ℕ) := Fin (n*n+1)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def inverseWord {k : ℕ} (σ : Perm (Fin k)) : FreeGroup (Fin k) :=
  FreeGroup.mk (List.ofFn fun i => (σ i, false))

noncomputable def laurent (k : ℕ) : MonoidAlgebra ℤ (FreeGroup (Fin k)) :=
  ∑ σ : Perm (Fin k), MonoidAlgebra.single (inverseWord σ) (Equiv.Perm.sign σ).val

noncomputable def alternatingProduct {k : ℕ} {R : Type} [Ring R] (x : Fin k → R) : R :=
  ∑ σ : Perm (Fin k), Equiv.Perm.sign σ • (List.ofFn fun i => x (σ i)).prod

/-- The alternating sum of products of inverse variables is a nonzero
Laurent polynomial. Substitution of differences for the variables gives a
rational identity with a nonempty domain. Setting the second tuple to zero
recovers the Laurent identity on invertible matrices. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      laurent (n*n+1) ≠ 0 ∧
      (∀ X Y : Degree n → Mat n, (∀ i, IsUnit (X i - Y i)) →
        alternatingProduct (fun i => (X i - Y i)⁻¹) = 0) ∧
      (∃ X Y : Degree n → Mat n, ∀ i, IsUnit (X i - Y i)) := by
  sorry

end OMA.S_mo_331644

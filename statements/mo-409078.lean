import Mathlib

/-!
# Counting colorings of a matrix up to row and column permutation

Source: MathOverflow question 409078 (https://mathoverflow.net/questions/409078).
Given any prescribed multiplicity of each color, the number of distinct
matrices up to row and column swaps is the average, over pairs of permutations,
of the number of admissible colorings constant along each cycle of the
induced permutation of the cells.
-/

namespace OMA.S_mo_409078

open Equiv

def Colorings (m n k : ℕ) (counts : Fin k → ℕ) :=
  {A : Fin m × Fin n → Fin k // ∀ j, Nat.card {x // A x = j} = counts j}

abbrev Perms (m n : ℕ) := Perm (Fin m) × Perm (Fin n)

def permute {m n : ℕ} (g : Perms m n) : Perm (Fin m × Fin n) :=
  Equiv.prodCongr g.1 g.2

def act {m n k : ℕ} {counts : Fin k → ℕ} (g : Perms m n)
    (A : Colorings m n k counts) : Colorings m n k counts :=
  ⟨fun x ↦ A.val ((permute g).symm x), by
    intro j
    rw [← A.property j]
    exact Nat.card_congr ((permute g).symm.subtypeEquiv (fun _ ↦ Iff.rfl))⟩

instance {m n k : ℕ} {counts : Fin k → ℕ} :
    MulAction (Perms m n) (Colorings m n k counts) where
  smul := act
  one_smul A := by apply Subtype.ext; rfl
  mul_smul g h A := by apply Subtype.ext; rfl

theorem main :
    ∀ (m n k : ℕ) (counts : Fin k → ℕ),
      Nat.card (MulAction.orbitRel.Quotient (Perms m n) (Colorings m n k counts)) *
          (m.factorial * n.factorial) =
        ∑ g : Perms m n,
          Nat.card {A : Colorings m n k counts // ∀ x, A.val (permute g x) = A.val x} := by
  sorry

end OMA.S_mo_409078

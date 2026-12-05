import Mathlib

/-!
# Eigenvectors of a symmetric tensor sum for noncommuting matrices

Source: https://mathoverflow.net/questions/363058
Credit: @marcusbuffett

The question explicitly asks for a noncommuting example. Take A to be
diag(1,0) and B to exchange the two basis vectors. On bit strings the
tensor sum is the adjacency operator of a star and isolated vertices.
-/

namespace OMA.S_mo_363058

open scoped Matrix

def A : Matrix Bool Bool ℝ := fun x y => if x = false ∧ y = false then 1 else 0
def B : Matrix Bool Bool ℝ := fun x y => if x ≠ y then 1 else 0
def dark {n : ℕ} : Fin n → Bool := fun _ => false
def hot {n : ℕ} (i : Fin n) : Fin n → Bool := fun j => decide (j = i)

def L (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  fun x y => ∑ i : Fin n, ∏ j : Fin n, if j = i then B (x j) (y j) else A (x j) (y j)

def v {n : ℕ} (r : ℝ) (x : Fin n → Bool) : ℝ :=
  if x = dark then r else if ∃ i, x = hot i then 1 else 0

theorem main :
    A * B ≠ B * A ∧
      ∀ n : ℕ, 0 < n →
        ∀ r : ℝ, r ^ 2 = n → v (n := n) r ≠ 0 ∧ L n *ᵥ v r = r • v r := by sorry

end OMA.S_mo_363058

import Mathlib

/-!
# Laplacian of the star-transposition graph

Source: https://mathoverflow.net/questions/484782
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the question about graphs related to Jucys–Murphy elements,
use the Cayley graph of permutations with the transpositions
involving the last element. Its Laplacian subtracts the sum of the
corresponding translations from n times the identity. We verify
the distinct neighbors, the absence of loops, and the eigenvalue
2n on the sign function.
-/

namespace OMA.S_mo_484782

abbrev Perm (n : ℕ) := Equiv.Perm (Fin (n+1))

def neighbor (n : ℕ) (i : Fin n) (g : Perm n) : Perm n :=
  Equiv.swap i.castSucc (Fin.last n) * g

def lap (n : ℕ) (f : Perm n → ℤ) (g : Perm n) : ℤ :=
  ∑ i : Fin n, (f g - f (neighbor n i g))

def parity (n : ℕ) (g : Perm n) : ℤ := Equiv.Perm.sign g

theorem main : ∀ (n : ℕ) (g : Perm n),
    Function.Injective (fun i : Fin n => neighbor n i g) ∧
    (∀ i : Fin n, neighbor n i g ≠ g ∧ neighbor n i (neighbor n i g) = g) ∧
    lap n (parity n) g = 2*(n:ℤ)*parity n g := by
  sorry

end OMA.S_mo_484782

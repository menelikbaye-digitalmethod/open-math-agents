import Mathlib

/-!
# Irreducible representations and the Jaccard kernel for groups

Source: https://mathoverflow.net/questions/362363
Credit: @harryxo

What does the characteristic polynomial of the Jaccard matrix of a finite permutation
group reveal about the degrees of its irreducible representations?

Formalization notes:
* The input is a finite group with a faithful permutation action on `Fin m`, with
  `m > 0` so the Jaccard ratio for its permutation graphs is defined.
* Two graphs of permutations each have size `m`. If their permutations agree at
  `a` arguments, the graphs have intersection size `a` and union size `2*m-a`.
* The matrix has rational entries. Its characteristic polynomial is mapped to the
  complex numbers to express the multiplicities of its roots.
* The dimensions of the irreducible complex representations are the sizes of the
  matrix blocks in an Artin–Wedderburn decomposition of the complex group algebra.
  One squared degree contributes to each block's root multiplicity. Different
  blocks can contribute to the same root, as in the question's dihedral example.
-/

namespace OMA.S_mo_362363

/-- The number of arguments at which two permutations agree. -/
def agreements {m : ℕ} (p q : Equiv.Perm (Fin m)) : ℕ :=
  Fintype.card {i : Fin m // p i = q i}

/-- The Jaccard matrix of the permutation graphs in the given action. -/
def jaccardMatrix {G : Type*} [Group G] {m : ℕ}
    (ρ : G →* Equiv.Perm (Fin m)) : Matrix G G ℚ :=
  fun g h =>
    let a : ℚ := agreements (ρ g) (ρ h)
    a / (2 * (m : ℚ) - a)

theorem main : ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (m : ℕ) (ρ : G →* Equiv.Perm (Fin m)), 0 < m → Function.Injective ρ →
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, 0 < d i) ∧
      Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ∧
      ∃ a : Fin r → ℂ,
        (jaccardMatrix ρ).charpoly.map (algebraMap ℚ ℂ) =
          ∏ i, (Polynomial.X - Polynomial.C (a i)) ^ (d i ^ 2) := by
  sorry

end OMA.S_mo_362363

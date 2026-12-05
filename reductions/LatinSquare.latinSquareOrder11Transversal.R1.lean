import FormalConjectures.Paper.LatinSquare

/-!
Credit: @LordMike

Ryser's conjecture in its smallest open order, 11: every Latin square of order 11 has a
transversal. Split by the algebraic structure of the square, as in the merged reduction
LatinSquare.oddOrderLatinSquareTransversal.R1 for all odd orders.

* H1 (classical): a Latin square of order 11 isotopic to the Cayley table of a group,
  L i j = γ (α i * β j), has a transversal. In a group of odd order squaring is a bijection, so the
  cells (i, β⁻¹ (α i)) carry the distinct symbols γ (α i * α i) (Euler for cyclic groups; the only
  group of order 11 is cyclic). This is the easy half of the Hall-Paige theory, not progress.
* H2 (open): Latin squares of order 11 that are not isotopic to any group table. Ryser's
  conjecture is verified only up to order 9, so this is where the open problem lives.
-/

namespace OMA.R_LatinSquare_latinSquareOrder11Transversal_R1

open LatinSquare

/-- Group-based squares of order 11 have a transversal. -/
def H1 : Prop :=
  ∀ L : LatinSquare 11,
    (∃ (G : Type) (_ : Group G) (α β : Fin 11 ≃ G) (γ : G ≃ Fin 11),
      ∀ i j, L.mat i j = γ (α i * β j)) →
    ∃ σ, IsTransversal L σ

/-- The open remainder: squares of order 11 not isotopic to a group table. -/
def H2 : Prop :=
  ∀ L : LatinSquare 11,
    (¬ ∃ (G : Type) (_ : Group G) (α β : Fin 11 ≃ G) (γ : G ≃ Fin 11),
      ∀ i j, L.mat i j = γ (α i * β j)) →
    ∃ σ, IsTransversal L σ

theorem main : H1 → H2 → type_of% @LatinSquare.latinSquareOrder11Transversal := by
  intro h1 h2 L
  by_cases h : ∃ (G : Type) (_ : Group G) (α β : Fin 11 ≃ G) (γ : G ≃ Fin 11),
      ∀ i j, L.mat i j = γ (α i * β j)
  · exact h1 L h
  · exact h2 L h

end OMA.R_LatinSquare_latinSquareOrder11Transversal_R1

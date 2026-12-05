import Mathlib

/-!
# Ideal membership for products of determinants over finite fields

Moh514, MathOverflow 63828 (2011-05-03), https://mathoverflow.net/questions/63828.
The generators have exponent `q-1`, exactly as printed; this is not the usual
vanishing ideal of all matrices over the ground field. The author clarified
that the question concerns every choice of pairwise distinct matrices.
-/
namespace OMA.S_mo_63828
open MvPolynomial

abbrev P (F : Type*) [Field F] (n : ℕ) := MvPolynomial (Fin n × Fin n) F

noncomputable def d {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : P F n :=
  Matrix.det (Matrix.of fun i j => X (i,j) - C (A i j))

noncomputable def I (F : Type*) [Field F] [Fintype F] (n : ℕ) : Ideal (P F n) :=
  Ideal.span (Set.range fun ij : Fin n × Fin n => (X ij : P F n) ^ (Fintype.card F - 1) - X ij)

/-- For each even dimension `2*t`, a sufficiently large field guarantees
nonmembership, uniformly for all choices of the matrices. -/
theorem main : ∀ t : ℕ, ∃ N : ℕ, ∀ (F : Type) [Field F] [Fintype F], N < Fintype.card F →
    ∀ (A B : Fin t → Matrix (Fin (2*t)) (Fin (2*t)) F),
    Function.Injective (Sum.elim A B) →
    (∏ i, d (A i)) * (∏ i, (d (B i) ^ (Fintype.card F - 1) - 1)) ∉ I F (2*t) := by
  sorry

end OMA.S_mo_63828

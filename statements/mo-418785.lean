import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Diagonalization over valuation rings

Source: https://mathoverflow.net/questions/418785

Let $R$ be any valuation ring with residue field $k$. An endomorphism $L$ of
$R^n$ is diagonalizable over $R$ if and only if the images of its $R$-eigenspaces
under coordinatewise reduction modulo the maximal ideal span $k^n$. The test
uses the kernels of $L - \mu I$ over $R$. Only roots of the characteristic
polynomial can contribute a nonzero vector. The criterion applies in particular
to automorphisms over valuation rings of complete non-archimedean fields.
-/

namespace OMA.S_mo_418785

open IsLocalRing

/-- The union of the reductions of the eigenspaces over $R$. -/
def eigenvectorReductions {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (L : Module.End R (Fin n → R)) : Set (Fin n → ResidueField R) :=
  {w | ∃ (μ : R) (v : Fin n → R), L v = μ • v ∧ (fun i => residue R (v i)) = w}

/-- A criterion for diagonalizability over a valuation ring in every finite rank. -/
theorem main :
    ∀ {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R] {n : ℕ}
    (L : Module.End R (Fin n → R)),
    (∃ (b : Module.Basis (Fin n) R (Fin n → R)) (μ : Fin n → R),
      ∀ i, L (b i) = μ i • b i) ↔
      Submodule.span (ResidueField R) (eigenvectorReductions L) = ⊤ := by sorry

end OMA.S_mo_418785

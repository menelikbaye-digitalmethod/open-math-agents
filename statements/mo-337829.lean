import Mathlib

/-!
Source: https://mathoverflow.net/questions/337829
Credit: @joaonevess

The question asks:
Let $L(\mathbb{Z},n)$ (resp. $L(\mathbb{Q},n)$) be the free Lie algebra over
$\mathbb{Z}$ (resp. over $\mathbb{Q}$) with generating set $\{x_1,\dots,x_n\}$.
Let $\mathcal B$ be a $\mathbb{Q}$-basis of $L(\mathbb{Q},n)$ consisting of
elements of the form $[x_{i_1},[x_{i_2},\dots,[x_{i_{r-1}},x_{i_r}]\dots]]$
for some $i_1,\dots,i_r\in\{1,\dots,n\}$.
Is $\mathcal B$ automatically a $\mathbb{Z}$-basis of $L(\mathbb{Z},n)$?

We use Mathlib's free Lie algebras on Fin n. A right-nested bracket is specified
by the list of its initial generators and its last generator. The integral
basis must have the given vectors as its images under the generator-preserving
map to the rational free Lie algebra. A basis is indexed by its set of vectors,
which lies in the same universe as the algebra.

The asker's answer gives a counterexample with three generators and three
brackets in multidegree (2,1,1). We check their independence and extend them to
a rational basis of the entire algebra using right-nested brackets. A matrix
coefficient witnesses the failure of integral spanning.
-/

namespace OMA.S_mo_337829

open Module

noncomputable def word (R : Type) [CommRing R] {n : ℕ} :
    List (Fin n) → Fin n → FreeLieAlgebra R (Fin n)
  | [], j => FreeLieAlgebra.of R j
  | i :: rest, j => ⁅FreeLieAlgebra.of R i, word R rest j⁆

def words (R : Type) [CommRing R] (n : ℕ) : Set (FreeLieAlgebra R (Fin n)) :=
  Set.range (fun p : List (Fin n) × Fin n => word R p.1 p.2)

noncomputable def rationalize (n : ℕ) : FreeLieAlgebra ℤ (Fin n) →ₗ⁅ℤ⁆ FreeLieAlgebra ℚ (Fin n) :=
  FreeLieAlgebra.lift ℤ (FreeLieAlgebra.of ℚ)

theorem main :
    ∀ (n : ℕ) (ι : Type) (B : Basis ι ℚ (FreeLieAlgebra ℚ (Fin n))),
      (∀ i, B i ∈ words ℚ n) →
      ∃ C : Basis ι ℤ (FreeLieAlgebra ℤ (Fin n)), ∀ i, rationalize n (C i) = B i := by
  sorry

end OMA.S_mo_337829

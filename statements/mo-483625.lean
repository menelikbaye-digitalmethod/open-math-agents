import Mathlib

/-!
# Question about lattice with dense projection

Source: https://mathoverflow.net/questions/483625 (studiosus, 4 December 2024)
Credit: @sobrien032

"Is it true that the projection of $H(\mathcal{O}_{K})$ into the first factor $H(\mathbb{R})$ is dense?"

`main` states the affirmative answer for every group and number field in the question.

* The finite matrix index type `ι` has cardinality `n`. Mathlib's `GL ι ℂ` is the group of units
  of the complex matrix ring. `matrixSet G` is the set of underlying matrices of the subgroup.
* `commonZeros S` evaluates every equation in `S` on the matrix entries. `zeroLocus S` keeps the
  invertible matrices in that set. Rational coefficients express that the subgroup is defined
  over ℚ and give its field-valued points by base change.
* `zariskiConnected` says the complex variety is nonempty and every cover by two relatively
  Zariski-closed sets with empty intersection on the variety puts it entirely in one of the
  two sets. Polynomial zero sets in the ambient matrix space give the relative closed sets.
  `semisimple` says every Zariski-connected, algebraic, normal solvable subgroup is trivial.
* Mathlib's `NumberField`, `Module.finrank`, `NumberField.IsTotallyReal` and
  `NumberField.RingOfIntegers` give the hypotheses on K and its ring of integers.
  `integralPoints S` is the intersection of the K-points with the image of `GL ι (𝓞 K)`.
* Entrywise application of the real embedding `σ` is the first projection of the diagonal
  embedding. A cubic field that is not totally real has one real embedding. Density in the
  full real point set uses the usual real matrix topology and its induced topology on that set.
  The closure in the ambient matrix space expresses the same relative density condition.
* The cited lattice theorem supplies background for the embedding. The edit gives the
  motivation for the question and asks for clarification of the treatment of the complex
  projection in the quoted notes. These contextual remarks are omitted from `main`.
-/

open Matrix Set NumberField
open scoped MatrixGroups NumberField

namespace OMA.S_mo_483625

def commonZeros {ι k F : Type*} [Fintype ι] [DecidableEq ι] [Field k] [Field F]
    [Algebra k F] (S : Set (MvPolynomial (ι × ι) k)) : Set (Matrix ι ι F) :=
  {A | ∀ p ∈ S, MvPolynomial.aeval (fun ij ↦ A ij.1 ij.2) p = 0}

def zeroLocus {ι k F : Type*} [Fintype ι] [DecidableEq ι] [Field k] [Field F]
    [Algebra k F] (S : Set (MvPolynomial (ι × ι) k)) : Set (Matrix ι ι F) :=
  {A | A.det ≠ 0 ∧ A ∈ commonZeros S}

def zariskiConnected {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (Matrix ι ι ℂ)) : Prop :=
  V.Nonempty ∧ ∀ S T : Set (MvPolynomial (ι × ι) ℂ),
    V ⊆ commonZeros S ∪ commonZeros T →
    V ∩ (commonZeros S ∩ commonZeros T) = ∅ →
    V ⊆ commonZeros S ∨ V ⊆ commonZeros T

def matrixSet {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Subgroup (GL ι ℂ)) :
    Set (Matrix ι ι ℂ) :=
  (fun x : GL ι ℂ ↦ (x : Matrix ι ι ℂ)) '' (G : Set (GL ι ℂ))

def semisimple {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Subgroup (GL ι ℂ)) : Prop :=
  ∀ N : Subgroup G, N.Normal → Group.IsSolvable N →
    (∃ P : Set (MvPolynomial (ι × ι) ℂ), matrixSet (N.map G.subtype) = zeroLocus P) →
    zariskiConnected (matrixSet (N.map G.subtype)) → N = ⊥

def integralPoints {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [NumberField K]
    (S : Set (MvPolynomial (ι × ι) ℚ)) : Set (Matrix ι ι K) :=
  zeroLocus S ∩ Set.range (fun A : GL ι (𝓞 K) ↦ (algebraMap (𝓞 K) K).mapMatrix
    (A : Matrix ι ι (𝓞 K)))

theorem main : ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (S : Set (MvPolynomial (ι × ι) ℚ)) (G : Subgroup (GL ι ℂ)),
    matrixSet G = zeroLocus S → zariskiConnected (matrixSet G) → semisimple G →
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 3 →
      ¬ NumberField.IsTotallyReal K →
      ∀ σ : K →+* ℝ, zeroLocus (F := ℝ) S ⊆
        closure (σ.mapMatrix '' integralPoints (K := K) S) := by
  sorry

end OMA.S_mo_483625

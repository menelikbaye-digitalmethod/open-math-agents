import Mathlib

namespace OMA.S_mo_36288

open Polynomial

/-- The coefficient ring with the indicated number of variables. -/
abbrev CoeffRing (n : ℕ) := MvPolynomial (Fin n) ℤ

abbrev Mat (m : ℕ) (S : Type*) := Matrix (Fin m) (Fin m) S

/-- The polynomial module on column vectors in which the extra variable acts by the matrix. -/
abbrev MatrixModule {S : Type*} [CommRing S] {m : ℕ} (A : Mat m S) :=
  Module.AEval' (Matrix.toLinAlgEquiv' A)

/-- The homogeneous matrix pencil x A + y B. -/
noncomputable def pencil {S : Type*} [CommRing S] {m : ℕ} (A B : Mat m S) :
    Mat m (MvPolynomial (Fin 2) S) :=
  MvPolynomial.X (R := S) (0 : Fin 2) • ((MvPolynomial.C (σ := Fin 2)).mapMatrix A) +
  MvPolynomial.X (R := S) (1 : Fin 2) • ((MvPolynomial.C (σ := Fin 2)).mapMatrix B)

/-- Matrix conjugacy is classified by polynomial-module isomorphism. The nilpotent
orbits of size m correspond exactly to modules free of rank m over the coefficient
ring and annihilated by the m-th power of the extra variable. Even in two variables,
the nilpotent orbit problem contains simultaneous conjugacy of commuting nilpotent pairs. -/
theorem main :
    (∀ (n m : ℕ) (A B : Mat m (CoeffRing n)),
      IsConj A B ↔ Nonempty (MatrixModule A ≃ₗ[Polynomial (CoeffRing n)] MatrixModule B)) ∧
    (∀ (n m : ℕ) (M : Type*) [AddCommGroup M] [Module (CoeffRing n) M]
        [Module (Polynomial (CoeffRing n)) M] [IsScalarTower (CoeffRing n) (Polynomial (CoeffRing n)) M],
      (∃ A : Mat m (CoeffRing n), IsNilpotent A ∧
        Nonempty (MatrixModule A ≃ₗ[Polynomial (CoeffRing n)] M)) ↔
      Nonempty ((Fin m → CoeffRing n) ≃ₗ[CoeffRing n] M) ∧
        (X ^ m : Polynomial (CoeffRing n)) ∈ Module.annihilator (Polynomial (CoeffRing n)) M) ∧
    (∀ (S : Type*) [CommRing S] (m : ℕ) (A B : Mat m S),
      (Commute A B → IsNilpotent A → IsNilpotent B → IsNilpotent (pencil A B)) ∧
      ∀ A' B' : Mat m S, IsConj (pencil A B) (pencil A' B') ↔
        ∃ g : (Mat m S)ˣ, SemiconjBy (↑g) A A' ∧ SemiconjBy (↑g) B B') := by sorry

end OMA.S_mo_36288

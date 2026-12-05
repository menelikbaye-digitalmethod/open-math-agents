import Mathlib

/-!
# Questions on central simple algebras

Source: https://mathoverflow.net/questions/50243
Credit: @pankajarm

What is stated:
Let F be a field, A a finite-dimensional central simple algebra over F, B a simple F-subalgebra
of A, and C the centralizer of B in A. Given Wedderburn-Artin decompositions
A ≃ₐ[F] M_n(ΔA), B ≃ₐ[F] M_m(ΔB), C ≃ₐ[F] M_k(ΔC) over division F-algebras ΔA, ΔB, ΔC,
and maximal subfields KA ≤ ΔA, KB ≤ ΔB, KC ≤ ΔC, we establish both the dimension relation
m^2 * dim_F(ΔB) * (k^2 * dim_F(ΔC)) = n^2 * dim_F(ΔA) and the Schur-index relation
m * k * dim_{KB}(ΔB) * dim_{KC}(ΔC) * dim_F(B ∩ C) = n * dim_{KA}(ΔA).

Reading choices:
- A finite-dimensional central simple algebra over F is modeled by [Ring A] [Algebra F A]
  [IsSimpleRing A] [Algebra.IsCentral F A] [Module.Finite F A].
- A maximal subfield of a division F-algebra Δ is modeled as a commutative F-subalgebra
  K : Subalgebra F Δ that is maximal among commutative F-subalgebras of Δ.
- The Schur index of a division algebra Δ over a maximal subfield K is Module.finrank K Δ.
- All types live in Type 0.

Asks left out:
The open-ended algebraic classification of all possible Brauer classes of ΔB and ΔC beyond
the dimension and Schur-index relations derived in the accepted answer.

How it is settled:
Proved directly from the double centralizer theorem: we show that B ⊗_F Aᵐᵒᵖ is a simple
Artinian ring, deduce that C is simple with dim_F(B) * dim_F(C) = dim_F(A) and B = C_A(C),
apply the same dimension identity over the center Z(Δ) to maximal subfields K ≤ Δ to obtain
dim_F(Δ) = dim_F(Z(Δ)) * (dim_K(Δ))^2, and combine the identities via Z(B) = B ∩ C = Z(C).
-/

namespace OMA.S_mo_50243

/-- A maximal subfield of a division F-algebra Δ is a commutative F-subalgebra that is maximal
among all commutative F-subalgebras of Δ. -/
def IsMaximalSubfield {F Δ : Type} [Field F] [DivisionRing Δ] [Algebra F Δ]
    (K : Subalgebra F Δ) : Prop :=
  (∀ x y : K, x * y = y * x) ∧
    ∀ S : Subalgebra F Δ, (∀ x y : S, x * y = y * x) → K ≤ S → S = K

theorem main :
    ∀ {F A ΔA ΔB ΔC : Type} [Field F] [Ring A] [Algebra F A]
      [IsSimpleRing A] [Algebra.IsCentral F A] [Module.Finite F A]
      (B : Subalgebra F A) [IsSimpleRing B]
      {n m k : ℕ}
      [DivisionRing ΔA] [Algebra F ΔA]
      [DivisionRing ΔB] [Algebra F ΔB]
      [DivisionRing ΔC] [Algebra F ΔC]
      (_eA : A ≃ₐ[F] Matrix (Fin n) (Fin n) ΔA)
      (_eB : B ≃ₐ[F] Matrix (Fin m) (Fin m) ΔB)
      (_eC : Subalgebra.centralizer F (B : Set A) ≃ₐ[F] Matrix (Fin k) (Fin k) ΔC)
      (KA : Subalgebra F ΔA) (KB : Subalgebra F ΔB) (KC : Subalgebra F ΔC),
      IsMaximalSubfield KA → IsMaximalSubfield KB → IsMaximalSubfield KC →
        m ^ 2 * Module.finrank F ΔB * (k ^ 2 * Module.finrank F ΔC) =
            n ^ 2 * Module.finrank F ΔA ∧
          m * k * Module.finrank KB ΔB * Module.finrank KC ΔC *
              Module.finrank F ↥(B ⊓ Subalgebra.centralizer F (B : Set A)) =
            n * Module.finrank KA ΔA := by
  sorry

end OMA.S_mo_50243

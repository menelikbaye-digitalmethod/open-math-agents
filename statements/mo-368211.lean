import Mathlib

/-!
# Characteristic polynomials of Cartan matrices of Lie algebras

Source: https://mathoverflow.net/questions/368211
Credit: @Andyi955

Let `L` be a finite-dimensional simple Lie algebra over `ℂ` with Cartan matrix `C_L`.
By the Cartan-Killing classification, the Cartan matrices of finite-dimensional simple
Lie algebras over `ℂ` are given by the classical infinite families `A_n` (`n ≥ 1`),
`B_n` (`n ≥ 2`), `C_n` (`n ≥ 3`), `D_n` (`n ≥ 4`) and the five exceptional types
`E₆`, `E₇`, `E₈`, `F₄`, `G₂` (all defined in `Mathlib.LinearAlgebra.Matrix.Cartan`,
where `CartanMatrix.A n` is the `n × n` Cartan matrix of type `A_n`).

Question 1 of the source asks whether, for every simple Lie algebra `L` over `ℂ`,
every irreducible factor over `ℤ` of the characteristic polynomial of `C_L` has
abelian Galois group (over `ℚ`).
-/

namespace OMA.S_mo_368211

open scoped Polynomial

/-- The Cartan-Killing types of finite-dimensional simple Lie algebras over `ℂ`. -/
inductive SimpleLieType : Type
  | A (n : ℕ) (hn : 1 ≤ n)
  | B (n : ℕ) (hn : 2 ≤ n)
  | C (n : ℕ) (hn : 3 ≤ n)
  | D (n : ℕ) (hn : 4 ≤ n)
  | E₆
  | E₇
  | E₈
  | F₄
  | G₂

/-- The rank (matrix dimension) of a simple Lie algebra type. -/
def SimpleLieType.rank : SimpleLieType → ℕ
  | .A n _ => n
  | .B n _ => n
  | .C n _ => n
  | .D n _ => n
  | .E₆ => 6
  | .E₇ => 7
  | .E₈ => 8
  | .F₄ => 4
  | .G₂ => 2

/-- The Cartan matrix associated to each simple Lie algebra type over `ℂ`. -/
def SimpleLieType.cartanMatrix : (t : SimpleLieType) → Matrix (Fin t.rank) (Fin t.rank) ℤ
  | .A n _ => CartanMatrix.A n
  | .B n _ => CartanMatrix.B n
  | .C n _ => CartanMatrix.C n
  | .D n _ => CartanMatrix.D n
  | .E₆ => CartanMatrix.E₆
  | .E₇ => CartanMatrix.E₇
  | .E₈ => CartanMatrix.E₈
  | .F₄ => CartanMatrix.F₄
  | .G₂ => CartanMatrix.G₂

/-- Every irreducible factor over `ℤ` of the characteristic polynomial of the Cartan matrix
of a finite-dimensional simple Lie algebra over `ℂ` has abelian Galois group over `ℚ`. -/
theorem main :
    ∀ (t : SimpleLieType) (g : ℤ[X]),
      Irreducible g →
      g ∣ t.cartanMatrix.charpoly →
      ∀ σ τ : (g.map (Int.castRingHom ℚ)).Gal, σ * τ = τ * σ := by
  sorry

end OMA.S_mo_368211

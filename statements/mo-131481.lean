import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Nat.Log

/-!
# Solve `(A+B)x=y` given Cholesky decomposition of A and B

Source: https://mathoverflow.net/questions/131481

Given real upper-triangular Cholesky factors `L` and `M`, the inputs are the
entries of `L`, `M`, and `y`. The coefficient matrices satisfy
`A = Lᵀ L` and `B = Mᵀ M`. The sum is positive definite, so the equation
has a unique solution. This allows positive semidefinite coefficient matrices
when their sum is positive definite.

Efficiency is measured by worst-case scalar arithmetic operations in exact
real arithmetic. Each addition, subtraction, multiplication, and reciprocal
costs one operation. Fixed wiring, copying, and constants cost zero. The bound
`C * 7 ^ Nat.clog 2 n` is of order `n ^ log₂ 7`, which is subcubic and
therefore improves on the operation count of classical Cholesky factorization.
The circuit can depend on the dimension and must work for all input values
in that dimension.
-/

namespace OMA.S_mo_131481

open Matrix
open scoped Matrix

/-- Extend a matrix by a scalar identity block and put it on the given index type. -/
def padMatrix {i t j : Type} [DecidableEq t] (e : i ⊕ t ≃ j) (d : ℝ)
    (A : Matrix i i ℝ) : Matrix j j ℝ :=
  (fromBlocks A 0 0 (diagonal fun _ => d)).submatrix e.symm e.symm

/-- Extend the right-hand side by zeros using the same indices as the matrix. -/
def padVector {i t j : Type} (e : i ⊕ t ≃ j) (v : i → ℝ) : j → ℝ :=
  fun a => Sum.elim v (fun _ => 0) (e.symm a)

/-- Straight-line arithmetic circuits with their exact scalar operation counts.
The shape-changing rules route entries through fixed wires. Composition permits the
result of a whole subcircuit to be used multiple times at the cost of computing it once. -/
inductive Circuit : {X Y : Type} → (X → Y) → ℕ → Prop
  | id {X : Type} : Circuit (fun x : X => x) 0
  | fst {X Y Z : Type} {f : X → Y × Z} {c : ℕ} :
      Circuit f c → Circuit (fun x => (f x).1) c
  | snd {X Y Z : Type} {f : X → Y × Z} {c : ℕ} :
      Circuit f c → Circuit (fun x => (f x).2) c
  | pair {X Y Z : Type} {f : X → Y} {g : X → Z} {c d : ℕ} :
      Circuit f c → Circuit g d → Circuit (fun x => (f x, g x)) (c + d)
  | comp {X Y Z : Type} {f : X → Y} {g : Y → Z} {c d : ℕ} :
      Circuit f c → Circuit g d → Circuit (fun x => g (f x)) (c + d)
  | add {X i : Type} [Fintype i] {f g : X → Matrix i i ℝ} {c d : ℕ} :
      Circuit f c → Circuit g d →
      Circuit (fun x => f x + g x) (c + d + Fintype.card i ^ 2)
  | sub {X i : Type} [Fintype i] {f g : X → Matrix i i ℝ} {c d : ℕ} :
      Circuit f c → Circuit g d →
      Circuit (fun x => f x - g x) (c + d + Fintype.card i ^ 2)
  | neg {X i : Type} [Fintype i] {f : X → Matrix i i ℝ} {c : ℕ} :
      Circuit f c → Circuit (fun x => -f x) (c + Fintype.card i ^ 2)
  | transpose {X i : Type} {f : X → Matrix i i ℝ} {c : ℕ} :
      Circuit f c → Circuit (fun x => (f x)ᵀ) c
  | block₁₁ {X i : Type} {f : X → Matrix (i ⊕ i) (i ⊕ i) ℝ} {c : ℕ} :
      Circuit f c → Circuit (fun x => (f x).toBlocks₁₁) c
  | block₁₂ {X i : Type} {f : X → Matrix (i ⊕ i) (i ⊕ i) ℝ} {c : ℕ} :
      Circuit f c → Circuit (fun x => (f x).toBlocks₁₂) c
  | block₂₁ {X i : Type} {f : X → Matrix (i ⊕ i) (i ⊕ i) ℝ} {c : ℕ} :
      Circuit f c → Circuit (fun x => (f x).toBlocks₂₁) c
  | block₂₂ {X i : Type} {f : X → Matrix (i ⊕ i) (i ⊕ i) ℝ} {c : ℕ} :
      Circuit f c → Circuit (fun x => (f x).toBlocks₂₂) c
  | blocks {X i : Type} {f g h j : X → Matrix i i ℝ} {a b c d : ℕ} :
      Circuit f a → Circuit g b → Circuit h c → Circuit j d →
      Circuit (fun x => fromBlocks (f x) (g x) (h x) (j x)) (a + b + c + d)
  | scalarMul :
      Circuit (fun p : Matrix Unit Unit ℝ × Matrix Unit Unit ℝ => p.1 * p.2) 1
  | scalarInv :
      Circuit (fun A : Matrix Unit Unit ℝ => Matrix.of fun _ _ => (A () ())⁻¹) 1
  | padMat {X i t j : Type} [DecidableEq t] (e : i ⊕ t ≃ j) (b : Bool)
      {f : X → Matrix i i ℝ} {c : ℕ} :
      Circuit f c → Circuit (fun x => padMatrix e (if b then 1 else 0) (f x)) c
  | padVec {X i t j : Type} (e : i ⊕ t ≃ j) {f : X → i → ℝ} {c : ℕ} :
      Circuit f c → Circuit (fun x => padVector e (f x)) c
  | unpadVec {X i t j : Type} (e : i ⊕ t ≃ j) {f : X → j → ℝ} {c : ℕ} :
      Circuit f c → Circuit (fun x i => f x (e (.inl i))) c
  | repeatCol {X i : Type} {f : X → i → ℝ} {c : ℕ} :
      Circuit f c → Circuit (fun x => Matrix.of fun a (_ : i) => f x a) c
  | takeCol {X i : Type} (j : i) {f : X → Matrix i i ℝ} {c : ℕ} :
      Circuit f c → Circuit (fun x i => f x i j) c

theorem main :
    ∃ C : ℕ, ∀ n : ℕ,
      ∃ solve : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) →
          Fin n → ℝ,
        (∃ cost ≤ C * 7 ^ Nat.clog 2 n, Circuit solve cost) ∧
        ∀ (A B L M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ),
          L.BlockTriangular id → M.BlockTriangular id →
          A = Lᵀ * L → B = Mᵀ * M → (A + B).PosDef →
          (A + B) *ᵥ solve (L, M, y) = y := by sorry

end OMA.S_mo_131481

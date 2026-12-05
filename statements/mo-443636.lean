import Mathlib

/-!
# Exact active-set solution of a positive definite quadratic program

Source: https://mathoverflow.net/questions/443636

Enumerate independent lists of at most n tight constraints from the m original
rows and the n nonnegativity constraints. For each list solve the displayed
square linear system, retain feasible primal vectors, and minimize the original
objective over the retained list. The theorem guarantees that this gives the
unique global optimum for every nonempty feasible region. Every candidate is
computed in the input field, in particular exactly over the rationals. At
length k there are at most (m+n)^k lists, each requiring a system of order n+k.
-/

namespace OMA.S_mo_443636
open Matrix
abbrev Rows (m n:ℕ) := Fin m ⊕ Fin n
def rows {K:Type*} [Field K] {m n:ℕ} (A:Matrix (Fin m) (Fin n) K) : Matrix (Rows m n) (Fin n) K
  | .inl i,j => A i j
  | .inr i,j => if i=j then -1 else 0
def bound {K:Type*} [Field K] {m n:ℕ} (b:Fin m→K) : Rows m n→K := Sum.elim b (fun _ => 0)
def block {K:Type*} [Field K] {n k:ℕ} (D:Matrix (Fin n) (Fin n) K) (B:Matrix (Fin k) (Fin n) K) :=
  Matrix.fromBlocks D B.transpose B (0:Matrix (Fin k) (Fin k) K)
noncomputable def candidate {K:Type*} [Field K] {m n k:ℕ} (D:Matrix (Fin n) (Fin n) K)
    (c:Fin n→K) (A:Matrix (Fin m) (Fin n) K) (b:Fin m→K) (f:Fin k→Rows m n) : Fin n→K :=
  let B := (rows A).submatrix f id
  fun j => ((block D B)⁻¹.mulVec (Sum.elim (-c) (bound b ∘ f))) (.inl j)
noncomputable def objective {n:ℕ} (D:Matrix (Fin n) (Fin n) ℝ) (c x:Fin n→ℝ) : ℝ :=
  dotProduct c x + dotProduct x (D.mulVec x)/2

theorem main : ∀ {K:Type*} [Field K] (φ:K→+*ℝ) (m n:ℕ)
    (D:Matrix (Fin n) (Fin n) K) (c:Fin n→K) (A:Matrix (Fin m) (Fin n) K) (b:Fin m→K),
    (D.map φ).PosDef →
    let P := {x:Fin n→ℝ | (rows (A.map φ)).mulVec x ≤ bound (φ ∘ b)}
    let q := objective (D.map φ) (φ ∘ c)
    P.Nonempty ↔ ∃ k≤n,∃ f:Fin k→Rows m n,Function.Injective f ∧
      (block D ((rows A).submatrix f id)).det≠0 ∧
      let z := φ ∘ candidate D c A b f
      z∈P ∧ ∀ x∈P,q z≤q x ∧ (q z=q x → z=x) := by
  sorry

end OMA.S_mo_443636

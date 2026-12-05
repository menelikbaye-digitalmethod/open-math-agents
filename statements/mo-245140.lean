import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Card

/-!
# Multiplication using weighted cyclic displacement generators
Source: https://mathoverflow.net/questions/245140 (CC BY-SA). Credit: @davidNbreslauer.

The last edge weight absorbs the sign of Z_{-1}. The input may supply separate
left and right rank factors of F. When the cycle products satisfy the stated
scalar noncollision test, the answer is obtained from paired Krylov products
and an explicit polynomial resolvent. Zero individual weights are permitted.
In the absence of noncollision, side columns after broken links give an exact
reconstruction recurrence and the unrolled anchored identity.
Both diagonal weights may vanish identically, in which case every dense matrix
has zero displacement. Any deterministic algorithm initially given only access
to its entries that must return X times the all-ones vector probes every entry
on the zero input. The executable FFT evaluation and its operation count are
explained separately in the written argument.
-/

section
namespace OMA.S_mo_245140
open Matrix Fin.NatCast

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

/-- Column j advances by one cyclic step with gain w j. The sign of the
wrap-around edge may be included in its weight. -/
def weighted {n : ℕ} [NeZero n] (w : Fin n → ℂ) : Mat n n :=
  fun i j => if i=j+1 then w j else 0

def arcWeight {n : ℕ} [NeZero n] (w : Fin n → ℂ) (j : Fin n) (k : ℕ) : ℂ :=
  ∏ t ∈ Finset.range k, w (j+(t : Fin n))
end OMA.S_mo_245140
end

section
namespace OMA.S_mo_245140
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A polynomial evaluated on the coefficient matrix; its explicit length is h. -/
noncomputable def resolventPoly (C : Matrix I I ℂ) (β γ : ℂ) (h : ℕ) : Matrix I I ℂ :=
  (γ - β^h)⁻¹ • (∑ j ∈ range h, β^(h-1-j) • C^j)
end OMA.S_mo_245140
end

section
namespace OMA.S_mo_245140
open Matrix

/-- A matrix-access algorithm may choose its next inspected entry from all prior
complex-valued answers; it can perform unrestricted computation between inspections. -/
inductive Access (m n : ℕ) where
  | stop (answer : Fin m → ℂ)
  | read (i : Fin m) (j : Fin n) (branch : ℂ → Access m n)

def Access.output {m n : ℕ} : Access m n → Mat m n → Fin m → ℂ
  | .stop v, _ => v
  | .read i j branch, X => (branch (X i j)).output X

def Access.queries {m n : ℕ} : Access m n → Mat m n → List (Fin m × Fin n)
  | .stop _, _ => []
  | .read i j branch, X => (i,j) :: (branch (X i j)).queries X
end OMA.S_mo_245140
end

section
namespace OMA.S_mo_245140
open Matrix Fin.NatCast
variable {m n : ℕ} [NeZero n]

def col (X : Mat m n) (j : Fin n) : Fin m → ℂ := fun i => X i j

/-- A side column is needed only at index zero and after a broken edge. -/
noncomputable def columnFrom (A : Mat m m) (z : Fin n → ℂ) (F : Mat m n)
    (side : Fin n → Fin m → ℂ) : ℕ → Fin m → ℂ
  | 0 => side 0
  | k+1 => if z (k : Fin n)=0 then side ((k+1 : ℕ) : Fin n)
    else (z (k : Fin n))⁻¹ • (A *ᵥ columnFrom A z F side k - col F (k : Fin n))
end OMA.S_mo_245140
end

namespace OMA.S_mo_245140
open Matrix Fin.NatCast

theorem main : ∀ (m n : ℕ) [NeZero m] [NeZero n],
    (∀ X : Mat m n, weighted (fun _ : Fin m => (0:ℂ)) * X -
      X * weighted (fun _ : Fin n => (0:ℂ)) = 0) ∧
    (∀ T : Access m n, (∀ X : Mat m n,
      weighted (fun _ : Fin m => (0:ℂ)) * X - X * weighted (fun _ : Fin n => (0:ℂ)) = 0 →
      T.output X = X *ᵥ (fun _ => 1)) → m*n ≤ (T.queries 0).length) ∧
    (∀ (w : Fin m → ℂ) (z : Fin n → ℂ),
      let A := weighted w
      let B := weighted z
      let β := ∏ j, z j
      let γ := (∏ i, w i)^(n/m.gcd n)
      let h := m/m.gcd n
      (IsUnit (A^n - β • 1).det ↔ γ-β^h ≠ 0) ∧
      (∀ (r : ℕ) (g : Fin r → Fin m → ℂ) (f : Fin r → Fin n → ℂ)
        (X : Mat m n) (x : Fin n → ℂ),
        A*X-X*B=∑ l, Matrix.vecMulVec (g l) (f l) → γ-β^h ≠ 0 →
        X *ᵥ x = resolventPoly (A^n) β γ h *ᵥ
          (∑ j ∈ Finset.range n, ∑ l, ((f l) ⬝ᵥ ((B^j) *ᵥ x)) • ((A^(n-1-j)) *ᵥ g l))) ∧
      (∀ (X F : Mat m n) (side : Fin n → Fin m → ℂ),
        A*X-X*B=F → side 0=col X 0 →
        (∀ j : Fin n, z j=0 → side (j+1)=col X (j+1)) →
        ∀ k : ℕ, columnFrom A z F side k = col X (k : Fin n)) ∧
      (∀ (X F : Mat m n), A*X-X*B=F → ∀ k : ℕ,
        arcWeight z 0 k • col X (k : Fin n) =
          (A^k) *ᵥ col X 0 -
          ∑ j ∈ Finset.range k, arcWeight z 0 j • ((A^(k-1-j)) *ᵥ col F (j : Fin n)))) := by
  sorry
end OMA.S_mo_245140

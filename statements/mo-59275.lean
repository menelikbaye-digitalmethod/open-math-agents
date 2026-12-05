import Mathlib

/-!
# Finite principal sections can lose the entire zero eigenspace

Source: https://mathoverflow.net/questions/59275
Question by Szopa, CC BY-SA 3.0.
License: https://creativecommons.org/licenses/by-sa/3.0/
Credit: @thomasharvey94

Szopa extracts from a PDE a band matrix H=I+A with square-summable entries of A,
a one-dimensional nullspace, and a rapidly decreasing nullvector. A finite
truncation need not have a zero eigenvector at all. This formalizes the
obstruction under the stated matrix hypotheses.
-/

namespace OMA.S_mo_59275
open Filter Matrix
open scoped Topology
noncomputable section

def Rapid (v : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun i : ℕ => (i:ℝ)^k * v i) atTop (𝓝 0)

def SquareSummable (v : ℕ → ℝ) : Prop := Summable fun i => (v i)^2

def Null (H : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ i, ∑' j, H i j * v j = 0

def principal (H : Matrix ℕ ℕ ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  H.submatrix Fin.val Fin.val

theorem main :
    ∃ (H : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ),
      H.IsSymm ∧ (∀ i j, i+1 < j ∨ j+1 < i → H i j=0) ∧
      Summable (fun p : ℕ × ℕ => ((H-1) p.1 p.2)^2) ∧
      v 0=1 ∧ SquareSummable v ∧ Rapid v ∧
      (∀ x : ℕ → ℝ, Null H x ↔ ∃ t : ℝ, x=t • v) ∧
      (∀ (N : ℕ) (x : Fin N → ℝ), (principal H N).mulVec x=0 → x=0) := by
  sorry

end
end OMA.S_mo_59275

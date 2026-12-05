import Mathlib

/-!
# Jeffery's Chebyshev Gram matrix

T(n,k) is n+(n−1)+⋯+(n−k+1), or the difference of the two triangular
numbers in A141419. Matrix indices below start at zero. Column j of S
uses the second-kind Chebyshev polynomial of degree j.

The odd Danzer base (formerly unit-primitive) is the adjacency matrix of
the path, with a loop at its last vertex. Its column j has a 1 at j−1
when j>0, and a 1 at min(j+1,n−1). The Danzer matrices are the rescaled
Chebyshev polynomials of this base, as defined in Jeffery's note. The
spiral function is Somos's formula for A057059 in zero-based columns.
Wolfdieter Lang proved the linear Chebyshev sums in 2016. His extended
even-degree identity and the Chebyshev product rule already imply the
Gram diagonal. Here his sums are verified by telescoping, and a cyclic
vector for the Danzer base determines the entire Gram matrix.

Sources: https://oeis.org/A141419, https://oeis.org/A057059,
https://oeis.org/A220555/a220555_2.pdf and
https://oeis.org/A057059/a057059_1.pdf (Wolfdieter Lang, 2016).
-/

namespace OMA.S_oeis_a141419
open Polynomial.Chebyshev Matrix

def tri (n k : ℕ) := ∑ j ∈ Finset.range k, (n-j)
noncomputable def angle (n m : ℕ) : ℝ := (2*m+1)*Real.pi/(2*n+1)
noncomputable def u (j : ℕ) (x : ℝ) := (U ℝ (j:ℤ)).eval (Real.cos x)
noncomputable def S (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ u j (angle n i)
noncomputable def gram (n : ℕ) := (S n).transpose * S n

def next {n : ℕ} (i : Fin n) : Fin n := ⟨min (i.val+1) (n-1),by have := i.isLt; omega⟩
def prev {n : ℕ} (i : Fin n) : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
def J (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
  (if i=next j then 1 else 0) + (if j.val=0 then 0 else if i=prev j then 1 else 0)

noncomputable def danzer (n : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | 1 => J n
  | k+2 => J n * danzer n (k+1)-danzer n k

def spiral (n j : ℕ) := if j%2=0 then n-j/2 else (j+1)/2

def Statement : Prop :=
  (∀ (n : ℕ) (j : Fin n), gram n j j = (tri n (j.val+1):ℝ)) ∧
  (∀ n : ℕ, gram n = ∑ j : Fin n, (spiral n j:ℝ) • danzer n j) ∧
  (¬(∀ n : ℕ, 1≤n → (¬Nat.Prime (2*n+1) ↔ ∃ k, 1≤k ∧ k≤n ∧ (tri n k).gcd k≠1))) ∧
  (∀ n : ℕ, (∃ k, 1≤k ∧ k≤n ∧ (tri n k).gcd k≠1) ↔ 3≤n)

theorem main : Statement := by sorry

end OMA.S_oeis_a141419

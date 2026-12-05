import Mathlib
/-! # Product of a standard parabolic subgroup with the opposite one
Source: https://mathoverflow.net/questions/476807

Counterexample test family: the split semisimple groups SL(n), with diagonal torus
and upper triangular Borel. A simple root at position k joins positions k and k+1;
omitting it imposes the corresponding cut in the block triangular matrix.
-/
namespace OMA.S_mo_476807
open scoped Pointwise

def par {K : Type*} [Field K] {n : ℕ} (I : Set (Fin (n-1))) : Set (Matrix.SpecialLinearGroup (Fin n) K) :=
  {g | ∀ k : Fin (n-1), k ∉ I → ∀ i j : Fin n, k.val < i.val → j.val ≤ k.val → g.1 i j = 0}

def opp {K : Type*} [Field K] {n : ℕ} (I : Set (Fin (n-1))) : Set (Matrix.SpecialLinearGroup (Fin n) K) :=
  {g | ∀ k : Fin (n-1), k ∉ I → ∀ i j : Fin n, i.val ≤ k.val → k.val < j.val → g.1 i j = 0}

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ), 2 ≤ n → ∀ I J : Set (Fin (n-1)), I ∪ J = Set.univ → opp (K := K) I * par J = Set.univ := by sorry
end OMA.S_mo_476807

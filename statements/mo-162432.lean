import Mathlib

/-!
# Reduction of different RG lattices to kG modules

Source: https://mathoverflow.net/questions/162432
Credit: @pankajarm

What is stated: the answer YES to the third question asked, namely whether the number of
indecomposable summands of the reduction of an ordinary representation U can change with the
choice of lattice. The witness is over the 2-modular system (Q_2, Z_2, F_2) with G cyclic of
order 2. A representation of G on a free Z_2-lattice of rank 2 with a chosen basis is the same as
a 2 x 2 matrix over Z_2 squaring to 1 (the action of the generator). The Lean statement gives two
such matrices `A` and `B` (`A * A = 1`, `B * B = 1`) and an invertible matrix `P` over Q_2 with
`P * A = B * P` over Q_2, so that `A` and `B` describe two G-stable lattices in one and the same
Q_2 G-module U. The reductions modulo 2 are the matrices `A.map PadicInt.toZMod` and
`B.map PadicInt.toZMod` over F_2. The fifth conjunct says the reduction of the first lattice is
decomposable (there is an idempotent F_2 G-endomorphism `e` other than 0 and 1, so it has two
indecomposable summands, being 2-dimensional), the sixth says the reduction of the second lattice
is indecomposable (every idempotent endomorphism commuting with the action is 0 or 1, so it has
one indecomposable summand).
Reading choices: lattices are given by the matrix of the generator in a lattice basis, two
lattices lie in the same ordinary representation exactly when the matrices are conjugate over the
fraction field Q_2; a module endomorphism of the reduction is a matrix over F_2 commuting with the
generator; a nonzero finite-dimensional module is indecomposable iff its only idempotent
endomorphisms are 0 and 1. `PadicInt.toZMod` is the reduction map Z_2 -> F_2.
Asks left out: the first two questions (for which U the reduction is unique up to isomorphism,
and whether any composition factor can be forced into the socle) and the request for general
results.
How it is settled: proved by the witness A = diag(1, -1), B = the swap matrix, P = [[1,-1],[1,1]];
the reductions are the trivial module F_2 + F_2 and the regular module F_2 G, in the proof file.
-/

namespace OMA.S_mo_162432

theorem main :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℤ_[2]) (P : Matrix (Fin 2) (Fin 2) ℚ_[2]),
      A * A = 1 ∧ B * B = 1 ∧ IsUnit P ∧
      P * A.map (fun x : ℤ_[2] => (x : ℚ_[2])) = B.map (fun x : ℤ_[2] => (x : ℚ_[2])) * P ∧
      (∃ e : Matrix (Fin 2) (Fin 2) (ZMod 2), e * e = e ∧ e ≠ 0 ∧ e ≠ 1 ∧
        e * A.map PadicInt.toZMod = A.map PadicInt.toZMod * e) ∧
      (∀ e : Matrix (Fin 2) (Fin 2) (ZMod 2), e * e = e →
        e * B.map PadicInt.toZMod = B.map PadicInt.toZMod * e → e = 0 ∨ e = 1) := by sorry

end OMA.S_mo_162432

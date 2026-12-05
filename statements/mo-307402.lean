import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Matrix-only Richardson iteration for a symmetric matrix equation

Source: John. Tang, https://mathoverflow.net/questions/307402 (2 August 2018).
Credit: @DanielSiwecki (AI-assisted).

The question asks for a symmetric solution of AXB+(AXB)^T+cX=D
without forming a p^2 by p^2 Kronecker matrix. On symmetric X, define
L(X)=AXB+BXA+cX. We give a sufficient condition for uniqueness and
an explicit matrix-only iteration with a convergence bound. Let
0<a<=A<=alpha and 0<b<=B<=beta in quadratic-form order, and assume
mu=2*a*b+c>0. No commutativity of A and B is required.

On the Hilbert space of symmetric matrices with Frobenius inner
product, L is self-adjoint. The quadratic form of X -> AXB on the
full matrix space lies between a*b and alpha*beta times ||X||_F^2
by diagonalizing A and B separately (or by the Kronecker spectrum).
The same is true of X -> BXA, hence the spectrum of L lies in
[mu,M], M=2*alpha*beta+c. The iteration X_{t+1}=X_t +
2/(mu+M)*(D-L(X_t)) preserves symmetry and contracts the error by
(M-mu)/(M+mu). It uses only matrix products and additions; dense
arithmetic takes O(p^3) per step and O(p^2) storage. The bound is not
an overall dimension-independent iteration count. The case where
mu<=0 is not covered. The original question's formula for the
Kronecker-sum eigenvalues need not hold without commutativity, as
noted by loup blanc in the source discussion. This is a formal
statement of a sufficient-condition algorithm, not a checked proof.
-/

namespace OMA.S_mo_307402

abbrev Mat (n : Nat) := Matrix (Fin n) (Fin n) Real

def symm (n : Nat) (A : Mat n) : Prop := forall i j, A i j = A j i

noncomputable def qform (n : Nat) (A : Mat n) (v : Fin n -> Real) : Real :=
  Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin n => v i * A i j * v j))

noncomputable def sqnorm (n : Nat) (v : Fin n -> Real) : Real :=
  Finset.univ.sum (fun i : Fin n => (v i)^2)

def bounds (n : Nat) (A : Mat n) (a alpha : Real) : Prop :=
  symm n A /\ forall v : Fin n -> Real,
    a * sqnorm n v <= qform n A v /\ qform n A v <= alpha * sqnorm n v

noncomputable def frob (n : Nat) (A : Mat n) : Real :=
  Real.sqrt (Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin n => (A i j)^2)))

noncomputable def op (n : Nat) (A B : Mat n) (c : Real) (X : Mat n) : Mat n :=
  fun i j => (A * X * B) i j + (B * X * A) i j + c * X i j

noncomputable def iterate (n : Nat) (A B D X0 : Mat n) (c eta : Real) : Nat -> Mat n
  | 0 => X0
  | t+1 => fun i j => iterate n A B D X0 c eta t i j +
      eta * (D i j - op n A B c (iterate n A B D X0 c eta t) i j)

theorem main : forall (n : Nat) (A B D X0 : Mat n) (a alpha b beta c : Real),
    0 < a -> a <= alpha -> 0 < b -> b <= beta -> bounds n A a alpha ->
    bounds n B b beta -> symm n D -> symm n X0 -> 0 < 2*a*b+c ->
    let mu := 2*a*b+c
    let M := 2*alpha*beta+c
    exists X : Mat n, symm n X /\ op n A B c X = D /\
      (forall Y : Mat n, symm n Y -> op n A B c Y = D -> Y = X) /\
      forall t : Nat, symm n (iterate n A B D X0 c (2/(mu+M)) t) /\
        frob n (iterate n A B D X0 c (2/(mu+M)) t - X) <=
          ((M-mu)/(M+mu))^t * frob n (X0-X) := by
  sorry

end OMA.S_mo_307402
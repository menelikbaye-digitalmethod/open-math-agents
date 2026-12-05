import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Root-free lower and upper bounds on the spectral radius

Source: J. M. isn't a mathematician, https://mathoverflow.net/questions/35445
(13 August 2010).
Credit: @DanielSiwecki (AI-assisted).

For a nonempty square matrix H, let rho be its spectral radius. For
any fixed positive integer k, the absolute trace of H^k divided by
n, raised to the power 1/k, is a lower bound for rho. The Frobenius
norm of H^k raised to the same power is an upper bound. This follows
from the eigenvalue power-sum identity and the norm bound on the
spectral radius. It applies in particular to a centered Hessenberg
matrix, without computing characteristic polynomial coefficients.
The upper bounds converge by the finite-dimensional Gelfand formula.
The supremum of the lower bounds equals rho: if rho>0, the phases
of all eigenvalues of modulus rho simultaneously approach 1 along
an unbounded integer subsequence by simultaneous Diophantine
approximation, while the smaller eigenvalues divided by rho decay.
The normalized power sums along that subsequence converge to the
positive multiplicity of the dominant eigenvalues divided by n.
If rho=0, every power sum vanishes. No assertion of monotonicity
or uniform accuracy at a small fixed k is made. A fixed k uses
matrix products and a trace, not an eigenvalue iteration, although
it is not guaranteed faster than a full eigensolver. The theorem
is a partial answer with an explicit two-sided certificate, not
an algorithm guaranteed to give two or three digits cheaply.
Statement formalisation only; proof remains a target.
-/

namespace OMA.S_mo_35445

abbrev Mat (n : Nat) := Matrix (Fin n) (Fin n) Complex

def eigen (n : Nat) (A : Mat n) (z : Complex) : Prop :=
  exists v : Fin n -> Complex, (exists i, v i ≠ 0) /\
    forall i : Fin n, Finset.univ.sum (fun j : Fin n => A i j * v j) = z * v i

noncomputable def rho (n : Nat) (A : Mat n) : Real :=
  sSup (Set.image norm {z : Complex | eigen n A z})

noncomputable def lower (n : Nat) (A : Mat n) (k : Nat) : Real :=
  Real.rpow (norm (Finset.univ.sum (fun i : Fin n => (A^k) i i)) / (n : Real))
    (1/(k : Real))

noncomputable def upper (n : Nat) (A : Mat n) (k : Nat) : Real :=
  Real.rpow (Real.sqrt (Finset.univ.sum (fun i : Fin n =>
    Finset.univ.sum (fun j : Fin n => (norm ((A^k) i j))^2)))) (1/(k : Real))

theorem main : forall (n : Nat) (A : Mat n), 0 < n ->
    (forall k : Nat, 0 < k -> lower n A k <= rho n A /\ rho n A <= upper n A k) /\
    Filter.Tendsto (fun k : Nat => upper n A (k+1)) Filter.atTop (nhds (rho n A)) /\
    (forall eps : Real, 0 < eps -> exists k : Nat, 0 < k /\ rho n A - eps < lower n A k) := by
  sorry

end OMA.S_mo_35445
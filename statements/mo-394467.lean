import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Sparse Erdos-Renyi adjacency and Laplacian concentration

Source: alext87, https://mathoverflow.net/questions/394467 (3 June 2021).
Credit: @DanielSiwecki (AI-assisted).

Benaych-Georges, Bordenave and Knowles, Spectral radii of sparse
random matrices, Ann. Inst. H. Poincare Probab. Statist. 56 (2020),
2141--2161, DOI 10.1214/19-AIHP1033, Theorem 2.7, (2.6), and (2.4),
provide the adjacency estimate below. Write d=np (an upper bound
on the mean degree), and assume 1 <= d and d^5 <= n. Then the
centered adjacency divided by sqrt(d) satisfies their Assumption
2.4 with q=sqrt(d) and kappa=1; the zero diagonal is permitted.
Their expectation estimate is at most 2 sqrt(d)+C sqrt(log n),
with subgaussian additive fluctuations on the original scale.
For the centered Laplacian, the triangle inequality adds the
maximum absolute centered degree. Scalar Bernstein and a union
bound give its tail at t as at most 2n exp(-t^2/(2(d+t/3))).
The two events yield the displayed Laplacian bound. These bounds
cover d of order (log n)^k for any fixed positive integer k and
large n. The adjacency leading upper constant is 2 for k>1
with suitable vanishing relative error, but the Laplacian bound
need not be sharp. Independent Bernoulli bits are sampled on all
ordered pairs and only the upper triangle is used, so unused bits
sum out. A finite sum defines every probability without requiring
a measure-theoretic graph construction. This formalizes known
bounds and a standard consequence, not new sharp asymptotics.
Statement only; formal proof remains a target.
-/

namespace OMA.S_mo_394467

abbrev Bits (n : Nat) := Fin n -> Fin n -> Bool
abbrev Mat (n : Nat) := Fin n -> Fin n -> Real

noncomputable def weight (n : Nat) (p : Real) (b : Bits n) : Real :=
  Finset.univ.prod (fun i : Fin n => Finset.univ.prod (fun j : Fin n => if b i j then p else 1-p))

noncomputable def adj (n : Nat) (b : Bits n) : Mat n := fun i j =>
  if i=j then 0 else if b (min i j) (max i j) then 1 else 0

noncomputable def centered (n : Nat) (p : Real) (b : Bits n) : Mat n :=
  fun i j => adj n b i j - (if i=j then 0 else p)

noncomputable def lap (n : Nat) (p : Real) (b : Bits n) : Mat n :=
  fun i j => (if i=j then Finset.univ.sum (centered n p b i) else 0) - centered n p b i j

noncomputable def symNorm (n : Nat) (A : Mat n) : Real :=
  sSup {v : Real | exists x : Fin n -> Real,
    Finset.univ.sum (fun i : Fin n => (x i)^2) <= 1 /\
    v = abs (Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin n => x i*A i j*x j)))}

noncomputable def prob (n : Nat) (p : Real) (E : Bits n -> Prop) : Real := by
  classical
  exact (Finset.univ.filter E).sum (weight n p)

theorem main : exists C : Real, 0 < C /\
    forall (n : Nat) (p : Real), 2 <= n -> 0 <= p -> p <= 1 ->
    let d := (n : Real)*p
    1 <= d -> d^5 <= (n : Real) ->
    let B := 2*Real.sqrt d + C*Real.sqrt (Real.log (n : Real))
    (Finset.univ.sum (fun b : Bits n => weight n p b * symNorm n (centered n p b)) <= B) /\
    (forall u : Real, 0 < u ->
      prob n p (fun b => B+u < symNorm n (centered n p b)) <= 2*Real.exp (-(u^2)/C)) /\
    (forall u t : Real, 0 < u -> 0 < t ->
      prob n p (fun b => B+u+t < symNorm n (lap n p b)) <=
        2*Real.exp (-(u^2)/C) + 2*(n : Real)*Real.exp (-(t^2)/(2*(d+t/3)))) := by
  sorry

end OMA.S_mo_394467
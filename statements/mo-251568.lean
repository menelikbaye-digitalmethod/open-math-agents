import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Semidefinite relaxation for generalized sign rank

Source: Shant Boodaghians, https://mathoverflow.net/questions/251568 (6 October 2016).
Credit: @DanielSiwecki
See Rodrigo de Azevedo's answer, https://mathoverflow.net/a/256948.

The answer proposes minimizing the nuclear norm over matrices with the
prescribed signs and a fixed positive margin, via a semidefinite program.
The margin can be set to one by positive rescaling. The nuclear norm is
described by its dual unit ball (the spectral-norm unit ball), so a
nuclear-norm upper bound is expressed without choosing singular vectors.
The block positive semidefinite constraint is expressed as symmetry of
the two diagonal blocks and nonnegativity of the block quadratic form.
The equivalence below states equality of the feasible objective levels
of the nuclear-norm relaxation and its SDP formulation. This does not
assert that the relaxation computes sign rank exactly or has a proven
rank approximation ratio. The formal proof is left for later verification.
-/

namespace OMA.S_mo_251568

abbrev Mat (n m : Nat) := Fin n -> Fin m -> Real

def margin (n m : Nat) (s : Fin n -> Fin m -> Int) (X : Mat n m) : Prop :=
  forall i j, (s i j = 1 -> 1 <= X i j) /\
    (s i j = -1 -> X i j <= -1) /\ (s i j = 0 -> X i j = 0)

def contraction (n m : Nat) (B : Mat n m) : Prop :=
  forall y : Fin m -> Real,
    Finset.univ.sum (fun i : Fin n =>
      (Finset.univ.sum (fun j : Fin m => B i j * y j)) ^ 2) <=
    Finset.univ.sum (fun j : Fin m => (y j)^2)

def nuclearLe (n m : Nat) (X : Mat n m) (t : Real) : Prop :=
  forall B : Mat n m, contraction n m B ->
    Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin m => X i j * B i j)) <= t

def blockPSD (n m : Nat) (X : Mat n m) (U : Mat n n) (V : Mat m m) : Prop :=
  (forall i j, U i j = U j i) /\ (forall i j, V i j = V j i) /\
  forall (x : Fin n -> Real) (y : Fin m -> Real),
    0 <= Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin n => x i * U i j * x j)) +
      2 * Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin m => x i * X i j * y j)) +
      Finset.univ.sum (fun i : Fin m => Finset.univ.sum (fun j : Fin m => y i * V i j * y j))

theorem main : forall (n m : Nat) (s : Fin n -> Fin m -> Int) (t : Real),
    (forall i j, s i j = -1 \/ s i j = 0 \/ s i j = 1) ->
    ((exists X : Mat n m, margin n m s X /\ nuclearLe n m X t) <->
      (exists (X : Mat n m) (U : Mat n n) (V : Mat m m),
        margin n m s X /\ blockPSD n m X U V /\
        Finset.univ.sum (fun i : Fin n => U i i) +
          Finset.univ.sum (fun j : Fin m => V j j) <= 2*t)) := by
  sorry

end OMA.S_mo_251568
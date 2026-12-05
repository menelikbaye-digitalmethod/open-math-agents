import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Orthogonality probability of uniform complex lattice vectors

Source: Turbo, https://mathoverflow.net/questions/261584 (7 February 2017).
Credit: @DanielSiwecki

The question asks for sharp asymptotics for independently sampled vectors
with uniform integer real and imaginary coordinates. We fix the four
coordinate ranges and let the dimension tend to infinity, as suggested
in the source discussion. The Hermitian inner product is represented by
its integer real and imaginary parts; its conjugation convention does
not affect the zero event.

For one summand, let A,B,C,D be its four independent centered uniform
integer coordinates. The real part AC+BD and imaginary part AD-BC have
zero covariance and variances v(a)*v(c)+v(b)*v(d) and
v(a)*v(d)+v(b)*v(c), respectively, with v(m)=m(m+1)/3.
The support contains zero and each signed coordinate unit vector whose
variance is positive: set the corresponding two factors to one or minus
one and all other factors to zero. Thus the lattice is aperiodic and
has full span on precisely its nondegenerate axes. The lattice local
central limit theorem yields the stated constants in dimensions one
and two. In dimension zero the probability is identically one.
The theorem states this proposed asymptotic answer; its formal proof
is left for subsequent verification.
-/

namespace OMA.S_mo_261584

open Filter

abbrev Sample (a b c d : Nat) :=
  Fin (2*a+1) × Fin (2*b+1) × Fin (2*c+1) × Fin (2*d+1)

def centered (m : Nat) (i : Fin (2*m+1)) : Int := (i.val : Int) - (m : Int)

def reTerm (a b c d : Nat) (x : Sample a b c d) : Int :=
  centered a x.1 * centered c x.2.2.1 + centered b x.2.1 * centered d x.2.2.2

def imTerm (a b c d : Nat) (x : Sample a b c d) : Int :=
  centered a x.1 * centered d x.2.2.2 - centered b x.2.1 * centered c x.2.2.1

noncomputable def probZero (a b c d n : Nat) : Real := by
  classical
  exact ((Finset.univ.filter (fun x : Fin n -> Sample a b c d =>
    Finset.univ.sum (fun i : Fin n => reTerm a b c d (x i)) = 0 /\
    Finset.univ.sum (fun i : Fin n => imTerm a b c d (x i)) = 0)).card : Real) /
    (Fintype.card (Fin n -> Sample a b c d) : Real)

noncomputable def variance (m : Nat) : Real := (m : Real) * ((m : Real)+1) / 3

theorem main : forall a b c d : Nat, c <= a -> d <= b ->
    let u := variance a * variance c + variance b * variance d
    let v := variance a * variance d + variance b * variance c
    (0 < u -> 0 < v -> Tendsto (fun n : Nat => (n : Real) * probZero a b c d n)
      atTop (nhds (1 / (2 * Real.pi * Real.sqrt (u*v))))) /\
    (0 < u -> v = 0 -> Tendsto (fun n : Nat => Real.sqrt (n : Real) * probZero a b c d n)
      atTop (nhds (1 / Real.sqrt (2*Real.pi*u)))) /\
    (u = 0 -> 0 < v -> Tendsto (fun n : Nat => Real.sqrt (n : Real) * probZero a b c d n)
      atTop (nhds (1 / Real.sqrt (2*Real.pi*v)))) /\
    (u = 0 -> v = 0 -> forall n : Nat, probZero a b c d n = 1) := by
  sorry

end OMA.S_mo_261584
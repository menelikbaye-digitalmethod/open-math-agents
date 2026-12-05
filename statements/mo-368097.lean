import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Certified finite-horizon approximation for random rectangle cuts

Source: Penelope Benenati, https://mathoverflow.net/questions/368097 (1 August 2020).
Credit: @DanielSiwecki (AI-assisted).

The target has positive side lengths r,s and nonnegative left, right,
bottom, top margins a,b,c,d. At each step choose an axis uniformly
and a uniformly distributed cut along that axis in the current box.
If the target is missed, retain the component containing it. A single
uniform variable encodes both the axis and the conditional cut location.
The recursion F_k below gives the probability of a hit orthogonal to
the r side by step k. Integrating over the location of a miss yields
four one-dimensional integrals on the new margins. The immediate
success term is r/(2*(r+a+b)). The recursion starts at zero.
All four margins can only decrease before termination. Thus the
conditional probability of a hit at any step is at least
h=(r/(r+a+b)+s/(s+c+d))/2, using the initial margins. Induction
bounds survival for k steps by (1-h)^k. In particular the eventual
probability is the limit of F_k and lies in [F_k,F_k+(1-h)^k].
The complementary axis probability is one minus this limit. This
answers the placement-dependent question via a convergent recursion
with explicit truncation error, not a closed elementary formula.
The finite-horizon probabilities are defined independently using a
product of uniform measures, and the formal proof remains a target.
-/

namespace OMA.S_mo_368097

open MeasureTheory

structure Margins where
  a : Real
  b : Real
  c : Real
  d : Real

inductive State where
  | live : Margins -> State
  | hitX : State
  | hitY : State

noncomputable def step (r s : Real) (st : State) (u : Real) : State :=
  match st with
  | .hitX => .hitX
  | .hitY => .hitY
  | .live m =>
    if u < 1/2 then
      let x := 2*u*(r+m.a+m.b)
      if x < m.a then .live { m with a := m.a-x }
      else if x <= m.a+r then .hitX
      else .live { m with b := x-m.a-r }
    else
      let y := (2*u-1)*(s+m.c+m.d)
      if y < m.c then .live { m with c := m.c-y }
      else if y <= m.c+s then .hitY
      else .live { m with d := y-m.c-s }

noncomputable def run (r s : Real) (m : Margins) (u : Nat -> Real) : Nat -> State
  | 0 => .live m
  | k+1 => step r s (run r s m u k) (u k)

noncomputable def uniform : Measure Real := volume.restrict (Set.Icc 0 1)

noncomputable def hitProb (r s : Real) (m : Margins) (k : Nat) (hit : State) : Real :=
  ((Measure.pi (fun _ : Fin k => uniform))
    (fun u => run r s m (fun t => if h : t < k then u (Fin.mk t h) else 0) k = hit)).toReal

noncomputable def recur (r s : Real) : Nat -> Margins -> Real
  | 0, _ => 0
  | k+1, m =>
      (r + integral (volume.restrict (Set.Icc 0 m.a)) (fun a => recur r s k {m with a := a}) +
        integral (volume.restrict (Set.Icc 0 m.b)) (fun b => recur r s k {m with b := b})) /
          (2*(r+m.a+m.b)) +
      (integral (volume.restrict (Set.Icc 0 m.c)) (fun c => recur r s k {m with c := c}) +
        integral (volume.restrict (Set.Icc 0 m.d)) (fun d => recur r s k {m with d := d})) /
          (2*(s+m.c+m.d))

theorem main : forall (r s : Real) (m : Margins),
    0 < r -> 0 < s -> 0 <= m.a -> 0 <= m.b -> 0 <= m.c -> 0 <= m.d ->
    let h := (r/(r+m.a+m.b)+s/(s+m.c+m.d))/2
    (forall k : Nat, hitProb r s m k State.hitX = recur r s k m /\
      1-hitProb r s m k State.hitX-hitProb r s m k State.hitY <= (1-h)^k) /\
    exists P : Real, 0 <= P /\ P <= 1 /\
      Filter.Tendsto (fun k => hitProb r s m k State.hitX) Filter.atTop (nhds P) /\
      Filter.Tendsto (fun k => hitProb r s m k State.hitY) Filter.atTop (nhds (1-P)) /\
      forall k : Nat, recur r s k m <= P /\ P <= recur r s k m+(1-h)^k := by
  sorry

end OMA.S_mo_368097
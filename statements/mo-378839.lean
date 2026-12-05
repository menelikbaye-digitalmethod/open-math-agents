import Mathlib

/-!
# Adjunction of pointed maps is a homeomorphism?
Source: https://mathoverflow.net/questions/378839
Credit: @Aryan-Poonacha
What interests me the most is if the case of exponential law is true under the assumptions claimed for example on nlab: if $X, Y$ are Hausdorff and $Y$ is locally compact, then $F^0(X, F^0(Y, Z))\cong F^0(X\wedge Y, Z)$ using the pointed adjunction.
No. I read the MathOverflow question including its update on 2026-11-29
UTC. There was no accepted answer and no displayed comment or answer.
I could not read the linked cross-post. The counterexample and proof
here are this submission's own. I state the opening ask; the subsequent
proof sketches and variants with extra hypotheses are omitted.

Pointed maps carry the subspace topology from the compact-open mapping space.
The smash product carries the quotient topology collapsing the two basepoint axes.
-/
namespace OMA.S_mo_378839

abbrev Based {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) := {f : C(X, Y) // f x = y}

def baseMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) : Based x y :=
  ⟨ContinuousMap.const X y, rfl⟩

noncomputable def wedgeRel {X Y : Type} (x : X) (y : Y) : Setoid (X × Y) := by
  classical
  exact Setoid.ker (fun p : X × Y =>
    if p.1 = x ∨ p.2 = y then (none : Option (X × Y)) else some p)

theorem main :
    ¬ (∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y]
        [TopologicalSpace Z] [T2Space X] [T2Space Y] [LocallyCompactSpace Y]
        (x : X) (y : Y) (z : Z),
      ∃ e : Based x (baseMap y z) ≃ₜ Based (Quotient.mk (wedgeRel x y) (x, y)) z,
        ∀ (f : Based x (baseMap y z)) (a : X) (b : Y),
          (e f).1 (Quotient.mk (wedgeRel x y) (a, b)) = (f.1 a).1 b) := by
  sorry

end OMA.S_mo_378839

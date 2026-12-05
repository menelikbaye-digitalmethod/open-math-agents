import Mathlib

/-!
# Which groups have undetectable third U(1)-cohomology?

Source: https://mathoverflow.net/questions/378205

A categorical Schur detector is a collection of proper subgroups whose total restriction map
on third group cohomology with circle coefficients is injective. The question asks whether
there are any other finite groups without such a detector besides cyclic and dicyclic groups
of prime-power order. `main` says that there is such a group. A disproof would show that
every finite group outside those families has a categorical Schur detector.

Formalization notes:
* `UnitAddCircle` is the additive circle ℝ/ℤ. We use it as an abstract abelian group with
  trivial action, equivalent to U(1) under multiplication via the exponential map.
* The cochain formulas are the inhomogeneous differential in degrees two and three for the
  trivial action. A cocycle that is globally nontrivial but a coboundary on every proper
  subgroup represents a nonzero element in the kernel of the total restriction map over
  all proper subgroups. This collection detects at least as many classes as any subcollection.
* The excluded isomorphism types are cyclic or dicyclic groups of prime-power order.
  Mathlib's `QuaternionGroup n` with `0 < n` is the dicyclic group of order `4 * n`.
-/

namespace OMA.S_mo_378205

noncomputable def coboundary {G : Type} [Group G] (b : G → G → UnitAddCircle)
    (x y z : G) : UnitAddCircle :=
  b y z - b (x * y) z + b x (y * z) - b x y

def IsCocycle {G : Type} [Group G] (c : G → G → G → UnitAddCircle) : Prop :=
  ∀ w x y z, c x y z - c (w * x) y z + c w (x * y) z - c w x (y * z) + c w x y = 0

theorem main : ∃ (G : Type) (grp : Group G), letI := grp
    Finite G ∧
    ¬ (IsPrimePow (Nat.card G) ∧
      (IsCyclic G ∨ ∃ n : ℕ, 0 < n ∧ Nonempty (G ≃* QuaternionGroup n))) ∧
    ∃ c : G → G → G → UnitAddCircle, IsCocycle c ∧
      (¬ ∃ b : G → G → UnitAddCircle, ∀ x y z, coboundary b x y z = c x y z) ∧
      ∀ S : Subgroup G, S ≠ ⊤ → ∃ b : S → S → UnitAddCircle,
        ∀ x y z : S, coboundary b x y z = c x y z := by
  sorry

end OMA.S_mo_378205

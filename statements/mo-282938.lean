import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finite.Defs

/-!
# Short exact sequence in nonabelian group cohomology and finitness condition

Source: https://mathoverflow.net/questions/282938
Credit: @xor2k

The post: 'Let 1 → A → B → C → 1 be an exact sequence of (nonabelian) G-groups. Then there is
a well-known exact sequence of pointed sets
1 → A^G → B^G → C^G → H^1(G,A) → H^1(G,B) → H^1(G,C).
In Serre's Galois cohomology it is claimed (Sec. 5.5) that in order to H^1(G,B) being finite
it is sufficient that H^1(G,C) is finite and Im(H^1(G,A_b) → H^1(G,B_b)) are finite for all
b ∈ Z^1(G,B), where A_b is the twisted G-group A (defined by the new action
g*a = b_g g·a b_g^{-1}). So, my question is: can one show an example when the condition that
H^1(G,A) and H^1(G,C) are finite is not sufficient for H^1(G,B) being finite?'

What is stated: such an example exists, namely a group `G` and an exact sequence
`1 → A → B → C → 1` of `G`-groups with `H^1(G,A)` and `H^1(G,C)` finite and `H^1(G,B)`
infinite.

Reading choices.
* A `G`-group is a group `A` on which `G` acts by group automorphisms
  (`MulDistribMulAction G A`); the maps `A → B` and `B → C` are group homomorphisms that
  commute with the action; exactness means: `A → B` injective, its range equal to the kernel
  of `B → C`, and `B → C` surjective.
* Nonabelian cohomology as in Serre, Galois cohomology, Chapter I, Section 5.1: a 1-cocycle
  is a map `f : G → A` with `f (g * h) = f g * g • f h`; two cocycles `f`, `f'` are
  cohomologous when there is `a : A` with `f' g = a⁻¹ * f g * g • a` for all `g`; `H^1(G,A)`
  is the set of classes. Being cohomologous is an equivalence relation, so the quotient
  `Quot` below is the set of classes of that relation itself.
* Serre works with a profinite group `G`, discrete `G`-groups and continuous cocycles. The
  statement asks for a FINITE group `G` (discrete topology), for which every action and every
  cocycle is continuous, so the example is one in the abstract and in the profinite setting
  at once. Asking for `G` finite only makes the existence claim stronger.
* No further condition is put on the action; the groups are in `Type`.

The April 2024 dump of the page has no answers; later answers were not available.
-/

namespace OMA.S_mo_282938

/-- 1-cocycles of `G` with values in the `G`-group `A`: maps `f` with
`f (g * h) = f g * g • f h`. -/
def Z1 (G A : Type) [Group G] [Group A] [MulDistribMulAction G A] : Type :=
  {f : G → A // ∀ g h : G, f (g * h) = f g * g • f h}

/-- Two cocycles `f`, `f'` are cohomologous when `f' g = a⁻¹ * f g * g • a` for some `a`. -/
def Cohomologous (G A : Type) [Group G] [Group A] [MulDistribMulAction G A]
    (f f' : Z1 G A) : Prop :=
  ∃ a : A, ∀ g : G, f'.1 g = a⁻¹ * f.1 g * g • a

/-- The pointed set `H^1(G,A)`: cocycles modulo the relation of being cohomologous. -/
def H1 (G A : Type) [Group G] [Group A] [MulDistribMulAction G A] : Type :=
  Quot (Cohomologous G A)

/-- There are a finite group `G` and an exact sequence `1 → A → B → C → 1` of `G`-groups such
that `H^1(G,A)` and `H^1(G,C)` are finite while `H^1(G,B)` is infinite. -/
theorem main :
    ∃ (G : Type) (_ : Group G) (_ : Finite G)
      (A B C : Type) (_ : Group A) (_ : Group B) (_ : Group C)
      (_ : MulDistribMulAction G A) (_ : MulDistribMulAction G B) (_ : MulDistribMulAction G C)
      (i : A →* B) (p : B →* C),
      (∀ (g : G) (a : A), i (g • a) = g • i a) ∧
      (∀ (g : G) (b : B), p (g • b) = g • p b) ∧
      Function.Injective i ∧ i.range = p.ker ∧ Function.Surjective p ∧
      Finite (H1 G A) ∧ Finite (H1 G C) ∧ Infinite (H1 G B) := by
  sorry

end OMA.S_mo_282938

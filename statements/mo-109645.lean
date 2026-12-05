import Mathlib

/-!
Source: https://mathoverflow.net/questions/109645
Credit: @joaonevess

> Can stabilizer groups in an orbifold have global twisting?
>
> The coarse spaces of $M_1$ and $M_2$ are both $S^1=\mathbb R/\mathbb Z$,
> and in both $M_1$ and $M_2$, all points have stabilizer group isomorphic
> to $\mathbb Z/3$. Are $M_1$ and $M_2$ isomorphic as orbifolds?

The two orbifolds are the quotient differentiable stacks of the actions
in the question. The groups are the direct product and the semidirect
product of the cyclic group of order three by the integers. The unique
nontrivial action sends the integer generator to inversion. In both
cases the action on the real line is translation by the integer
projection, as encoded by the two anchor equations.

An isomorphism of these orbifolds means Morita equivalence of their
translation Lie groupoids. The definition is the smooth biprincipal
bibundle for the two actions. Its anchors to the two real lines are
surjective local diffeomorphisms, and each discrete group acts freely
and transitively on the fibers of the other anchor. The inverse of
the right action is written as a left action, so the two commuting
actions are encoded by an action of the product group. The concrete
isomorphism question is main, with no requirement to cover the identity
on the coarse circle.

The sole answer explains that the two orbifolds are distinct as stacks
and hence that global twisting occurs. The proof detects the difference
by transporting a nonidentity central stabilizer element along a
hypothetical bibundle. Local constancy and connectedness force its
transport to be central in the other group, which is impossible.
No numerical source data are given.
-/

namespace OMA.S_mo_109645

open scoped Manifold ContDiff

abbrev C3 := Multiplicative (ZMod 3)
abbrev Z := Multiplicative ℤ

def inversion : MulAut C3 where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := mul_inv x y

def twist : Z →* MulAut C3 where
  toFun j := inversion ^ j.toAdd
  map_one' := zpow_zero _
  map_mul' j k := zpow_add _ j.toAdd k.toAdd

abbrev Direct := C3 × Z
abbrev Twisted := C3 ⋊[twist] Z

def directQuotient : Direct →* Z := MonoidHom.snd C3 Z

def twistedQuotient : Twisted →* Z := SemidirectProduct.rightHom

structure SmoothBibundle {G H : Type} [Group G] [Group H] (πG : G →* Z) (πH : H →* Z) where
  P : Type
  topology : TopologicalSpace P
  hausdorff : @T2Space P topology
  countable : @SecondCountableTopology P topology
  charted : @ChartedSpace ℝ _ P topology
  manifold : letI := topology; letI := charted; IsManifold 𝓘(ℝ, ℝ) ∞ P
  action : MulAction (G × H) P
  a : P → ℝ
  b : P → ℝ
  a_surjective : Function.Surjective a
  b_surjective : Function.Surjective b
  a_local : letI := topology; letI := charted; IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ a
  b_local : letI := topology; letI := charted; IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ b
  smooth_action : letI := topology; letI := charted; letI := action
    ∀ gh : G × H, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : P => gh • p)
  a_eq : letI := action
    ∀ (g : G) (h : H) (p : P), a ((g,h) • p) = a p + ((πG g).toAdd : ℝ)
  b_eq : letI := action
    ∀ (g : G) (h : H) (p : P), b ((g,h) • p) = b p + ((πH h).toAdd : ℝ)
  right_principal : letI := action
    ∀ p q, a p = a q → ∃! h : H, ((1 : G),h) • p = q
  left_principal : letI := action
    ∀ p q, b p = b q → ∃! g : G, (g,(1 : H)) • p = q

theorem main : Nonempty (SmoothBibundle directQuotient twistedQuotient) := by
  sorry

end OMA.S_mo_109645

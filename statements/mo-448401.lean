import Mathlib

/-!
# Assigning a finite number, $n(G)$, to an elementary amenable group $G$ with $\operatorname{cd}G<\infty$

Source: https://mathoverflow.net/questions/448401
Credit: @pankajarm

What is stated: the asker lets n(G) be the maximal length of a strict chain of retracts
1 < H_1 < ... < H_k = G of a finitely generated elementary amenable group G of finite
cohomological dimension, and asks: is n(G) = h(G) + 1 (h the Hirsch length)? The answer is no,
and the Lean statement is the counterexample: in the integral Heisenberg group (the group on
triples of integers with (a,b,c)(a',b',c') = (a+a', b+b', c+c'+a b'), i.e. upper unitriangular
3 x 3 integer matrices) there is no chain of retracts 1 < H_1 < H_2 < G. So every strict chain
of retracts has at most three members (1, one infinite cyclic retract, G), while this group is
finitely generated, torsion-free nilpotent (so elementary amenable), has cohomological
dimension 3 and Hirsch length 3, so h(G) + 1 = 4.
Reading choices: `IsRetract H` is the asker's definition (a homomorphism r : G -> G with image
in H that fixes H pointwise; the asker's epimorphism G -> H). The Heisenberg group is given as
any group `G` with a bijection `e` to triples of integers that turns multiplication into the
displayed law, which determines it up to isomorphism. The asker's length convention is not
fully explicit (counting the trivial subgroup or not: n(Z^d) = d + 1 or d); the count is
below h(G) + 1 = 4 in both conventions (3 or 2). The values h(G) = 3 and cd G = 3 for the
Heisenberg group are standard and are not part of the Lean statement.
Asks left out: the open-ended first half (can n(G) be determined in terms of h(G), cd G or other
invariants).
How it is settled: refuted by this counterexample, proved in the proof file (a retraction of
the Heisenberg group that is not the identity kills the centre, so its image is abelian and
meets the centre trivially, hence has rank one, and a rank one retract has no proper nontrivial
retract).
-/

namespace OMA.S_mo_448401

/-- `H` is a retract of `G`: there is an endomorphism of `G` with image inside `H` that is the
identity on `H`. -/
def IsRetract {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∃ r : G →* G, (∀ g, r g ∈ H) ∧ ∀ h ∈ H, r h = h

theorem main : ∀ (G : Type) [Group G] (e : G ≃ ℤ × ℤ × ℤ),
    (∀ g h : G, e (g * h) =
      ((e g).1 + (e h).1, (e g).2.1 + (e h).2.1, (e g).2.2 + (e h).2.2 + (e g).1 * (e h).2.1)) →
    ¬ ∃ H₁ H₂ : Subgroup G, IsRetract H₁ ∧ IsRetract H₂ ∧ ⊥ < H₁ ∧ H₁ < H₂ ∧ H₂ < ⊤ := by sorry

end OMA.S_mo_448401

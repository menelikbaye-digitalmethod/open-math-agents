import Mathlib

/-!
# Group of units of a valuation

Source: https://mathoverflow.net/questions/250387
Credit: @pankajarm

What is stated: for a field K and a subgroup G of the unit group of K, put
M = {x in K : 1 + x * g lies in G for every g in G} (the predicate InM G x below). Then G is the
group of units of a valuation on K, i.e. there is a valuation v on K with G = {x : v x = 1},
if and only if the following two axioms hold:
(a) every nonzero x in K lies in G, or lies in M, or has its inverse in M;
(b) M is closed under addition.
This answers the question of which axioms a subgroup G must satisfy to be the group of units of
a valuation (the group analogue of the valuation ring criterion: x in R or 1/x in R).
Reading choices: valuations are Mathlib valuations, written multiplicatively with values in a
linearly ordered commutative group with zero, so the asker's additive condition v(x) = 0 reads
v x = 1; the value group is taken in the same universe as K (no loss, since the value group of
the associated valuation ring is a quotient of the units of K). Membership of an element of K in
G is expressed through the coercion from the units of K. The trivial valuation is allowed
(G = all units, M = {0}). The axiom -1 in G noted by the asker is not listed because it follows
from (a).
Asks left out: none (the asker's attempted construction of an order on K^*/G is not formalised;
the criterion is intrinsic to G).
How it is settled: proved in the proof file. If v exists then M = {x : v x < 1}, giving (a), (b).
Conversely (a), (b) make the union of M and G a valuation subring whose unit group is G.
-/

namespace OMA.S_mo_250387

universe u

/-- The set M attached to G: all x in K with 1 + x * g in G for every g in G. -/
def InM {K : Type u} [Field K] (G : Subgroup Kˣ) (x : K) : Prop :=
  ∀ g ∈ G, ∃ h ∈ G, (h : K) = 1 + x * (g : K)

theorem main : ∀ (K : Type u) [Field K] (G : Subgroup Kˣ),
    (∃ (Γ : Type u) (_ : LinearOrderedCommGroupWithZero Γ) (v : Valuation K Γ),
        ∀ x : Kˣ, x ∈ G ↔ v (x : K) = 1) ↔
    ((∀ x : Kˣ, x ∈ G ∨ InM G (x : K) ∨ InM G ((x : K)⁻¹)) ∧
      ∀ x y : K, InM G x → InM G y → InM G (x + y)) := by sorry

end OMA.S_mo_250387

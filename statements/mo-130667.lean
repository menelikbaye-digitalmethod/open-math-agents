import Mathlib

/-!
# Special automorphisms of extraspecial groups

Source: https://mathoverflow.net/questions/130667
Credit: @joaonevess

Let $G$ be an extraspecial group of order $p^{2r+1}$ (where $p$ is an odd prime),
and let $V$ be a faithful representation of $G$. Consider the normal subgroup
$H$ of $Aut(G)$ consisting of all elements of $Aut(G)$ acting trivially on the
center $Z(G)$.

Is every element of $H$ induced by $SL(V)$ ? More generally, is it true that
$H=Aut_{SL(V)}(G)$ ?

The score-one answer explains why the first inclusion can fail for a
reducible faithful representation. The proof gives an explicit complex
representation of the order-27 Heisenberg group: it is the direct sum
of the regular permutation representation and a three-point action
through a coordinate quotient. A center-fixing automorphism changes the
trace of a represented element, ruling out conjugacy.

The extraspecial condition is that the center, commutator subgroup and
Frattini subgroup coincide and have order $p$. A faithful representation
on a finite-dimensional vector space over a field is expressed in a
basis as an injective homomorphism to the corresponding matrix general
linear group. The source leaves the field and the irreducibility of the
representation unrestricted. The automorphisms in $H$ fix the center
pointwise. The automorphisms in $Aut_{SL(V)}(G)$ are those realized by
conjugation by a determinant-one matrix. Both assertions are included
in the conjunction. The counterexample refutes the inclusion asked for
in the first assertion and hence also the equality.
-/

namespace OMA.S_mo_130667

def Extraspecial (G : Type*) [Group G] (p : ℕ) : Prop :=
  Nat.card (Subgroup.center G) = p ∧
  commutator G = Subgroup.center G ∧ frattini G = Subgroup.center G

def FixesCenter {G : Type*} [Group G] (e : G ≃* G) : Prop :=
  ∀ z ∈ Subgroup.center G, e z = z

def InducedBySL {G K I : Type*} [Group G] [Field K] [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix.GeneralLinearGroup I K) (e : G ≃* G) : Prop :=
  ∃ s : Matrix.SpecialLinearGroup I K, ∀ g,
    ρ (e g) = Matrix.SpecialLinearGroup.toGL s * ρ g *
      (Matrix.SpecialLinearGroup.toGL s)⁻¹

theorem main :
    ∀ (G : Type) [Group G] (p r : ℕ),
      p.Prime → Odd p → Nat.card G = p ^ (2 * r + 1) → Extraspecial G p →
    ∀ (K : Type) [Field K] (I : Type) [Fintype I] [DecidableEq I]
      (ρ : G →* Matrix.GeneralLinearGroup I K), Function.Injective ρ →
      (∀ e, FixesCenter e → InducedBySL ρ e) ∧
      ({e | FixesCenter e} : Set (G ≃* G)) = {e | InducedBySL ρ e} := by
  sorry

end OMA.S_mo_130667

import Mathlib

/-!
# Mod-`p` second homology of a presentation complex

Source: https://mathoverflow.net/questions/126588 (Li Yu, 2013-04-05; CC BY-SA).
Credit: @Toolbloxindex

Let $G$ be a finitely presentable group. If we assume $H_2(G,Z/pZ) =0$, $p$ is a prime, then can we always find a finite presentation $\mathcal{P}$ of $G$ so that its presentation complex $K_{\mathcal{P}}$ satisfies $H_2(K_{\mathcal{P}},Z/pZ)=0$?

Conventions: The prime and both finite cell counts are natural numbers. The group may be in any
universe, and finite presentability is Mathlib's `Group.IsFinitelyPresented`. The coefficients
are `ZMod p`. Group homology is Mathlib's `groupHomology` of the trivial representation, with
`ULift` placing the coefficients in the universe of the group. A presentation has generators
indexed by `Fin m` and relator words in their free group indexed by `Fin n`. The quotient
`PresentedGroup (Set.range rels)` is identified with `G` by a multiplicative equivalence.
The standard presentation complex has one vertex, an oriented edge for each generator and
an oriented 2-cell attached along each indexed relator. Its second cellular boundary sends a
relator to its vector of signed exponent sums modulo the prime. Its degree-two homology is the
kernel of this boundary since there are no 3-cells. Both homology groups vanish when their
underlying types are subsingletons.

Not stated here: The comments' observations about the Hopf exact sequence, universal covers,
and second homotopy groups.
-/

namespace OMA.S_mo_126588

universe u

/-- The cellular boundary matrix from 2-cells to edges, with entries given by signed
exponent sums in the relator words reduced modulo the coefficient modulus. -/
def presentationBoundary {m n : ℕ} (p : ℕ) (rels : Fin n → FreeGroup (Fin m)) :
    Matrix (Fin m) (Fin n) (ZMod p) :=
  fun i j =>
    Multiplicative.toAdd
      (FreeGroup.lift
        (fun generator : Fin m =>
          Multiplicative.ofAdd (if generator = i then (1 : ZMod p) else 0))
        (rels j))

/-- The second cellular homology of the presentation complex, whose degree-three
cellular chains are zero. -/
def presentationH2 {m n : ℕ} (p : ℕ) (rels : Fin n → FreeGroup (Fin m)) :
    Submodule (ZMod p) (Fin n → ZMod p) :=
  LinearMap.ker (Matrix.toLin' (presentationBoundary p rels))

theorem main :
    ∀ (G : Type u) [Group G] [Group.IsFinitelyPresented G] (p : ℕ),
      (p.Prime ∧
        Subsingleton ↥(groupHomology (Rep.trivial (ULift.{u} (ZMod p)) G (ULift.{u} (ZMod p))) 2) →
        ∃ (m n : ℕ) (rels : Fin n → FreeGroup (Fin m)),
          Nonempty (PresentedGroup (Set.range rels) ≃* G) ∧ Subsingleton ↥(presentationH2 p rels)) := by
  sorry

end OMA.S_mo_126588

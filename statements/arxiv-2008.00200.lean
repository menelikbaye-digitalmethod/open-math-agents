import Mathlib

/-!
# Generalised dihedral CI-groups

Source: https://arxiv.org/abs/2008.00200
Credit: @max-otc

Claim: if a finite generalised dihedral group R is a CI-group, then for every odd prime p
the Sylow p-subgroup of R has order p or 9.
Conventions: the Cayley graph Cay(G,S) is taken for S with S⁻¹ = S and 1 ∉ S, with x ~ y iff
x⁻¹ y ∈ S. G is CI if any two such Cayley graphs that are isomorphic have connection sets
related by a group automorphism. G is generalised dihedral if it has an abelian subgroup A of
index 2 and an involution t outside A inverting every element of A.
Not stated here: the abstract's wording 'order p or 9' is read as also allowing a trivial
Sylow p-subgroup (p does not divide |R|), i.e. the p-part of |R| is 1, p, or 9 (the last only
for p = 3).
-/

namespace OMA.S_arxiv_2008_00200

/-- The (undirected) Cayley graph of `G` with connection set `S`. -/
def cay {G : Type} [Group G] (S : Set G) : SimpleGraph G :=
  SimpleGraph.fromRel (fun x y => x⁻¹ * y ∈ S)

/-- `G` is a CI-group. -/
def IsCI (G : Type) [Group G] : Prop :=
  ∀ S T : Set G, S⁻¹ = S → T⁻¹ = T → (1 : G) ∉ S → (1 : G) ∉ T →
    Nonempty (cay S ≃g cay T) → ∃ φ : G ≃* G, φ '' S = T

/-- `G` is generalised dihedral: abelian index-2 subgroup inverted by an involution outside it. -/
def IsGenDihedral (G : Type) [Group G] : Prop :=
  ∃ A : Subgroup G, A.index = 2 ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
    ∃ t : G, t ∉ A ∧ t * t = 1 ∧ ∀ a ∈ A, t * a * t⁻¹ = a⁻¹

theorem main : ∀ (G : Type) [Group G] [Finite G], IsGenDihedral G → IsCI G →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      (Nat.card G).factorization p ≤ 1 ∨ (p = 3 ∧ (Nat.card G).factorization p = 2) := by
  sorry

end OMA.S_arxiv_2008_00200

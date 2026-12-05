import Mathlib

/-!
# Asymptotic dimension of Artin groups

Tselekidis, Conjecture 1.1, https://arxiv.org/html/2203.05746.
The finite labels of the Coxeter matrix give the defining graph. A zero
off-diagonal entry represents an absent edge and imposes no braid relation.
As in Section 2, the bound uses uniformly bounded covers whose intersection
counts with word-metric balls are bounded by the clique number plus one.
-/

namespace OMA.S_arxiv_2203_05746

open scoped ENat

def braidProduct {B : Type} (M : CoxeterMatrix B) (i j : B) : FreeGroup B :=
  ((CoxeterSystem.braidWord M i j).map FreeGroup.of).prod

def artinRelations {B : Type} (M : CoxeterMatrix B) : Set (FreeGroup B) :=
  {r | ∃ i j, i ≠ j ∧ M i j ≠ 0 ∧ r = braidProduct M i j * (braidProduct M j i)⁻¹}

abbrev ArtinGroup {B : Type} (M : CoxeterMatrix B) := PresentedGroup (artinRelations M)

def definingGraph {B : Type} (M : CoxeterMatrix B) : SimpleGraph B :=
  SimpleGraph.fromRel (fun i j => M i j ≠ 0)

def signedGenerator {B : Type} (M : CoxeterMatrix B) (b : B × Bool) : ArtinGroup M :=
  let g : ArtinGroup M := PresentedGroup.of b.1
  if b.2 then g else g⁻¹

/-- Word distance at most R in the generators indexed by B and their inverses. -/
def Within {B : Type} (M : CoxeterMatrix B) (R : ℕ) (x y : ArtinGroup M) : Prop :=
  ∃ word : List (B × Bool), word.length ≤ R ∧ (word.map (signedGenerator M)).prod = x⁻¹ * y

def AsdimLe {B : Type} (M : CoxeterMatrix B) (m : ℕ) : Prop :=
  ∀ R : ℕ, ∃ (D : ℕ) (cover : Set (Set (ArtinGroup M))),
    (∀ x, ∃ U ∈ cover, x ∈ U) ∧
    (∀ U ∈ cover, ∀ x ∈ U, ∀ y ∈ U, Within M D x y) ∧
    ∀ x, {U | U ∈ cover ∧ ∃ y ∈ U, Within M R x y}.encard ≤ (m : ℕ∞) + 1

theorem main : ∀ (n : ℕ) (M : CoxeterMatrix (Fin n)),
    AsdimLe M (definingGraph M).cliqueNum := by
  sorry

end OMA.S_arxiv_2203_05746

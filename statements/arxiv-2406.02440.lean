import Mathlib

namespace OMA.S_arxiv_2406_02440

universe u

abbrev Faces (n : ℕ) := Set (Finset (Fin n))

def link {n : ℕ} (Δ : Faces n) (A : Finset (Fin n)) : Faces n :=
  {F | Disjoint F A ∧ F ∪ A ∈ Δ}

def nFamily {n : ℕ} (Δ : Faces n) (B : Finset (Fin n)) : Faces n :=
  {F | F ∈ Δ ∧ Disjoint F B ∧ F ∪ B ∉ Δ}

def smallerFamily {n : ℕ} (Δ : Faces n) (B : Finset (Fin n)) : Faces n :=
  {F | F ∈ nFamily Δ B ∧ ∃ B' ⊂ B, F ∪ B' ∉ Δ}

/-- Degree-one relative cohomology of the order-complex pair vanishes
when every relative cocycle is the coboundary of a relative zero-cochain.
Comparable pairs and triples are written in increasing inclusion order. -/
def RelativeH1Vanishes {n : ℕ} (K : Type u) [Field K] (P Q : Faces n) : Prop :=
  ∀ c : Finset (Fin n) → Finset (Fin n) → K,
    (∀ X ∈ Q, ∀ Y ∈ Q, X ⊂ Y → c X Y = 0) →
    (∀ X ∈ P, ∀ Y ∈ P, ∀ Z ∈ P, X ⊂ Y → Y ⊂ Z →
      c Y Z - c X Z + c X Y = 0) →
    ∃ f : Finset (Fin n) → K,
      (∀ X ∈ Q, f X = 0) ∧
      ∀ X ∈ P, ∀ Y ∈ P, X ⊂ Y → c X Y = f Y - f X

/-- The multigraded vanishing criterion of Lemma 2.1 and Theorem 2.5.
For the two families in Definition 2.3, inclusion of the barycentric
order complexes into the corresponding realizations induces the
cohomology isomorphism. Reduced degree-one relative cohomology gives
the same vanishing condition when the support has size one. -/
def T2Vanishes {n : ℕ} (K : Type u) [Field K] (Δ : Faces n) : Prop :=
  ∀ A ∈ Δ, ∀ B : Finset (Fin n), B.Nonempty →
    (∀ b ∈ B, {b} ∈ link Δ A) →
    RelativeH1Vanishes K (nFamily (link Δ A) B) (smallerFamily (link Δ A) B)

def CannotSplit {n : ℕ} (Δ : Faces n) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ →
    ¬ (∀ F : Finset (Fin n), F ∈ Δ ↔ (F ∩ A ∈ Δ ∧ F \ A ∈ Δ))

/-- The connected-matroid formulation of Conjecture 1.
Source: https://arxiv.org/html/2406.02440 -/
theorem main :
    ∀ (K : Type u) [Field K] (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ →
      let Δ : Faces n := {F | M.Indep (F : Set (Fin n))}
      CannotSplit Δ → T2Vanishes K Δ →
      ∃ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ∧ n ≤ B.card + 2 := by
  sorry

end OMA.S_arxiv_2406_02440

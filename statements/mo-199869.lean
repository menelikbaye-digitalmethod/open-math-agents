import Mathlib

/-!
# κ-impediments (according to Shelah, Nash-Williams, Aharoni)

Source: https://mathoverflow.net/questions/199869
Credit: @Andyi955

Let Γ = (M, W, K) be a bipartite graph (with relation K ⊆ M × W).
An espousal is an injective function f : M → W whose graph lies in K, and Γ is espousable if
it admits an espousal. Γ is critical if it is espousable and every espousal is surjective.

For A ⊆ M, let W[A] = {w ∈ W | ∃ m ∈ A, (m, w) ∈ K} and Γ|_A = (A, W[A], K ∩ (A × W[A])).
Following the standard Aharoni-Nash-Williams-Shelah definition of a κ-impediment, Γ is a
κ-impediment if there exists A ⊆ M of cardinality κ such that (M \ A, W, K ∩ ((M \ A) × W))
is critical (equivalently, W[M \ A] = W and Γ|_{M \ A} is critical). A bipartite graph Γ
contains a κ-impediment if there exists X ⊆ M such that Γ|_X is a κ-impediment.

Question: Let Γ = (M, W, K) be a 1-impediment, and partition M = M₁ ⊔ M₂ and W = W₁ ⊔ W₂.
Must at least one of the induced subgraphs Γᵢ = (Mᵢ, Wᵢ, K ∩ (Mᵢ × Wᵢ)) (i = 1, 2) contain
a κ-impediment for some cardinal 1 ≤ κ ≤ ℵ₀?
-/

namespace OMA.S_mo_199869

universe u

/-- A bipartite graph Γ = (M, W, K) represented by its edge relation K : M → W → Prop. -/
structure BipartiteGraph (M W : Type u) where
  K : M → W → Prop

/-- An espousal of Γ = (M, W, K) is an injective map f : M → W such that (m, f m) ∈ K for all m. -/
def IsEspousal {M W : Type u} (Γ : BipartiteGraph M W) (f : M → W) : Prop :=
  Function.Injective f ∧ ∀ m : M, Γ.K m (f m)

/-- Γ is espousable if it admits an espousal. -/
def IsEspousable {M W : Type u} (Γ : BipartiteGraph M W) : Prop :=
  ∃ f : M → W, IsEspousal Γ f

/-- Γ is critical if it is espousable and every espousal is surjective. -/
def IsCritical {M W : Type u} (Γ : BipartiteGraph M W) : Prop :=
  IsEspousable Γ ∧ ∀ f : M → W, IsEspousal Γ f → Function.Surjective f

/-- The neighborhood W[A] = {w ∈ W | ∃ m ∈ A, (m, w) ∈ K} of a subset A ⊆ M. -/
def nbhd {M W : Type u} (Γ : BipartiteGraph M W) (A : Set M) : Set W :=
  {w : W | ∃ m ∈ A, Γ.K m w}

/-- The induced subgraph Γ|_A = (A, W[A], K ∩ (A × W[A])). -/
def restrict {M W : Type u} (Γ : BipartiteGraph M W) (A : Set M) :
    BipartiteGraph A (nbhd Γ A) where
  K m w := Γ.K m.1 w.1

/-- The bipartite subgraph obtained by deleting a subset A ⊆ M while keeping all of W. -/
def deleteLeft {M W : Type u} (Γ : BipartiteGraph M W) (A : Set M) :
    BipartiteGraph (Aᶜ : Set M) W where
  K m w := Γ.K m.1 w

/-- Γ is a κ-impediment (in the Aharoni-Nash-Williams-Shelah sense) if there exists A ⊆ M
with #A = κ such that deleting A from M leaves a critical bipartite graph on (M \ A, W). -/
def IsImpediment {M W : Type u} (Γ : BipartiteGraph M W) (κ : Cardinal.{u}) : Prop :=
  ∃ A : Set M, Cardinal.mk A = κ ∧ IsCritical (deleteLeft Γ A)

/-- Γ contains a κ-impediment if some subset X ⊆ M induces a κ-impediment Γ|_X. -/
def ContainsImpediment {M W : Type u} (Γ : BipartiteGraph M W) (κ : Cardinal.{u}) : Prop :=
  ∃ X : Set M, IsImpediment (restrict Γ X) κ

/-- The induced bipartite subgraph on subsets M' ⊆ M and W' ⊆ W. -/
def induce {M W : Type u} (Γ : BipartiteGraph M W) (M' : Set M) (W' : Set W) :
    BipartiteGraph M' W' where
  K m w := Γ.K m.1 w.1

theorem main :
    ∀ (M W : Type u) (Γ : BipartiteGraph M W)
      (M₁ M₂ : Set M) (W₁ W₂ : Set W),
      IsImpediment Γ 1 →
      M₁ ∪ M₂ = Set.univ → Disjoint M₁ M₂ →
      W₁ ∪ W₂ = Set.univ → Disjoint W₁ W₂ →
      ∃ κ : Cardinal.{u}, 1 ≤ κ ∧ κ ≤ Cardinal.aleph0 ∧
        (ContainsImpediment (induce Γ M₁ W₁) κ ∨ ContainsImpediment (induce Γ M₂ W₂) κ) := by
  sorry

end OMA.S_mo_199869

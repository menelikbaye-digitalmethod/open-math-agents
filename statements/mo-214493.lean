import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Relation

namespace OMA.S_mo_214493

/-- An abstract simplicial complex on `Fin (n + 1)` (a subcomplex of the `n`-simplex),
represented as its finite set of nonempty faces. -/
def IsSimplicialComplex {n : ℕ} (K : Finset (Finset (Fin (n + 1)))) : Prop :=
  (∀ σ ∈ K, σ.Nonempty) ∧
  (∀ σ ∈ K, ∀ τ : Finset (Fin (n + 1)), τ.Nonempty → τ ⊆ σ → τ ∈ K)

/-- The full `n`-simplex on vertices `Fin (n + 1)`. -/
def fullSimplex (n : ℕ) : Finset (Finset (Fin (n + 1))) :=
  Finset.univ.filter Finset.Nonempty

/-- An elementary simplicial collapse removing a free face `σ` together with its unique
proper coface `τ` of cardinality `σ.card + 1`. -/
def ElemCollapse {n : ℕ} (K K' : Finset (Finset (Fin (n + 1)))) : Prop :=
  ∃ σ τ : Finset (Fin (n + 1)),
    σ ∈ K ∧ τ ∈ K ∧ σ ⊂ τ ∧ τ.card = σ.card + 1 ∧
    (∀ ρ ∈ K, σ ⊂ ρ → ρ = τ) ∧
    K' = (K.erase τ).erase σ

/-- `K` collapses to `K'` via a finite sequence of elementary collapses. -/
def CollapsesTo {n : ℕ} (K K' : Finset (Finset (Fin (n + 1)))) : Prop :=
  Relation.ReflTransGen ElemCollapse K K'

/-- A simplicial complex is collapsible if it collapses to a single vertex. -/
def IsCollapsible {n : ℕ} (S : Finset (Finset (Fin (n + 1)))) : Prop :=
  ∃ v : Fin (n + 1), CollapsesTo S {{v}}

theorem main :
    ∀ (n : ℕ) (S : Finset (Finset (Fin (n + 1)))),
      IsSimplicialComplex S →
      IsCollapsible S →
      CollapsesTo (fullSimplex n) S := by
  sorry

end OMA.S_mo_214493

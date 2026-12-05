import Mathlib

/-! user61075, “clustering in a graph on boolean functions,” MathOverflow question 185749.
https://mathoverflow.net/questions/185749/clustering-in-a-graph-on-boolean-functions
Lean formalization and proof contributed by @Cameron-Lyons. -/

namespace OMA.S_mo_185749

open Finset
open scoped Classical
noncomputable section

abbrev Vertex (n : ℕ) := (Fin n → Bool) → (Fin n → Bool)

/-- An edge is indexed by the target and the particular map through which its source factors. -/
def edges (n k : ℕ) : Finset (Vertex n × Vertex n) :=
  univ.filter fun (_, h) ↦ ∃ T : Finset (Fin n), T.card = k ∧
    ∀ x y : Fin n → Bool, (∀ i ∈ T, x i = y i) → h x = h y

def ends (n k : ℕ) (e : ↥(edges n k)) : Finset (Vertex n) :=
  {e.val.2 ∘ e.val.1, e.val.1}

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The two components record internal edges and edges wholly outside the vertex set. -/
def signature (d : E → Finset V) (s : Finset V) : Finset E × Finset E :=
  (univ.filter fun e ↦ d e ⊆ s, univ.filter fun e ↦ d e ⊆ sᶜ)

/-- Count only sets for which the requested proportion is defined. -/
def qualifies (b : ℝ) (p : Finset E × Finset E) : Prop :=
  let incident := Fintype.card E - p.2.card
  0 < incident ∧ b ≤ (p.1.card : ℝ) / incident

/-- Binomial count for prescribed internal and external edges. -/
def completions (d : E → Finset V) (a : ℕ) (p : Finset E × Finset E) : ℕ :=
  let lo := p.1.biUnion d
  let hi := (p.2.biUnion d)ᶜ
  if lo ⊆ hi ∧ lo.card ≤ a then (hi.card - lo.card).choose (a - lo.card) else 0

/-- MathOverflow 185749. Enumerate edge subsets using Möbius inversion to count
size-`a` vertex sets whose internal edges form at least a fraction `b` of incident edges. -/
theorem main : ∀ (n k a : ℕ) (b : ℝ),
    (((univ.powersetCard a).filter fun s ↦ qualifies b (signature (ends n k) s)).card : ℤ) =
      ∑ p ∈ univ.filter (qualifies (E := ↥(edges n k)) b),
        ∑ q ∈ Ici p, IncidenceAlgebra.mu ℤ p q * completions (ends n k) a q := by
  sorry

end
end OMA.S_mo_185749

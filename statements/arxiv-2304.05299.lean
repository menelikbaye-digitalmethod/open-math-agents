import Mathlib

open MeasureTheory

namespace OMA.S_arxiv_2304_05299

/-- Distinct edge labels can have the same pair of endpoints. The order
of the two endpoints is immaterial. -/
private abbrev Graph (V E : Type) := E → V × V

private def IsCyclicallySixConnectedFourRegular {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] (G : Graph V E) : Prop :=
  (∀ v : V, (Finset.univ.filter (fun e => (G e).1 = v)).card +
    (Finset.univ.filter (fun e => (G e).2 = v)).card = 4) ∧
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    let cut := (Finset.univ.filter (fun e =>
      ((G e).1 ∈ S ∧ (G e).2 ∉ S) ∨ ((G e).2 ∈ S ∧ (G e).1 ∉ S))).card
    4 ≤ cut ∧ (cut = 4 → S.card = 1 ∨ S.card + 1 = Fintype.card V)

private abbrev RemainingEdges {V E : Type} (G : Graph V E) (v : V) :=
  {e : E // (G e).1 ≠ v ∧ (G e).2 ≠ v}

private def deleteVertex {V E : Type} (G : Graph V E) (v : V) :
    Graph {u : V // u ≠ v} (RemainingEdges G v) :=
  fun e => (⟨(G e.val).1, e.property.1⟩, ⟨(G e.val).2, e.property.2⟩)

private def IsSpanningTree {V E : Type} [Finite V] (G : Graph V E) (T : Finset E) : Prop :=
  T.card + 1 = Nat.card V ∧
    (SimpleGraph.fromRel (fun u v => ∃ e ∈ T, G e = (u, v))).Connected

private noncomputable def symanzik {V E : Type} [Finite V] [Finite E]
    (G : Graph V E) : MvPolynomial E ℝ := by
  classical
  letI := Fintype.ofFinite E
  exact ∑ T ∈ Finset.univ.powerset.filter (IsSpanningTree G),
    ∏ e ∈ Finset.univ \ T, MvPolynomial.X e

/-- The projective integral in (1.10) fixes the coordinate of `e₀` to one. -/
private noncomputable def period {V E : Type} [Finite V] [Finite E]
    (G : Graph V E) (e₀ : E) : ENNReal := by
  classical
  letI := Fintype.ofFinite {e : E // e ≠ e₀}
  exact ∫⁻ x : {e : E // e ≠ e₀} → ℝ in {x | ∀ e, 0 < x e},
    (ENNReal.ofReal (MvPolynomial.eval
      (fun e => if h : e = e₀ then 1 else x ⟨e, h⟩) (symanzik G)) ^ 2)⁻¹

/-- For `r` copies of every edge, Theorem 1.3 identifies the Martin
invariant with the number of partitions into `2 * r` spanning trees.
Ordering the trees multiplies that number by `(2 * r)!` for both graphs. -/
private noncomputable def orderedTreePartitionCount {V E : Type} [Finite V] [Finite E]
    (G : Graph V E) (r : ℕ) : ℕ :=
  let copies : Graph V (E × Fin r) := fun e => G e.1
  Nat.card {T : Fin (2 * r) → Finset (E × Fin r) //
    (∀ i, IsSpanningTree copies (T i)) ∧ ∀ e, ∃! i, e ∈ T i}

/-- Panzer and Yeats, Conjecture 1.10 (arXiv:2304.05299). Each deleted
vertex leaves an edge available for the projective period integral. -/
theorem main :
    ∀ {n₁ m₁ n₂ m₂ : ℕ}
      (G₁ : Graph (Fin n₁) (Fin m₁)) (G₂ : Graph (Fin n₂) (Fin m₂)),
      IsCyclicallySixConnectedFourRegular G₁ → IsCyclicallySixConnectedFourRegular G₂ →
      ∀ (v₁ : Fin n₁) (v₂ : Fin n₂) (e₁ : RemainingEdges G₁ v₁) (e₂ : RemainingEdges G₂ v₂),
        period (deleteVertex G₁ v₁) e₁ = period (deleteVertex G₂ v₂) e₂ ↔
          ∀ r : ℕ, 0 < r →
            orderedTreePartitionCount (deleteVertex G₁ v₁) r =
              orderedTreePartitionCount (deleteVertex G₂ v₂) r := by
  sorry

end OMA.S_arxiv_2304_05299

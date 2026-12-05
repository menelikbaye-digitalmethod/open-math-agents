import Mathlib

/-!
# Two-torsion in chromatic symmetric homology and planarity

Chandler, Sazdanović, Stella and Yip, Conjecture 4.7 of
https://arxiv.org/abs/1911.13297. The implication from nonplanarity to
two-torsion was proved by Ciliberti and Moci (https://arxiv.org/abs/2103.01543).
The statement below gives the original equivalence.

In q-degree zero, the summand for a spanning subgraph is the permutation
module on cosets of the subgroup that permutes vertices within each connected
component. We use the integer coefficients of the coset sums in the
symmetric group ring. A per-edge map then leaves those coefficients
unchanged, since a coarser coset is the disjoint union of its refinements.
-/

namespace OMA.S_arxiv_1911_13297

open scoped BigOperators

abbrev Edge {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}

def first {n : ℕ} {G : SimpleGraph (Fin n)} (e : Edge G) : Fin n := e.val.1
def second {n : ℕ} {G : SimpleGraph (Fin n)} (e : Edge G) : Fin n := e.val.2

def edgeIndex {n : ℕ} {G : SimpleGraph (Fin n)} (e : Edge G) : ℕ :=
  (first e).val * n + (second e).val

def SameComponent {n : ℕ} {G : SimpleGraph (Fin n)}
    (F : Finset (Edge G)) (a b : Fin n) : Prop :=
  Relation.EqvGen (fun u v => ∃ e ∈ F, first e = u ∧ second e = v) a b

abbrev State {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) :=
  {F : Finset (Edge G) // F.card = i}

abbrev Coefficients {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) :=
  State G i → Equiv.Perm (Fin n) → ℤ

def IsChain {n i : ℕ} {G : SimpleGraph (Fin n)} (c : Coefficients G i) : Prop :=
  ∀ (F : State G i) (σ τ : Equiv.Perm (Fin n)),
    (∀ v, SameComponent F.val v (τ v)) → c F (σ * τ) = c F σ

/-- The sign counts edges preceding the deleted edge in lexicographic order. -/
noncomputable def boundary {n i : ℕ} {G : SimpleGraph (Fin n)}
    (c : Coefficients G (i + 1)) : Coefficients G i := by
  classical
  exact fun F σ => ∑ e : Edge G,
    if h : e ∈ F.val then 0 else
      let larger : State G (i + 1) :=
        ⟨insert e F.val, by rw [Finset.card_insert_of_notMem h, F.property]⟩
      (-1 : ℤ) ^ (F.val.filter (fun f => edgeIndex f < edgeIndex e)).card * c larger σ

/-- A nonzero class killed by two in homological degree one and q-degree zero. -/
def HasTwoTorsion {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ z : Coefficients G 1, IsChain z ∧ boundary z = 0 ∧
    (∃ w : Coefficients G 2, IsChain w ∧ boundary w = (2 : ℕ) • z) ∧
    ¬ (∃ w : Coefficients G 2, IsChain w ∧ boundary w = z)

/-- For finite simple graphs, Fáry's theorem allows a straight-line drawing. -/
def IsPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → ℝ × ℝ, Function.Injective p ∧
    (∀ (e : Edge G) v, p v ∉ openSegment ℝ (p (first e)) (p (second e))) ∧
    (∀ e f : Edge G, e ≠ f →
      Disjoint (openSegment ℝ (p (first e)) (p (second e)))
        (openSegment ℝ (p (first f)) (p (second f))))

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (¬ IsPlanar G) ↔ HasTwoTorsion G := by
  sorry

end OMA.S_arxiv_1911_13297

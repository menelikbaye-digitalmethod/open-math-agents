import Mathlib

/-! Kang and van Loon, *Tree-like distance colouring for planar graphs of
sufficient girth*, arXiv:1805.02156, Conjecture 3.2 in the equivalent
limsup form in the abstract and in Section 1. -/

namespace OMA.S_arxiv_1805_02156

/-- Vertices and edges have independent labels. Different edges may have the
same two endpoints. The order of the two endpoints parametrizes drawing arcs. -/
structure MultiGraph (n m : ℕ) where
  ends : Fin m → Fin n × Fin n
  loopless : ∀ e, (ends e).1 ≠ (ends e).2

def incident {n m : ℕ} (G : MultiGraph n m) (e : Fin m) (v : Fin n) : Prop :=
  (G.ends e).1 = v ∨ (G.ends e).2 = v

/-- The degree counts each incident edge separately, including parallel copies. -/
noncomputable def maximumDegree {n m : ℕ} (G : MultiGraph n m) : ℕ := by
  classical
  exact Finset.univ.sup fun v : Fin n => (Finset.univ.filter fun e => incident G e v).card

/-- A crossing-free plane drawing with a separate simple arc for each edge.
Arc interiors avoid all vertex positions and all other arc interiors. -/
def planar {n m : ℕ} (G : MultiGraph n m) : Prop :=
  ∃ pos : Fin n → ℝ × ℝ, Function.Injective pos ∧
    ∃ arc : Fin m → ℝ → ℝ × ℝ,
      (∀ e, ContinuousOn (arc e) (Set.Icc 0 1) ∧ Set.InjOn (arc e) (Set.Icc 0 1) ∧
        arc e 0 = pos (G.ends e).1 ∧ arc e 1 = pos (G.ends e).2) ∧
      (∀ e v, pos v ∉ arc e '' Set.Ioo 0 1) ∧
      ∀ e f, e ≠ f → Disjoint (arc e '' Set.Ioo 0 1) (arc f '' Set.Ioo 0 1)

/-- The square of the line graph. Two distinct edge labels conflict precisely
when they meet, or when an edge meets each of them. -/
def strongConflictGraph {n m : ℕ} (G : MultiGraph n m) : SimpleGraph (Fin m) :=
  let meet := fun e f : Fin m => ∃ v : Fin n, incident G e v ∧ incident G f v
  SimpleGraph.fromRel fun e f => meet e f ∨ ∃ g : Fin m, meet e g ∧ meet g f

/-- Maximum strong chromatic index among finite planar multigraphs of maximum
degree exactly d. Each conflict graph is finite, so its chromatic number is finite. -/
noncomputable def planarStrongIndex (d : ℕ) : ℕ :=
  sSup {a : ℕ | ∃ (n m : ℕ) (G : MultiGraph n m),
    planar G ∧ maximumDegree G = d ∧ (strongConflictGraph G).chromaticNumber.toNat = a}

/-- At distance two, Proposition 1.1 gives the tree extremum 2d−1 for d ≥ 3.
The conjectured extremal ratio is taken as d tends to infinity. -/
theorem main :
    Filter.limsup (fun d : ℕ => (planarStrongIndex d : ℝ) / (2 * (d : ℝ) - 1))
      Filter.atTop = (9 : ℝ) / 4 := by
  sorry

end OMA.S_arxiv_1805_02156

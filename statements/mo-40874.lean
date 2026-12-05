import Mathlib

/-!
# Maximum number of vertex-disjoint cycles surrounding a distinguished face

Source: https://mathoverflow.net/questions/40874
Credit: @RGerhardt-Pressmind

The drawing gives the point set of each drawn edge; crossings need not be graph vertices.
Its geometric inside consists of the bounded components of the complement. The
boundary of the distinguished face is specified by its defining cycle. Drawing
validity is unnecessary for the finite packing lemma. For polygonal input the family
of surrounding cycles is computable by an arrangement of segments.
-/

namespace OMA.S_mo_40874

abbrev Plane := ℝ × ℝ

def inside (trace : Set Plane) : Set Plane :=
  {z | z ∉ trace ∧ Bornology.IsBounded (connectedComponentIn traceᶜ z)}

def drawingTrace {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (edgeCurve : Sym2 (Fin n) → Set Plane) (w : G.Walk x y) : Set Plane :=
  {z | ∃ e ∈ w.edges, z ∈ edgeCurve e}

def surroundingSupport {n : ℕ} (G : SimpleGraph (Fin n))
    (edgeCurve : Sym2 (Fin n) → Set Plane) (boundary : Set Plane) (s : Finset (Fin n)) :
    Prop :=
  ∃ (v : Fin n) (w : G.Walk v v), w.IsCycle ∧ w.support.toFinset = s ∧
    Disjoint (drawingTrace edgeCurve w) boundary ∧
    inside boundary ⊆ inside (drawingTrace edgeCurve w) ∧
    inside boundary ≠ inside (drawingTrace edgeCurve w)

noncomputable def candidates {n : ℕ} (G : SimpleGraph (Fin n))
    (edgeCurve : Sym2 (Fin n) → Set Plane) (boundary : Set Plane) :
    List (Finset (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter
    (surroundingSupport G edgeCurve boundary)).toList

/-- Include/exclude recursion, keeping the vertices still available. -/
def pack {n : ℕ} : List (Finset (Fin n)) → Finset (Fin n) → ℕ
  | [], _ => 0
  | s :: rest, available =>
      if s ⊆ available then
        max (pack rest available) (pack rest (available \ s) + 1)
      else pack rest available

def legal {n : ℕ} (available : Finset (Fin n)) (cs : List (Finset (Fin n))) : Prop :=
  (∀ s ∈ cs, s ⊆ available) ∧ cs.Pairwise Disjoint

/-- The output is attainable and dominates every mutually vertex-disjoint packing.
One support may represent several surrounding cycles, which cannot occur together. -/
theorem main : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (edgeCurve : Sym2 (Fin n) → Set Plane)
    {v : Fin n} (target : G.Walk v v), target.IsCycle →
    let pool := candidates G edgeCurve (drawingTrace edgeCurve target)
    let k := pack pool Finset.univ
    (∃ cs, cs.Sublist pool ∧ legal Finset.univ cs ∧ cs.length = k) ∧
    ∀ cs, cs.Sublist pool → legal Finset.univ cs → cs.length ≤ k := by
  sorry

end OMA.S_mo_40874

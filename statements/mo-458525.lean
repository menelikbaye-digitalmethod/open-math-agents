import Mathlib

/-!
# Catalan injections into unlabelled polyhedral graphs

The MathOverflow question asks for injections in three families. A Dyck word
is the Catalan object. A return is a visit to height zero after the initial
vertex, including the final vertex. Graphs are finite, simple and unlabelled.
An injection is represented by choosing one graph on a labelled vertex set
for each path, with isomorphic outputs only for equal paths.

Source https://mathoverflow.net/questions/458525
Return statistic https://www.findstat.org/StatisticsDatabase/St000011/
Credit: @betaww
-/

namespace OMA.S_mo_458525

/-- Positive prefix lengths at which the numbers of up and down steps agree. -/
def returnCount (p : DyckWord) : ℕ :=
  ((Finset.Icc 1 p.toList.length).filter fun i =>
    (p.toList.take i).count DyckStep.U = (p.toList.take i).count DyckStep.D).card

/-- The finite vertex-connectivity convention, including the order condition. -/
def ThreeConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  3 < n ∧ ∀ S : Finset (Fin n), S.card < 3 → (G.induce (S : Set (Fin n))ᶜ).Connected

/-- A proper straight-line drawing. Fáry's theorem gives this
characterization of planarity for finite simple graphs. -/
def HasPlaneDrawing {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n ↪ EuclideanSpace ℝ (Fin 2),
    (∀ a b v, G.Adj a b → p v ∉ openSegment ℝ (p a) (p b)) ∧
    ∀ a b c d, G.Adj a b → G.Adj c d →
      ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d))

/-- An injection into isomorphism classes of the specified graphs. -/
def HasGraphInjection (D : Type) (n : ℕ) (edgeTest : ℕ → Prop) : Prop :=
  ∃ f : D → SimpleGraph (Fin n),
    (∀ p, ThreeConnected (f p) ∧ HasPlaneDrawing (f p) ∧ edgeTest (f p).edgeSet.ncard) ∧
    ∀ p q, Nonempty ((f p) ≃g (f q)) → p = q

/-- The original injection, its refinement by returns and edges, and
the variation for triangulations, which have exactly three times the
number of vertices minus six edges. -/
theorem main :
    (∀ n : ℕ, 4 ≤ n →
      HasGraphInjection {p : DyckWord // p.semilength = n - 3} n (fun _ => True)) ∧
    (∀ n m : ℕ, 1 ≤ n →
      HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
        (n + 3) (fun e => e = 2*n + 3 + m)) ∧
    (∀ n : ℕ, 4 ≤ n →
      HasGraphInjection {p : DyckWord // p.semilength = n - 4}
        n (fun e => e = 3*n - 6)) := by
  sorry

end OMA.S_mo_458525

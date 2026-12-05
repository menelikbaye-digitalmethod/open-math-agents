import Mathlib

/-!
# The bipyramid-volume and Mahler-measure conjecture

Champanerkar, Kofman, and Lalín, *Mahler Measure and the Vol-Det Conjecture*,
arXiv:1805.05490v2, Conjecture 1.

We use the combinatorial cellular map of the Tait graph on the oriented torus.
A dart is an edge with one of its two orientations. Cycles of the face
successor give the face boundaries. Following reversal by the face successor
gives the cycles around the vertices. These two cycle conditions and Euler
characteristic zero describe a cellular torus map. The integer translations
describe its connected periodic lift: they sum to zero around faces and give
the two periods of the torus. Distinct endpoints and side faces in this lift
give the four distinct regions required at each crossing of the medial diagram.

The overlaid bipartite graph has black vertices given by the Tait vertices and
faces, and white vertices given by the Tait edges. Orienting each edge gives
the two signs in the corresponding vertex column. The face signs come from
the oriented boundary. Around each quadrilateral of the overlay the product of
these signs is negative, giving the determinant of the dimer model.
-/

namespace OMA.S_arxiv_1805_05490

open MeasureTheory Set
open scoped BigOperators

abbrev Period := ℤ × ℤ
abbrev Dart (E : Type) := E × Bool

def flip {E : Type} (d : Dart E) : Dart E := (d.1, !d.2)

structure PeriodicMap (V E F : Type) where
  vertex : Dart E → V
  face : Dart E → F
  next : Dart E → Dart E
  displacement : E → Period
  facePosition : Dart E → Period

def PeriodicMap.step {V E F : Type} (G : PeriodicMap V E F) (d : Dart E) : Period :=
  if d.2 then -G.displacement d.1 else G.displacement d.1

def PeriodicMap.liftEdge {V E F : Type} (G : PeriodicMap V E F) :
    (V × Period) → (V × Period) → Prop :=
  fun a b => ∃ (d : Dart E) (p : Period),
    a = (G.vertex d, p) ∧ b = (G.vertex (flip d), p + G.step d)

def PeriodicMap.Valid {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
    (G : PeriodicMap V E F) : Prop :=
  Function.Surjective G.vertex ∧ Function.Surjective G.face ∧
  Function.Bijective G.next ∧
  (∀ d, G.vertex (G.next d) = G.vertex (flip d) ∧
    G.face (G.next d) = G.face d ∧
    G.facePosition (G.next d) = G.facePosition d + G.step d) ∧
  (∀ d e, G.face d = G.face e → ∃ k : ℕ, G.next^[k] d = e) ∧
  (∀ d e, G.vertex d = G.vertex e → ∃ k : ℕ, (G.next ∘ flip)^[k] d = e) ∧
  Fintype.card V + Fintype.card F = Fintype.card E ∧
  (∀ a b, Relation.ReflTransGen G.liftEdge a b) ∧
  (∀ e, (G.vertex (e, false), (0 : Period)) ≠
      (G.vertex (e, true), G.displacement e) ∧
    (G.face (e, false), -G.facePosition (e, false)) ≠
      (G.face (e, true), G.displacement e - G.facePosition (e, true)))

noncomputable def phase (x : ℝ × ℝ) (a : Period) : ℂ :=
  Complex.exp ((2 * Real.pi * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2) : ℝ) * Complex.I)

noncomputable def PeriodicMap.overlay {V E F : Type} (G : PeriodicMap V E F) (x : ℝ × ℝ)
    (r : V ⊕ F) (e : E) : ℂ := by
  classical
  exact match r with
  | .inl v => (if G.vertex (e, false) = v then 1 else 0) -
      (if G.vertex (e, true) = v then phase x (-G.displacement e) else 0)
  | .inr f => (if G.face (e, false) = f then phase x (G.facePosition (e, false)) else 0) -
      (if G.face (e, true) = f then
        phase x (G.facePosition (e, true) - G.displacement e) else 0)

noncomputable def PeriodicMap.dimerMeasure {V E F : Type} [Fintype E] [DecidableEq E]
    (G : PeriodicMap V E F) (row : E ≃ V ⊕ F) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
    Real.log ‖(Matrix.of fun (i j : E) => G.overlay x (row i) j).det‖

noncomputable def lobachevsky (t : ℝ) : ℝ := -Real.log |2 * Real.sin t|

noncomputable def bipyramid (k : ℕ) : ℝ :=
  k * ((∫ t in (0 : ℝ)..(2 * Real.pi / k), lobachevsky t) +
    2 * ∫ t in (0 : ℝ)..(Real.pi * ((k : ℝ) - 2) / (2 * k)), lobachevsky t)

noncomputable def PeriodicMap.totalVolume {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
    (G : PeriodicMap V E F) : ℝ := by
  classical
  exact (∑ v, bipyramid ((Finset.univ.filter fun d => G.vertex d = v).card)) +
    ∑ f, bipyramid ((Finset.univ.filter fun d => G.face d = f).card)

theorem main : ∀ (V E F : Type) [Fintype V] [Fintype E] [Fintype F] [DecidableEq E],
    ∀ (G : PeriodicMap V E F) (row : E ≃ V ⊕ F), G.Valid →
      G.totalVolume ≤ 2 * Real.pi * G.dimerMeasure row := by sorry

end OMA.S_arxiv_1805_05490

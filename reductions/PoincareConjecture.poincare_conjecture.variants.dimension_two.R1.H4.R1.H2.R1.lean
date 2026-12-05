import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R1
import Mathlib

/-!
Reduction of step PoincareConjecture.poincare_conjecture.variants.dimension_two.R1.H4.R1.H2:
a closed connected surface M containing a closed bouquet K of k > 0 circles with complement
homeomorphic to the plane has π₁(M, p) ≅ ⟨Fin k | w⟩ for a word w of length 2k.

Both hypotheses are stated through the closed unit disc D in ℂ and the edge-pairing relation of a
word w : List (Fin k × Bool) of length n: the boundary circle is cut into n arcs, arc i runs from
exp(2πi·i/n) to exp(2πi·(i+1)/n) and carries the letter w[i]; two arcs with the same generator are
glued pointwise, the same way round when their signs agree and reversed otherwise.

* H1 (polygon model). Every such M is the quotient of D by the edge-pairing relation of some word w
  of length 2k in which every generator occurs, with all polygon vertices sent to one point.
  Source: the cut-and-paste classification of compact surfaces (Radó's triangulation theorem and the
  Schoenflies theorem): E. E. Moise, Geometric Topology in Dimensions 2 and 3 (Springer GTM 47, 1977),
  Sections 8-10 and 22; D. B. A. Epstein, Curves on 2-manifolds and isotopies, Acta Math. 115 (1966);
  W. S. Massey, A Basic Course in Algebraic Topology, Chapter 1, Theorem 5.1 (polygon models).
  Cutting M along the one-vertex graph K opens the disc Kᶜ into a 2k-gon whose edges are paired.
* H2 (π₁ of a one-vertex 2-complex). For any space Y that is the quotient of D by the edge-pairing
  relation of a word w in which every generator occurs and all vertices are identified,
  π₁(Y, image of 1) ≅ ⟨Fin k | w⟩. Source: A. Hatcher, Algebraic Topology (2002), Proposition 1.26
  and Corollary 1.28 (attaching a 2-cell to a wedge of k circles along w), by van Kampen.
  H2 is about arbitrary words and spaces and does not mention surfaces.

main proves the step: H1 gives w and the quotient map q : D → M, and H2 applied to Y = M gives the
presentation at the base point p = q 1.

Reduction guard: H1 is a cited theorem of 2-dimensional topology (it says nothing about π₁); H2 is a
cited theorem of algebraic topology for all one-vertex polygon complexes (strictly more general
spaces than surfaces, no tameness input). Neither is the step restricted to hard cases. Tested
ranges: none (no finite parameter); H2 was checked by hand on w = a b a⁻¹ b⁻¹ (torus), w = a a
(projective plane) and w = a b a b⁻¹ (Klein bottle).
-/

-- Reduction PoincareConjecture.poincare_conjecture.variants.dimension_two.R1.H4.R1.H2.R1
-- Plan by an earlier leg (TR19 notes on branch
-- oma/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.H1.R1.H2-research).

open Set
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R1_H2_R1

/-- Polygon model of a closed surface with a one-vertex cut graph of k edges. -/
def H1 : Prop := ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [CompactSpace M] [ConnectedSpace M]
    (k : ℕ) (K : Set M), 0 < k → IsClosed K → Nonempty (K ≃ₜ OnePoint (Fin k × ℝ)) →
    Nonempty (↥(Kᶜ) ≃ₜ EuclideanSpace ℝ (Fin 2)) →
    ∃ w : List (Fin k × Bool), w.length = 2 * k ∧ (∀ g : Fin k, ∃ e ∈ w, e.1 = g) ∧
      ∃ q : ↥(Metric.closedBall (0 : ℂ) 1) → M, Continuous q ∧ Topology.IsQuotientMap q ∧
        (∀ x y, q x = q y ↔ Relation.EqvGen (fun x y : ↥(Metric.closedBall (0 : ℂ) 1) => x = y ∨
          ∃ (i j : ℕ) (hi : i < w.length) (hj : j < w.length) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
            (w.get ⟨i, hi⟩).1 = (w.get ⟨j, hj⟩).1 ∧
            (x : ℂ) = Complex.exp ((2 * Real.pi * (((i : ℝ) + t) / w.length) : ℝ) * Complex.I) ∧
            (y : ℂ) = Complex.exp ((2 * Real.pi * (((j : ℝ) +
              (if (w.get ⟨i, hi⟩).2 = (w.get ⟨j, hj⟩).2 then t else 1 - t)) / w.length) : ℝ) *
                Complex.I)) x y) ∧
        (∀ (i : ℕ) (x y : ↥(Metric.closedBall (0 : ℂ) 1)), i ≤ w.length →
          (x : ℂ) = Complex.exp ((2 * Real.pi * ((i : ℝ) / w.length) : ℝ) * Complex.I) →
          (y : ℂ) = 1 → q x = q y)

/-- Hatcher 1.26: π₁ of the one-vertex complex obtained from the disc by the pairing of a word. -/
def H2 : Prop := ∀ (Y : Type) [TopologicalSpace Y] (k : ℕ) (w : List (Fin k × Bool)),
    0 < k → (∀ g : Fin k, ∃ e ∈ w, e.1 = g) →
    ∀ q : ↥(Metric.closedBall (0 : ℂ) 1) → Y, Continuous q → Topology.IsQuotientMap q →
      (∀ x y, q x = q y ↔ Relation.EqvGen (fun x y : ↥(Metric.closedBall (0 : ℂ) 1) => x = y ∨
          ∃ (i j : ℕ) (hi : i < w.length) (hj : j < w.length) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
            (w.get ⟨i, hi⟩).1 = (w.get ⟨j, hj⟩).1 ∧
            (x : ℂ) = Complex.exp ((2 * Real.pi * (((i : ℝ) + t) / w.length) : ℝ) * Complex.I) ∧
            (y : ℂ) = Complex.exp ((2 * Real.pi * (((j : ℝ) +
              (if (w.get ⟨i, hi⟩).2 = (w.get ⟨j, hj⟩).2 then t else 1 - t)) / w.length) : ℝ) *
                Complex.I)) x y) →
      (∀ (i : ℕ) (x y : ↥(Metric.closedBall (0 : ℂ) 1)), i ≤ w.length →
          (x : ℂ) = Complex.exp ((2 * Real.pi * ((i : ℝ) / w.length) : ℝ) * Complex.I) →
          (y : ℂ) = 1 → q x = q y) →
      ∀ x₀ : ↥(Metric.closedBall (0 : ℂ) 1), (x₀ : ℂ) = 1 →
        Nonempty (FundamentalGroup Y (q x₀) ≃*
          PresentedGroup ({FreeGroup.mk w} : Set (FreeGroup (Fin k))))

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R1.H2 := by
  intro h1 h2 M _ _ _ _ _ k K hk hK hKh hKc
  obtain ⟨w, hlen, hgen, q, hqc, hqq, hiff, hvert⟩ := h1 M k K hk hK hKh hKc
  let x₀ : ↥(Metric.closedBall (0 : ℂ) 1) := ⟨1, by simp⟩
  exact ⟨q x₀, w, hlen, h2 M k w hk hgen q hqc hqq hiff hvert x₀ rfl⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R1_H2_R1

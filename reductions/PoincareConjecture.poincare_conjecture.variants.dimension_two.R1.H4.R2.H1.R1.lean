import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2

/-!
# A closed simply connected surface carries a complex structure

The step asks for a holomorphic atlas on a closed simply connected topological
surface. Split it along the classical route: first smooth the surface, then put
isothermal coordinates on the smooth surface.

* H1: every topological surface admits a smooth structure compatible with its
  topology. T. Rado, Ueber den Begriff der Riemannschen Flaeche, Acta Sci. Math.
  (Szeged) 2 (1925), 101-121, triangulates every surface; a triangulated surface
  is then smoothed (see e.g. J. Munkres, Elementary Differential Topology, 1966).
  A direct modern proof: A. Hatcher, The Kirby torus trick for surfaces,
  arXiv:1312.3518 (2013), Theorem A (number from memory). Only the compact
  case is used here.
* H2: a smooth simply connected closed surface admits a holomorphic atlas.
  Simple connectivity makes it orientable (the orientation double cover is
  trivial; e.g. Lee, Introduction to Smooth Manifolds, 2nd ed., Cor. 15.41,
  number from memory). Choose a Riemannian metric; isothermal coordinates exist
  locally (Korn 1914, Lichtenstein 1916; S.-S. Chern, An elementary proof of the
  existence of isothermal parameters on a surface, Proc. AMS 6 (1955), 771-782),
  and oriented isothermal charts have holomorphic transition maps.

The proof of the step forgets the given topological atlas, installs the smooth
atlas from H1 on the same topology, and applies H2 to it.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1

open scoped Manifold ContDiff

/-- Rado and smoothing: a closed topological surface admits a smooth atlas. -/
def H1 : Prop := ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [CompactSpace M],
    ∃ atlas : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M, letI := atlas;
      IsManifold (𝓡 2) ∞ M

/-- Isothermal coordinates: a smooth closed simply connected surface admits a
holomorphic atlas. -/
def H2 : Prop := ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    [SimplyConnectedSpace M] [CompactSpace M],
    ∃ atlas : ChartedSpace ℂ M, letI := atlas; IsManifold 𝓘(ℂ) ω M

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2.H1 := by
  intro smoothing isothermal M _ _ _ _ _
  obtain ⟨smoothCharts, smooth⟩ := smoothing M
  let _ := smoothCharts
  exact isothermal M

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R2_H1_R1

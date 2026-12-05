import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1

/-!
# A punctured homotopy sphere is contractible: reduction to two textbook theorems

Target: for n at least 5, a compact Hausdorff n-manifold M homotopy equivalent to the n-sphere
has a point p whose complement is contractible. This is the standard first step of the
high-dimensional Poincare conjecture (Newman, The engulfing theorem for topological manifolds,
Ann. of Math. 84 (1966); Stallings, Zeeman, Smale): the punctured manifold is an open
contractible manifold.

The classical proof has two parts, kept as the two hypotheses. Theorem numbers are those of
A. Hatcher, Algebraic Topology, Cambridge University Press 2002,
https://pi.math.cornell.edu/~hatcher/AT/AT.pdf .

* `H1` (algebraic topology of the puncture). For every point p, the complement of p is simply
  connected and has vanishing integral singular homology in all positive degrees.
  Fundamental group: van Kampen, Hatcher Theorem 1.20, applied to the cover of M by the
  complement of p and a chart ball around p, whose intersection is a punctured ball, simply
  connected because n is at least 3; M is simply connected as it is homotopy equivalent to a
  sphere of dimension at least 2. Homology: M is orientable (Hatcher Proposition 3.25), so
  H_n(M) -> H_n(M, M - p) is an isomorphism (Hatcher Theorem 3.26 with Lemma 3.27); the long
  exact sequence of the pair and H_k(M) = H_k(S^n) give H_k(M - p) = 0 for 0 < k < n, and a
  connected noncompact n-manifold has H_k = 0 for k at least n (Hatcher Proposition 3.29).

* `H2` (Whitehead theorem for open manifolds). An open subset of a compact Hausdorff manifold
  that is simply connected with vanishing positive-degree integral homology is contractible.
  Such a subset is a separable metrizable manifold, so it has the homotopy type of a CW complex
  (J. Milnor, On spaces having the homotopy type of a CW-complex, Trans. Amer. Math. Soc. 90
  (1959), Corollary 1), and a simply connected CW complex with trivial reduced homology is
  contractible (Hurewicz and Whitehead, Hatcher Theorem 4.5 and Corollary 4.33).
  Compactness of the ambient manifold is needed: the long line is simply connected and acyclic
  but not contractible.

Neither hypothesis mentions the homeomorphism type of M; `H2` does not mention spheres at all,
and `H1` asks only for the two algebraic invariants, which are computed by exact sequences.
`main` picks a point of M (the image of a point of the sphere) and combines them.
No numerical ranges are involved. Parent reduction R3.H1.R1 is by the author credited there.
-/

open CategoryTheory Limits AlgebraicTopology Set Metric Topology
open scoped ContinuousMap

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1

/-- The puncture of a compact homotopy sphere is simply connected and acyclic
(van Kampen, Hatcher 1.20; orientation and local homology, Hatcher 3.25, 3.26, 3.29). -/
def H1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ∀ p : M,
    SimplyConnectedSpace ↥(({p} : Set M)ᶜ) ∧ ∀ k : ℕ, 0 < k →
      IsZero (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of ↥(({p} : Set M)ᶜ)))

/-- A simply connected acyclic open subset of a compact manifold is contractible
(Milnor 1959, Corollary 1; Whitehead, Hatcher 4.5 and 4.33). -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (U : Set M), IsOpen U →
    SimplyConnectedSpace ↥U →
    (∀ k : ℕ, 0 < k →
      IsZero (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of ↥U))) →
    ContractibleSpace ↥U

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1.H2 := by
  intro h1 h2 n hn M _ _ _ _ e
  have hs : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∈
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by simp
  let p : M := e.invFun ⟨_, hs⟩
  obtain ⟨hsc, hz⟩ := h1 n hn M e p
  exact ⟨p, h2 n M _ isOpen_compl_singleton hsc hz⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1

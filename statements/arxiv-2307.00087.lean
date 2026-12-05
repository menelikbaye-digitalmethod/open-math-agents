import Mathlib

/-!
# A cylinder of periodic solutions for the generalized Chazy equation

Source: Llibre, Novaes, Valls, arXiv:2307.00087v1, Conjecture 1.
https://arxiv.org/html/2307.00087
Credit: @matteson

The equation is the scalar equation (3), with k=q+1. Solving it for x'''
gives two negative terms. The plus sign on the last term of the displayed
system (4) is inconsistent with (3), the stated first integral (5), and the
reduced systems; we use the original equation (3).

A topological cylinder is an embedded product of a circle and (0,infinity).
Each circle is parametrized by physical time with its own positive period.
Injectivity of the embedding excludes constant orbits and repeated leaves.
Solutions are integral trajectories, including for q=1, where the vector
field is discontinuous across x=0. Division at x=0 is assigned the value
zero; an integral equation does not prescribe a derivative at crossing
instants. We require local integrability explicitly, avoiding any default
value of a nonintegrable Bochner integral.
-/

namespace OMA.S_arxiv_2307_00087

abbrev Phase := Fin 3 → ℝ
abbrev Circle := AddCircle (1 : ℝ)
abbrev Radius := Set.Ioi (0 : ℝ)

noncomputable def field (q : ℕ) (p : Phase) : Phase :=
  ![p 1, p 2, -|p 0| ^ q * p 2 - (q + 1 : ℝ) * (|p 0| ^ q / p 0) * (p 1) ^ 2]

noncomputable def leaf
    (c : Circle × Radius → Phase) (T : Radius → ℝ) (r : Radius) (t : ℝ) : Phase :=
  c (((t / T r : ℝ) : Circle), r)

def IsTrajectory (q : ℕ) (u : ℝ → Phase) : Prop :=
  Continuous u ∧
    (∀ a b : ℝ, IntervalIntegrable (fun s => field q (u s)) MeasureTheory.volume a b) ∧
    (∀ a b : ℝ, u b = u a + ∫ s in a..b, field q (u s))

theorem main :
    ∀ q : ℕ, 0 < q →
      ∃ (c : Circle × Radius → Phase) (T : Radius → ℝ),
        Topology.IsEmbedding c ∧
          ∀ r : Radius, 0 < T r ∧ IsTrajectory q (leaf c T r) := by
  sorry

end OMA.S_arxiv_2307_00087

import Mathlib
/-!
# Can a polytope with vertex-transitive edge graph or face lattice be made vertex-transitive?
Source: https://mathoverflow.net/questions/359409
Credit: @Aryan-Poonacha
M. Winter asks: If $G_P$ is vertex-transitive, is then $\mathcal F_P$ also vertex-transitive?
The question had no accepted answer on 2026-11-29. Richard Stanley's comments of
2020-05-05 give the negative answer and the neighborly-polytope argument.
Only the Lean formalization here is this submission's own. The other two
questions concern vertex-transitive geometric realizations of the graph or face
lattice and are omitted.

Each polytope is the convex hull of its distinct, affinely spanning vertices.
Supporting functionals describe its faces by their vertex sets. This includes
the empty and full faces. The edges are precisely the two-element faces.
-/
namespace OMA.S_mo_359409

def vertexFaces {d n : ℕ} (v : Fin n → Fin d → ℝ) : Set (Set (Fin n)) :=
  {s | ∃ (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
    (∀ i, L (v i) ≤ c) ∧ s = {i | L (v i) = c}}

theorem main :
    ∀ (d n : ℕ) (v : Fin n → Fin d → ℝ),
      Function.Injective v → affineSpan ℝ (Set.range v) = ⊤ →
      ∀ (hv : ∀ i : Fin n, ({i} : Set (Fin n)) ∈ vertexFaces v),
        (∀ i j : Fin n, ∃ e : Equiv.Perm (Fin n), e i = j ∧
          ∀ a b : Fin n, a ≠ b →
            (({a, b} : Set (Fin n)) ∈ vertexFaces v ↔
             ({e a, e b} : Set (Fin n)) ∈ vertexFaces v)) →
        ∀ i j : Fin n, ∃ e : ↥(vertexFaces v) ≃o ↥(vertexFaces v),
          (e ⟨{i}, hv i⟩).val = ({j} : Set (Fin n)) := by
  sorry

end OMA.S_mo_359409

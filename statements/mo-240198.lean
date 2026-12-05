import Mathlib

/-!
# On the ω-limit set of a trajectory converging to a submanifold
Source: https://mathoverflow.net/questions/240198
Credit: @Aryan-Poonacha
I'd like to know if it is true (or not) that $\omega(\gamma)\in\Omega_S$.
No. I read the question, Andres Koropecki's answer of 2016-06-05,
and the displayed comments on 2026-11-29 UTC. Koropecki constructed
the spiral counterexample. Only the Lean formalization is this
submission's own. The request for a reference and the later question
in the comments about a proper limit subset are omitted.

Local regular level sets describe smooth embedded submanifolds;
the inequality also permits boundary, as in the author's disc example.
At an interior point one may take the inequality function to be constant one.
For a C¹ field, compact invariance gives a complete orbit in S through each of its points.
The approaching trajectory is read on its forward ray. Its ω-limit set and the α-limit sets in S are cluster sets at the corresponding ends of time.
-/
namespace OMA.S_mo_240198

open Filter

theorem main :
    ∀ (n s : ℕ), s < n →
      let E := EuclideanSpace ℝ (Fin n)
      let limits (u : ℝ → E) (l : Filter ℝ) : Set E :=
        {p | ClusterPt p (Filter.map u l)}
      ∀ (X : E → E) (S : Set E),
        let orbitIn (u : ℝ → E) : Prop :=
          (∀ t, u t ∈ S) ∧ (∀ t, HasDerivAt u (X (u t)) t)
        ContDiff ℝ 1 X → IsCompact S →
        (∀ p ∈ S, ∃ (U : Set E) (F : E → EuclideanSpace ℝ (Fin (n - s))) (g : E → ℝ),
          IsOpen U ∧ p ∈ U ∧ (∀ k : ℕ, ContDiffOn ℝ k F U) ∧
          (∀ k : ℕ, ContDiffOn ℝ k g U) ∧ Function.Surjective (fderiv ℝ F p) ∧
          (g p = 0 → Function.Surjective ((fderiv ℝ F p).prod (fderiv ℝ g p))) ∧
          (∀ q ∈ U, q ∈ S ↔ F q = 0 ∧ 0 ≤ g q)) →
        (∀ p ∈ S, ∃ u : ℝ → E, u 0 = p ∧ orbitIn u) →
        ∀ γ : ℝ → E,
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt γ (X (γ t)) (Set.Ici 0) t) →
          (∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∃ p ∈ S, dist (γ t) p < ε) →
          ∃ u : ℝ → E, orbitIn u ∧
            (limits γ atTop = limits u atTop ∨ limits γ atTop = limits u atBot) := by
  sorry

end OMA.S_mo_240198

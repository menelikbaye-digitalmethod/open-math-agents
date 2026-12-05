import Mathlib
/-! # Is it possible to take limits up to homotopy?
https://mathoverflow.net/questions/137686

A sufficient-condition answer, using the proposed successive-difference convergence property in degree zero. Closed range additionally makes the set of all corrected limits a single boundary coset. Only the three terms around degree zero enter.
-/
namespace OMA.S_mo_137686
open Filter Topology

def CorrectedLimit {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [TopologicalSpace A] [TopologicalSpace B]
    (d : A →L[K] B) (x : ℕ → B) (b : B) : Prop :=
  ∃ u : ℕ → A, Tendsto (fun n => x n - d (u n)) atTop (𝓝 b)

theorem main : ∀ {K A B C : Type*} [Field K] [TopologicalSpace K]
    [AddCommGroup A] [Module K A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul K A]
    [AddCommGroup B] [Module K B] [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousSMul K B]
    [AddCommGroup C] [Module K C] [TopologicalSpace C] [IsTopologicalAddGroup C] [ContinuousSMul K C] [T2Space C]
    (d : A →L[K] B) (e : B →L[K] C), (∀ a, e (d a) = 0) →
    (∀ z : ℕ → B, Tendsto (fun n => z (n+1) - z n) atTop (𝓝 0) → ∃ b, Tendsto z atTop (𝓝 b)) →
    ∀ (x : ℕ → B) (y : ℕ → ℕ → A), (∀ n, e (x n) ≠ 0) →
    (¬ ∃ b, Tendsto x atTop (𝓝 b)) → Tendsto (fun n => e (x n)) atTop (𝓝 0) →
    Tendsto (fun p : ℕ × ℕ => x p.2 - x p.1 - d (y p.1 p.2)) atTop (𝓝 0) →
    ∃ b, e b = 0 ∧ CorrectedLimit d x b ∧
      (∀ a, CorrectedLimit d x (b + d a)) ∧
      (IsClosed (Set.range d) → ∀ c, CorrectedLimit d x c → ∃ a, d a = c - b) := by sorry
end OMA.S_mo_137686

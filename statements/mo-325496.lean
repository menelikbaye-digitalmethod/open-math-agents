import Mathlib

/-!
# An exchangeable Skorokhod representation for arrays

Source: https://mathoverflow.net/questions/325496

We express the coupling as one probability measure on the sequence
of arrays and its proposed limit. Each array paired with the limit
must be jointly exchangeable under the same permutation of vertices.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_325496

open Filter MeasureTheory
open scoped Topology

/-- The unordered `k`-element subsets indexing the array. -/
abbrev Edge (k : ℕ) := {e : Finset ℕ // e.card = k}

/-- Relabel the vertices of an edge by a permutation. -/
def relabel {k : ℕ} (σ : Equiv.Perm ℕ) (e : Edge k) : Edge k :=
  ⟨e.val.map σ.toEmbedding, by simpa using e.property⟩

/-- Invariance in law under every common permutation of the vertices. -/
def Exchangeable {k : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (Edge k → S)) : Prop :=
  ∀ σ : Equiv.Perm ℕ, Measure.map (fun x e => x (relabel σ e)) μ = μ

/-- Weak convergence of each finite coordinate projection. -/
def FiniteDimensionalConvergence {k : ℕ} (μ : ℕ → Measure (Edge k → ℝ))
    (ν : Measure (Edge k → ℝ)) : Prop :=
  ∀ (F : Finset (Edge k)) (f : BoundedContinuousFunction (F → ℝ) ℝ),
    Tendsto (fun n => ∫ x, f (fun e : F => x e) ∂μ n) atTop
      (𝓝 (∫ x, f (fun e : F => x e) ∂ν))

/-- The coupled pairs are exchangeable and converge almost surely in every coordinate. -/
theorem main :
    ∀ (k : ℕ) (_hk : 0 < k) (μ : ℕ → Measure (Edge k → ℝ))
      (ν : Measure (Edge k → ℝ)),
      (∀ n, IsProbabilityMeasure (μ n) ∧ Exchangeable (μ n)) →
      IsProbabilityMeasure ν → Exchangeable ν → FiniteDimensionalConvergence μ ν →
      ∃ ρ : Measure ((ℕ → Edge k → ℝ) × (Edge k → ℝ)),
        IsProbabilityMeasure ρ ∧ Measure.map Prod.snd ρ = ν ∧
        (∀ n, Measure.map (fun w => w.1 n) ρ = μ n ∧
          Exchangeable (Measure.map (fun w e => (w.1 n e, w.2 e)) ρ)) ∧
        ∀ᵐ w ∂ρ, ∀ e, Tendsto (fun n => w.1 n e) atTop (𝓝 (w.2 e)) := by
  sorry

end OMA.S_mo_325496

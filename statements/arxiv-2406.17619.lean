import Mathlib

/-!
# Conditional edge laws in the finite Pólya model

Chunyin Siu, *The Topological Behavior of Preferential Attachment Graphs*,
Lemma 5.3 for the finite Pólya model (Definition 5.1).
https://arxiv.org/abs/2406.17619

Fix the realized stick-breaking weights ψ. The conditional laws of the samples
are independent uniform measures on the intervals [0, S_(t-1)). The edge
endpoints determined by the intervals [S_(v-1), S_v) are also independent,
and the mass of each earlier vertex v is ψ_v S_v / S_(t-1).
-/

namespace OMA.S_arxiv_2406_17619

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def tailMass (ψ : ℕ → ℝ) (T v : ℕ) : ℝ :=
  ∏ i ∈ Finset.Ioc v T, (1 - ψ i)

abbrev Edge (T m : ℕ) := {t : ℕ // 2 ≤ t ∧ t ≤ T} × Fin m

noncomputable def endpoint (S : ℕ → ℝ) (x : ℝ) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, x ∈ Ico (S i) (S (i + 1)) then Nat.find h + 1 else 0

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T m : ℕ) (_ : 2 ≤ T) (_ : 0 < m)
    (ψ : ℕ → ℝ) (_ : ψ 1 = 1) (_ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1)
    (U : Edge T m → Ω → ℝ)
    (_ : ∀ e, Measurable (U e))
    (_ : iIndepFun (β := fun _ : Edge T m => ℝ) U P)
    (_ : ∀ e, P.map (U e) = cond volume (Ico 0 (tailMass ψ T (e.1.val - 1)))),
    iIndepFun (β := fun _ : Edge T m => ℕ) (fun e => endpoint (tailMass ψ T) ∘ U e) P ∧
      ∀ (e : Edge T m) (v : ℕ), 0 < v → v < e.1.val →
        P ((endpoint (tailMass ψ T) ∘ U e) ⁻¹' {v}) =
          ENNReal.ofReal (ψ v * tailMass ψ T v / tailMass ψ T (e.1.val - 1)) := by
  sorry

end OMA.S_arxiv_2406_17619

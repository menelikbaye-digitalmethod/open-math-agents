import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1
import Mathlib

/-! Finite critical values leave a regular interval. A local density for the
oriented primitive then gives smoothness at every level in that interval. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1

open Arxiv.«2607.27197» Filter MeasureTheory Set
open scoped BigOperators Topology Interval ContDiff

/-- Finiteness suffices here, with no quantitative dependence on the number of sites. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    (equilibria q a).Finite

/-- On a neighborhood of a nonzero regular level, the slab integral is
an interval primitive of a twice continuously differentiable density. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
      let u := potential q a x
      let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
      if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
    ∀ t : ℝ, t ≠ 0 → t ∉ potential q a '' equilibria q a →
      ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∀ᶠ s in 𝓝 t, I s = I t + ∫ z in t..s, f z

/-- Integrating a C² density in the level variable yields a C³ primitive. -/
theorem primitive_contDiff_three (f : ℝ → ℝ) (a : ℝ)
    (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 3 (fun t => ∫ s in a..t, f s) := by
  have hdiff : Differentiable ℝ (fun t => ∫ s in a..t, f s) := by
    intro t
    exact (hf.continuous.integral_hasStrictDerivAt a t).hasDerivAt.differentiableAt
  have hderiv : deriv (fun t => ∫ s in a..t, f s) = f := by
    funext t
    exact hf.continuous.deriv_integral f a t
  have hthree : ContDiff ℝ (2 + 1) (fun t => ∫ s in a..t, f s) := by
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨hdiff, ?_, ?_⟩
    · simp
    · rw [hderiv]
      exact hf
  have hnum : (2 : ℕ∞ω) + 1 = 3 := by norm_num
  rw [hnum] at hthree
  exact hthree

theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1.H1 := by
  intro hfin hdens n hn q a ha hq htotal hmorse _
  let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
    let u := potential q a x
    let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
    if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
  change ∀ x ∈ equilibria q a, ∃ b : ℝ, potential q a x < b ∧
    ContDiffOn ℝ 3 I (Ioo (potential q a x) b)
  intro x hx
  let c := potential q a x
  let S := insert 0 (potential q a '' equilibria q a)
  have hS : S.Finite := ((hfin n hn q a ha hq htotal hmorse).image _).insert _
  have hc : c ∉ S \ {c} := fun h => h.2 rfl
  have hopen := (hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hopen
  refine ⟨c+r, by change c < c+r; linarith, ?_⟩
  intro t ht
  change c < t ∧ t < c+r at ht
  have htball : t ∈ Metric.ball c r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2]
  have hout : t ∉ S := fun h => hball htball ⟨h, ht.1.ne'⟩
  obtain ⟨f,hf,heq⟩ := hdens n hn q a ha hq htotal t
    (fun h => hout (Or.inl h)) (fun h => hout (Or.inr h))
  have hcd : ContDiff ℝ 3 (fun s => I t + ∫ z in t..s, f z) :=
    contDiff_const.add (primitive_contDiff_three f t hf)
  exact (hcd.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1

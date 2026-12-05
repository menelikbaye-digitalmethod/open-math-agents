import OMAReductions.R_Erdos1152_erdos_1152_R1

/-!
# Finite tests for divergence in Erdős problem 1152

A divided difference bounds the error on each finite test. If a sequence of
interpolants converged on a set of positive measure, Egorov’s theorem and
inner regularity would give uniform convergence on a compact subset of
positive measure, contradicting sufficiently late tests there.
-/

-- Credit: @saphitv

namespace OMA.R_Erdos1152_erdos_1152_R1_H2_R1

open Polynomial Filter MeasureTheory Finset
open scoped Topology Classical

/-- On a test set of size at least two more than the degree, the highest
divided difference annihilates the polynomial. Only points outside the
prescribed nodes can contribute to the error bound. -/
def H1 : Prop :=
  ∀ (s t : Finset ℝ), s ⊆ t → ∀ (f : ℝ → ℝ) (p : ℝ[X]),
    p.natDegree < t.card - 1 → (∀ x ∈ s, p.eval x = f x) →
    ∀ e : ℝ, (∀ x ∈ t \ s, |f x - p.eval x| ≤ e) →
      let w (x : ℝ) := (∏ y ∈ t.erase x, (x - y))⁻¹
      |∑ x ∈ t, f x * w x| ≤ e * ∑ x ∈ t \ s, |w x|

/-- Seek one continuous function using finite tests. On each compact set
of positive measure a fixed positive error must be detectable in arbitrarily
late rows. Each test uses only prescribed nodes and points of the compact set. -/
def H2 : Prop :=
  ∀ s : ℕ → Finset ℝ, (∀ n, (s n).card = n) →
    (∀ n, ∀ x ∈ s n, x ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ d : ℕ → ℕ, Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 1) →
      ∃ f : ℝ → ℝ, Continuous f ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Icc (-1 : ℝ) 1 → volume K ≠ 0 →
          ∃ e : ℝ, 0 < e ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ u t : Finset ℝ,
            u ⊆ s n ∧ u ⊆ t ∧ t.card = d n + 2 ∧ (∀ x ∈ t \ u, x ∈ K) ∧
            let w (x : ℝ) := (∏ y ∈ t.erase x, (x - y))⁻¹
            e * (∑ x ∈ t \ u, |w x|) < |∑ x ∈ t, f x * w x|

theorem main : H1 → H2 → OMA.R_Erdos1152_erdos_1152_R1.H2 := by
  classical
  intro bound tests s hcard hnodes d hd
  obtain ⟨f, hf, htests⟩ := tests s hcard hnodes d hd
  refine ⟨f, hf, ?_⟩
  intro p hdeg hmatch
  let I := Set.Icc (-1 : ℝ) 1
  let S := {x : ℝ | Tendsto (fun n => (p n).eval x) atTop (𝓝 (f x))}
  have hm : MeasurableSet S := measurableSet_tendsto_fun
    (fun n => (p n).continuous.measurable) hf.measurable
  have hSI : MeasurableSet (S ∩ I) := hm.inter measurableSet_Icc
  suffices h : volume (S ∩ I) = 0 by
    rw [ae_iff]
    simp only [Classical.not_not]
    change (volume.restrict I) S = 0
    rw [Measure.restrict_apply hm]
    exact h
  by_contra hpos
  have hfin : volume (S ∩ I) ≠ ⊤ :=
    ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono Set.inter_subset_right)
  obtain ⟨a, ha, hsmall⟩ := exists_between (pos_iff_ne_zero.mpr hpos)
  have ha' : a ≠ ⊤ := ne_top_of_lt hsmall
  obtain ⟨E, hE, hEm, hEsize, hu⟩ := tendstoUniformlyOn_of_ae_tendsto
    (fun n => (p n).continuous.stronglyMeasurable) hf.stronglyMeasurable hSI hfin
    (Eventually.of_forall fun _ hx => hx.1) (ENNReal.toReal_pos ha.ne' ha')
  rw [ENNReal.ofReal_toReal ha'] at hEsize
  have hdiff : 0 < volume ((S ∩ I) \ E) := by
    rw [measure_sdiff hE hEm.nullMeasurableSet (ne_top_of_le_ne_top ha' hEsize)]
    exact tsub_pos_of_lt (hEsize.trans_lt hsmall)
  obtain ⟨K, hK, hcomp, hKsize⟩ := (hSI.diff hEm).exists_lt_isCompact hdiff
  obtain ⟨e, he, hlate⟩ := htests K hcomp (fun x hx => (hK hx).1.2) hKsize.ne'
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu e he)
  obtain ⟨n, hn, u, t, hus, hut, hcard', hfree, hcert⟩ := hlate (max 1 N)
  have hlt : (p n).natDegree < t.card - 1 := by
    have := hdeg n ((le_max_left 1 N).trans hn)
    omega
  apply (not_lt_of_ge (bound u t hut f (p n) hlt (fun x hx => hmatch n x (hus hx)) e ?_)) hcert
  intro x hx
  exact (hN n ((le_max_right 1 N).trans hn) x (hK (hfree x hx))).le

end OMA.R_Erdos1152_erdos_1152_R1_H2_R1

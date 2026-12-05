import OMAStatements.S_mo_499216
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.Compactness.NhdsKer
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Tactic.Linarith

open Set Filter Topology

namespace ParatopologyExample

private abbrev Height := WithUpperSet ℝ

private noncomputable instance : AddCommGroup Height := inferInstanceAs (AddCommGroup ℝ)

private instance : ContinuousAdd Height where
  continuous_add := by
    apply continuous_iff_continuousAt.mpr
    intro p
    rw [ContinuousAt, nhds_prod_eq, Topology.IsUpperSet.nhds_eq_principal_Ici,
      Topology.IsUpperSet.nhds_eq_principal_Ici, Topology.IsUpperSet.nhds_eq_principal_Ici,
      Filter.prod_principal_principal]
    apply Filter.tendsto_principal_principal.mpr
    intro q hq
    change (p.1 : ℝ) + (p.2 : ℝ) ≤ (q.1 : ℝ) + (q.2 : ℝ)
    exact add_le_add (α := ℝ) (show (p.1 : ℝ) ≤ (q.1 : ℝ) from hq.1) (show (p.2 : ℝ) ≤ (q.2 : ℝ) from hq.2)

private instance : WeaklyLocallyCompactSpace Height where
  exists_compact_mem_nhds z := by
    refine ⟨Ici z, ?_, ?_⟩
    · rw [← Topology.IsUpperSet.nhdsKer_singleton]
      exact isCompact_singleton.nhdsKer
    · rw [Topology.IsUpperSet.nhds_eq_principal_Ici]
      exact Subset.rfl

private abbrev Plane := ℝ × Height

/-- The region above the exponential in the usual coordinate.
Each height section is a closed ray. -/
private def region : Set Plane :=
  ⋂ r : ℝ, ({p : Plane | (p.2 : ℝ) < r} ∪ {p : Plane | Real.exp r ≤ p.1})

private theorem closed_region : IsClosed region := by
  apply isClosed_iInter
  intro r
  apply IsClosed.union
  · have h : IsClosed {z : Height | (z : ℝ) < r} := by
      apply Topology.IsUpperSet.isClosed_iff_isLower.mpr
      intro a b hba ha
      exact lt_of_le_of_lt (show (b : ℝ) ≤ a from hba) ha
    exact h.preimage continuous_snd
  · exact isClosed_Ici.preimage continuous_fst

private theorem not_normal : ¬ NormalSpace Plane := by
  intro hnormal
  let B : Set Plane := {p | p.1 = 0}
  have hB : IsClosed B := isClosed_singleton.preimage continuous_fst
  have sep : Disjoint region B := by
    apply Set.disjoint_left.mpr
    intro p hp hz
    change p.1 = 0 at hz
    rcases Set.mem_iInter.mp hp (p.2 : ℝ) with hh | hh
    · exact lt_irrefl (p.2 : ℝ) hh
    · exact (Real.exp_pos (p.2 : ℝ)).not_ge (hz ▸ hh)
  obtain ⟨U,V,hU,hV,hRU,hBV,hUV⟩ := normal_separation closed_region hB sep
  have hslice : IsOpen {x : ℝ | (x, (0 : Height)) ∈ V} :=
    hV.preimage (continuous_id.prodMk continuous_const)
  have h0 : (0 : ℝ) ∈ {x : ℝ | (x, (0 : Height)) ∈ V} := hBV rfl
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hslice 0 h0
  let x : ℝ := min ε 1 / 2
  have xpos : 0 < x := half_pos (lt_min hε zero_lt_one)
  have xsmall : x < ε := lt_of_lt_of_le (half_lt_self (lt_min hε zero_lt_one)) (min_le_left _ _)
  have xone : x ≤ 1 := (half_le_self (le_of_lt (lt_min hε zero_lt_one))).trans (min_le_right _ _)
  have hxV : (x, (0 : Height)) ∈ V := hball (by simpa [Real.dist_eq, abs_of_pos xpos] using xsmall)
  let z : Height := WithUpperSet.toUpperSet (Real.log x)
  have hxR : (x,z) ∈ region := by
    apply Set.mem_iInter.mpr
    intro r
    by_cases hr : Real.log x < r
    · exact Or.inl hr
    · exact Or.inr ((Real.exp_le_exp.mpr (le_of_not_gt hr)).trans (Real.exp_log xpos).le)
  have hopen : IsOpen {w : Height | (x,w) ∈ U} :=
    hU.preimage (continuous_const.prodMk continuous_id)
  have hxU : (x, (0 : Height)) ∈ U :=
    Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hopen
      (show z ≤ 0 from Real.log_nonpos xpos.le xone) (hRU hxR)
  exact Set.disjoint_left.mp hUV hxU hxV

end ParatopologyExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499216.main) := by
  intro h
  let _ : TopologicalSpace (Multiplicative ParatopologyExample.Plane) :=
    inferInstanceAs (TopologicalSpace ParatopologyExample.Plane)
  let _ : ContinuousMul (Multiplicative ParatopologyExample.Plane) :=
    ⟨(continuous_add : Continuous (fun p : ParatopologyExample.Plane × ParatopologyExample.Plane => p.1 + p.2))⟩
  let _ : WeaklyLocallyCompactSpace (Multiplicative ParatopologyExample.Plane) :=
    inferInstanceAs (WeaklyLocallyCompactSpace ParatopologyExample.Plane)
  exact ParatopologyExample.not_normal (h (Multiplicative ParatopologyExample.Plane))

import OMAStatements.S_arxiv_2609_33420

-- Problem: prescribed-accuracy recovery from truncated moments (arXiv 2609.33420, Problem 1)
-- Upstream: formal-conjectures statements/arxiv-2609.33420.lean (declaration OMA.S_arxiv_2609_33420.main)
-- Disproof with n = 1, d = 0, δ = 1/4: the Dirac masses at the points 0 and 1 of the line are both
-- admissible (carrier the zero set of x - c, dimension 0, intrinsic measure μH[0] restricted to the
-- point) and have the same moments through degree 0 (total mass 1), but their supports are at
-- Hausdorff distance 1, so no finite cloud is within 1/4 of both.

namespace OMA.P_arxiv_2609_33420

open Set MeasureTheory OMA.S_arxiv_2609_33420
open scoped ENNReal NNReal

noncomputable def pt (c : ℝ) : Space 1 := WithLp.toLp 2 (fun _ => c)

theorem pt_apply (c : ℝ) (i : Fin 1) : pt c i = c := rfl

theorem eq_pt (c : ℝ) (x : Space 1) : x = pt c ↔ x 0 = c := by
  constructor
  · rintro rfl; rfl
  · intro h
    ext i
    fin_cases i
    simpa [pt_apply] using h

theorem support_dirac (c : ℝ) : (Measure.dirac (pt c)).support = {pt c} := by
  ext x
  constructor
  · intro hx
    by_contra hne
    rw [Measure.mem_support_iff_forall] at hx
    have hU : ({pt c}ᶜ : Set (Space 1)) ∈ nhds x := isOpen_compl_singleton.mem_nhds hne
    have := hx _ hU
    simp at this
  · intro hx
    rw [mem_singleton_iff] at hx
    subst hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    have hp : pt c ∈ U := mem_of_mem_nhds hU
    simp [hp]

theorem intrinsic_eq (c : ℝ) :
    (Measure.hausdorffMeasure ((0 : ℕ) : ℝ) : Measure (Space 1)).restrict {pt c} =
      Measure.dirac (pt c) := by
  rw [Measure.restrict_singleton, Nat.cast_zero, Measure.hausdorffMeasure_zero_singleton, one_smul]

theorem adm (c : ℝ) (hc : |c| ≤ 1) : Admissible (Measure.dirac (pt c)) := by
  have hZ : {x : Space 1 | ∀ p ∈ ({MvPolynomial.X 0 - MvPolynomial.C c} :
      Finset (MvPolynomial (Fin 1) ℝ)), MvPolynomial.eval (fun i => x i) p = 0} = {pt c} := by
    ext x
    simp [eq_pt, sub_eq_zero]
  refine ⟨inferInstance, ?_, {MvPolynomial.X 0 - MvPolynomial.C c}, ∅, 0, ?_⟩
  · rw [support_dirac]; exact isCompact_singleton
  · dsimp only
    rw [hZ, support_dirac, intrinsic_eq]
    refine ⟨by norm_num, by simp [dimH_singleton], ?_, Measure.AbsolutelyContinuous.rfl,
      1, one_pos, by rw [one_smul]⟩
    ext x
    simp only [mem_singleton_iff, mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true]
    constructor
    · rintro rfl
      exact ⟨rfl, fun i => by rw [pt_apply]; exact hc⟩
    · exact fun h => h.1

theorem moments_eq (c c' : ℝ) :
    moments (2 * 0) (Measure.dirac (pt c)) = moments (2 * 0) (Measure.dirac (pt c')) := by
  funext α
  have hα : α.val 0 = 0 := by
    have := α.2
    simpa using this
  simp [moments, hα]

theorem edist_pts : edist (pt 0) (pt 1) = 1 := by
  rw [edist_dist, EuclideanSpace.dist_eq]
  simp [pt_apply]

end OMA.P_arxiv_2609_33420

open OMA.P_arxiv_2609_33420 OMA.S_arxiv_2609_33420 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_33420.main) := by
  intro h
  obtain ⟨recover, hr⟩ := h 1 0 (1 / 4) (by norm_num)
  have h0 := hr _ (adm 0 (by norm_num))
  have h1 := hr _ (adm 1 (by norm_num))
  rw [moments_eq 1 0] at h1
  rw [support_dirac] at h0 h1
  have htri := Metric.hausdorffEDist_triangle (s := ({pt 0} : Set (Space 1)))
    (t := (recover (moments (2 * 0) (MeasureTheory.Measure.dirac (pt 0))) : Set (Space 1)))
    (u := {pt 1})
  rw [Metric.hausdorffEDist_singleton, edist_pts] at htri
  rw [Metric.hausdorffEDist_comm] at h1
  have hq : ((1 / 4 : NNReal) : ENNReal) = 1 / 4 := by norm_num
  rw [hq] at h0 h1
  have : (1 : ENNReal) < 1 / 4 + 1 / 4 := lt_of_le_of_lt htri (ENNReal.add_lt_add h0 h1)
  rw [ENNReal.div_add_div_same, show (1 : ENNReal) + 1 = 2 by norm_num] at this
  have h2 : (2 : ENNReal) / 4 < 1 := by
    rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num
  exact absurd (this.trans h2) (lt_irrefl _)

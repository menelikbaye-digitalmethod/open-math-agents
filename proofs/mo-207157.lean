import OMAStatements.S_mo_207157
import Mathlib

open OMA.S_mo_207157 in
theorem OMA.mixtures_eq {n : ℕ} (s : Finset (E n)) :
    vertexMixtures s = convexHull ℝ (s : Set (E n)) := by
  rw [Finset.convexHull_eq]
  ext x
  simp only [vertexMixtures, Set.mem_setOf_eq]
  constructor
  · rintro ⟨w, hw0, hw1, hx⟩
    refine ⟨w, hw0, hw1, ?_⟩
    rw [Finset.centerMass, hw1, inv_one, one_smul]
    simpa using hx
  · rintro ⟨w, hw0, hw1, hx⟩
    refine ⟨w, hw0, hw1, ?_⟩
    rw [Finset.centerMass, hw1, inv_one, one_smul] at hx
    simpa using hx

open OMA.S_mo_207157 in
theorem OMA.solution : type_of% @OMA.S_mo_207157.main := by
  refine ⟨?_, ?_⟩
  · intro n s hs x
    unfold fromVertices
    rw [OMA.mixtures_eq]
    have hne : (convexHull ℝ (s : Set (E n))).Nonempty :=
      (hs.coe_sort.elim fun v => ⟨v.1, subset_convexHull ℝ _ v.2⟩)
    have hcl : IsClosed (convexHull ℝ (s : Set (E n))) :=
      (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    have h0 := Metric.infDist_nonneg (x := x) (s := convexHull ℝ (s : Set (E n)))
    rw [← hcl.closure_eq, Metric.mem_closure_iff_infDist_zero hne,
      hcl.closure_eq]
    constructor
    · intro h; linarith
    · intro h; linarith
  · intro n m a b x
    unfold fromHalfspaces
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ max 0 (a i x - b i) :=
      fun i _ => le_max_left _ _
    constructor
    · intro h i
      have hs : ∑ i : Fin m, max 0 (a i x - b i) = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg hnn)
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs i (Finset.mem_univ _)
      have h2 : a i x - b i ≤ 0 := by
        have := le_max_right 0 (a i x - b i); linarith
      linarith
    · intro h
      have : ∑ i : Fin m, max 0 (a i x - b i) = 0 :=
        Finset.sum_eq_zero fun i _ => max_eq_left (by linarith [h i])
      linarith

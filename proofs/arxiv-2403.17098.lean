import OMAStatements.S_arxiv_2403_17098

-- Problem: arxiv-2403.17098 (statement written in this run, statements/arxiv-2403.17098.lean)
-- Credit: @julianibarz

open scoped DirectSum
open OMA.S_arxiv_2403_17098

section

variable {V : ℤ → Type*} [∀ i, AddCommGroup (V i)] {W : Type*} [AddCommGroup W]

private theorem refinement_on
    (B : (⨁ i, V i) →+ (⨁ i, V i) →+ W) (H : ∀ i, V i → W)
    (hzero : ∀ i, H i 0 = 0) (z : ⨁ i, V i) (s : Finset ℤ)
    (hz : by classical exact z.support ⊆ s) :
    refinement V B H z = partialRefinement V B H s z := by
  classical
  have vanish (i : ℤ) (hi : i ∉ z.support) : z i = 0 := by
    simpa only [DFinsupp.mem_support_iff, not_not] using hi
  change partialRefinement V B H z.support z = _
  unfold partialRefinement
  congr 1
  · exact Finset.sum_subset hz fun i _ hi => by rw [vanish i hi, hzero]
  · calc
      _ = ∑ i ∈ s, ∑ j ∈ z.support,
          if i < j then B (DirectSum.of V i (z i)) (DirectSum.of V j (z j)) else 0 := by
        apply Finset.sum_subset hz
        intro i _ hi
        simp [vanish i hi]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_subset hz
        intro j _ hj
        simp [vanish j hj]

private theorem sum_components (z : ⨁ i, V i) (s : Finset ℤ)
    (hz : by classical exact z.support ⊆ s) : ∑ i ∈ s, DirectSum.of V i (z i) = z := by
  classical
  calc
    _ = ∑ i ∈ z.support, DirectSum.of V i (z i) := by
      symm
      apply Finset.sum_subset hz
      intro i _ hi
      have h : z i = 0 := by simpa only [DFinsupp.mem_support_iff, not_not] using hi
      simp [h]
    _ = z := DirectSum.sum_support_of z

end

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_17098.main := by
  classical
  intro V _ W _ B H hsym hH x y
  have hzero (i : ℤ) : H i 0 = 0 := by
    have h := hH i 0 0
    simp only [add_zero, map_zero] at h
    exact add_left_cancel (show H i 0 + H i 0 = H i 0 + 0 by simpa only [add_zero] using h.symm)
  -- A common index set still works when components cancel in x + y.
  let s := x.support ∪ y.support
  have hx : x.support ⊆ s := Finset.subset_union_left
  have hy : y.support ⊆ s := Finset.subset_union_right
  have hxy : (x + y).support ⊆ s := DFinsupp.support_add
  rw [refinement_on B H hzero _ s hxy, refinement_on B H hzero _ s hx,
    refinement_on B H hzero _ s hy]
  let D (i j : ℤ) := B (DirectSum.of V i (x i)) (DirectSum.of V j (y j))
  have hB : B x y = ∑ i ∈ s, ∑ j ∈ s, D i j := by
    calc
      B x y = B (∑ i ∈ s, DirectSum.of V i (x i))
          (∑ j ∈ s, DirectSum.of V j (y j)) := by
        rw [sum_components x s hx, sum_components y s hy]
      _ = _ := by
        simp [map_sum, D]
        exact Finset.sum_comm
  have hdiag : (∑ i ∈ s, ∑ j ∈ s, if i = j then D i j else 0) = ∑ i ∈ s, D i i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.sum_ite_eq, hi]
  have hflip : (∑ i ∈ s, ∑ j ∈ s, if i < j then D j i else 0) =
      ∑ i ∈ s, ∑ j ∈ s, if j < i then D i j else 0 := Finset.sum_comm
  -- Split the full pairing into its diagonal and the two strict orderings.
  have hsplit : (∑ i ∈ s, ∑ j ∈ s, D i j) =
      (∑ i ∈ s, D i i) + (∑ i ∈ s, ∑ j ∈ s, if i < j then D i j else 0) +
        ∑ i ∈ s, ∑ j ∈ s, if i < j then D j i else 0 := by
    rw [← hdiag, hflip]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, not_lt_of_ge hij.le]
    · simp
    · simp [hji, hji.ne.symm, not_lt_of_ge hji.le]
  let Q (z : ⨁ i, V i) (i j : ℤ) :=
    if i < j then B (DirectSum.of V i (z i)) (DirectSum.of V j (z j)) else 0
  have hQ (i j : ℤ) : Q (x + y) i j = Q x i j + Q y i j +
        (if i < j then D i j else 0) + (if i < j then D j i else 0) := by
    by_cases hij : i < j
    · simp only [Q, D, hij, if_true]
      change B (DirectSum.of V i (x i + y i)) (DirectSum.of V j (x j + y j)) = _
      simp only [map_add, AddMonoidHom.add_apply]
      rw [hsym (DirectSum.of V i (y i)) (DirectSum.of V j (x j))]
      abel
    · simp [Q, hij]
  have hQs : (∑ i ∈ s, ∑ j ∈ s, Q (x + y) i j) =
      (∑ i ∈ s, ∑ j ∈ s, Q x i j) + (∑ i ∈ s, ∑ j ∈ s, Q y i j) +
      (∑ i ∈ s, ∑ j ∈ s, if i < j then D i j else 0) +
        ∑ i ∈ s, ∑ j ∈ s, if i < j then D j i else 0 := by
    simp only [hQ, Finset.sum_add_distrib]
  change (∑ i ∈ s, H i ((x + y) i)) + (∑ i ∈ s, ∑ j ∈ s, Q (x + y) i j) =
    ((∑ i ∈ s, H i (x i)) + (∑ i ∈ s, ∑ j ∈ s, Q x i j)) +
    ((∑ i ∈ s, H i (y i)) + (∑ i ∈ s, ∑ j ∈ s, Q y i j)) + B x y
  rw [hQs, hB, hsplit]
  have hHcoord (i : ℤ) : H i ((x + y) i) = H i (x i) + H i (y i) + D i i :=
    hH i (x i) (y i)
  simp only [hHcoord, Finset.sum_add_distrib]
  abel

import OMAStatements.S_mo_343150

-- Problem: Are there finitely-presented astral monoids? (MathOverflow 343150)
-- Upstream: statements/mo-343150.lean (declaration OMA.S_mo_343150.main)
-- Credit: @yhay81
-- Proof: with x = (1, g), 1 = s * u and g = s * v for u, v in F. Left cancellation turns
-- s * (u * s) = s * 1 into u * s = 1, so s is the two-sided inverse of u, hence determined by u.
-- So every g lies in a finite union over (u, v) in F x F of sets with at most one element.

namespace OMA.P343150

theorem inv_unique {M : Type} [Monoid M] {u s t : M} (hs : s * u = 1) (ht : u * t = 1) :
    s = t := by
  calc s = s * (u * t) := by rw [ht, mul_one]
    _ = (s * u) * t := by rw [mul_assoc]
    _ = t := by rw [hs, one_mul]

end OMA.P343150

open OMA.P343150 in
theorem OMA.solution : type_of% @OMA.S_mo_343150.main := by
  intro M _ _ h
  obtain ⟨F, hF⟩ := h
  have key : ∀ g : M, ∃ u ∈ F, ∃ v ∈ F, ∃ s : M, s * u = 1 ∧ u * s = 1 ∧ g = s * v := by
    intro g
    obtain ⟨s, hs⟩ := hF ![1, g]
    obtain ⟨u, hu, h1⟩ := hs 0
    obtain ⟨v, hv, h2⟩ := hs 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have hus : u * s = 1 := by
      apply mul_left_cancel (a := s)
      rw [← mul_assoc, ← h1, one_mul, mul_one]
    exact ⟨u, hu, v, hv, s, h1.symm, hus, h2⟩
  have hfin : (⋃ u ∈ (F : Set M), ⋃ v ∈ (F : Set M),
      {g : M | ∃ s : M, s * u = 1 ∧ u * s = 1 ∧ g = s * v}).Finite := by
    refine Set.Finite.biUnion F.finite_toSet (fun u _ => ?_)
    refine Set.Finite.biUnion F.finite_toSet (fun v _ => ?_)
    apply Set.Subsingleton.finite
    rintro g ⟨s, hs1, _, rfl⟩ g' ⟨t, _, ht2, rfl⟩
    rw [inv_unique hs1 ht2]
  have huniv : (Set.univ : Set M) ⊆ ⋃ u ∈ (F : Set M), ⋃ v ∈ (F : Set M),
      {g : M | ∃ s : M, s * u = 1 ∧ u * s = 1 ∧ g = s * v} := by
    intro g _
    obtain ⟨u, hu, v, hv, s, h1, h2, h3⟩ := key g
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_coe]
    exact ⟨u, hu, v, hv, s, h1, h2, h3⟩
  exact Set.finite_univ_iff.1 (hfin.subset huniv)

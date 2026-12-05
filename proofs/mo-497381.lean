import OMAStatements.S_mo_497381

open OMA.S_mo_497381

theorem OMA.solution : type_of% @OMA.S_mo_497381.main := by
  intro L _ μ _ hmono
  constructor
  · rintro ⟨_, _, hsep, htri⟩
    constructor
    · intro x y hxy
      refine lt_of_le_of_ne (hmono hxy.le) fun hv => hxy.ne ((hsep x y).mp ?_)
      simp only [valuationDist, inf_eq_left.mpr hxy.le, hv]
      ring
    · intro a b c ha hb
      have h := htri a c b
      simp only [valuationDist, inf_eq_left.mpr ha, inf_eq_right.mpr hb] at h
      linarith
  · rintro ⟨hstrict, hbound⟩
    have hleft (x y : L) := hmono (inf_le_left : x ⊓ y ≤ x)
    have hright (x y : L) := hmono (inf_le_right : x ⊓ y ≤ y)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      unfold valuationDist
      linarith [hleft x y, hright x y]
    · intro x y
      simp [valuationDist, inf_comm, add_comm]
    · intro x y
      constructor
      · intro h
        have hx : μ (x ⊓ y) = μ x := by
          unfold valuationDist at h
          linarith [hleft x y, hright x y]
        have hy : μ (x ⊓ y) = μ y := by
          unfold valuationDist at h
          linarith [hleft x y, hright x y]
        have eq_of_inf (u : L) (hu : x ⊓ y ≤ u) (he : μ (x ⊓ y) = μ u) : x ⊓ y = u := by
          by_contra hne
          exact (hstrict (lt_of_le_of_ne hu hne)).ne he
        exact (eq_of_inf x inf_le_left hx).symm.trans (eq_of_inf y inf_le_right hy)
      · rintro rfl
        simp only [valuationDist, inf_idem]
        ring
    · intro x y z
      have h := hbound (x ⊓ y) (y ⊓ z) y inf_le_right inf_le_left
      have h' := hmono (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_right.trans inf_le_right) : (x ⊓ y) ⊓ (y ⊓ z) ≤ x ⊓ z)
      unfold valuationDist
      linarith

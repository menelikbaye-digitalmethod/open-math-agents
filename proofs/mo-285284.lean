import OMAStatements.S_mo_285284

open OMA.S_mo_285284 in
theorem OMA.solution : type_of% @OMA.S_mo_285284.main := by
  constructor
  · intro S _
    constructor
    · rintro ⟨add, h1, h2, h3, h4⟩
      have hadd : add = fun x y => x * y := by
        funext x y
        exact (h4 x y).symm
      subst hadd
      exact ⟨h2, h3⟩
    · rintro ⟨hl, hr⟩
      exact ⟨fun x y => x * y, fun x y z => mul_assoc x y z, hl, hr, fun _ _ => rfl⟩
  · refine ⟨Multiplicative ℕ, inferInstance, ?_⟩
    rintro ⟨add, h1, h2, h3, h4⟩
    have hadd : add = fun x y => x * y := by
      funext x y
      exact (h4 x y).symm
    subst hadd
    have h := h2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    exact absurd h (by decide)

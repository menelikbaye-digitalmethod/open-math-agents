import OMAStatements.S_oeis_a219687

open OMA.S_oeis_a219687 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a219687.main) := by
  rintro ⟨f,r⟩; have h := f 16; have i := r 16 (by decide); simp [lag, numerator] at h i; omega

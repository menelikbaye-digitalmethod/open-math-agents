import OMAStatements.S_oeis_a334501

open OMA.S_oeis_a334501 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a334501.main) := by
  rintro ⟨g, r⟩
  have e := g 11
  have h := r 11 (by decide)
  change (a 11 : Int) - 2 * a 7 + a 3 = -2 at e
  change (a 11 : Int) = 2 * a 7 - a 3 at h
  omega

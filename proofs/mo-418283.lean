import OMAStatements.S_mo_418283

open OMA.S_mo_418283

private theorem graphCount {n : ℕ} (E : Finset (Edge n)) (d : Fin n →₀ ℕ) :
    MvPolynomial.coeff d (degreePolynomial E) = (realizations E d).card := by
  classical
  simp only [degreePolynomial, Finset.prod_one_add, MvPolynomial.coeff_sum,
    ← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial, Finset.sum_boole,
    realizations, Nat.cast_id]

theorem OMA.solution : type_of% @OMA.S_mo_418283.main := by
  constructor
  · have h1 : (fourStubMatchings.filter (fun f => f 2 < 2)).card = 2 := by decide
    have h2 : fourStubMatchings.card = 3 := by decide
    norm_num [h1, h2]
  · intro n d e _ hg
    classical
    let R := realizations (edges n) d
    have habs : R.filter (fun G => e ∉ G) = realizations ((edges n).erase e) d := by
      ext G
      simp only [R, realizations, Finset.mem_filter, Finset.mem_powerset,
        Finset.subset_erase]
      tauto
    have hcount := Finset.card_filter_add_card_filter_not (s := R) (fun G => e ∈ G)
    have hpos : (0 : ℚ) < R.card := by exact_mod_cast Finset.card_pos.mpr hg
    rw [graphCount, graphCount, ← habs]
    change ((R.filter (fun G => e ∈ G)).card : ℚ) / R.card =
      1 - ((R.filter (fun G => e ∉ G)).card : ℚ) / R.card
    have hsum : ((R.filter (fun G => e ∈ G)).card : ℚ) +
        (R.filter (fun G => e ∉ G)).card = R.card := by exact_mod_cast hcount
    field_simp
    linarith

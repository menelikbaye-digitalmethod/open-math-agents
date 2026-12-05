import OMAStatements.S_mo_263127

theorem OMA.solution : type_of% @OMA.S_mo_263127.main := by
  intro t z ht hz
  have hprod : (z - t) * (z + t) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp hprod with h | h
  · have hzt : z = t := sub_eq_zero.mp h
    simpa [hzt] using ht
  · have hzt : z = -t := eq_neg_of_add_eq_zero_left h
    simpa [hzt] using ht
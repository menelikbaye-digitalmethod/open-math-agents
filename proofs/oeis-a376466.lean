import OMAStatements.S_oeis_a376466

namespace OMA.P376466

open OMA.S_oeis_a376466

lemma a9 : a 9 % 125 = 106 := by
  unfold a T
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide

lemma a1 : a 1 = 3 := by
  unfold a T
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide

end OMA.P376466

open OMA.S_oeis_a376466 OMA.P376466 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376466.main) := by
  intro h
  have h9 : a 9 ≡ a 1 [ZMOD 125] :=
    h.2 5 Nat.prime_five (le_refl 5) 2 1 (by norm_num) (le_refl 1)
  unfold Int.ModEq at h9
  rw [a9, a1] at h9
  norm_num at h9

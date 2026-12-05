import OMAStatements.S_mse_2363374
import Mathlib

open OMA.S_mse_2363374 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2363374.main) := fun h => by
  have E : (seq 7).eval₂ C ![(X : ℤ[X]), X ^ 9] = X ^ 2 + 3 * X ^ 4 + 2 * X ^ 6 + X ^ 8 + X ^ 9 + 6 * X ^ 11 + 6 * X ^ 13 + 4 * X ^ 15 + 4 * X ^ 18 + 10 * X ^ 20 + 8 * X ^ 22 + 6 * X ^ 27 + 8 * X ^ 29 + 5 * X ^ 36 := by
    simp [seq]; ring
  have K : ((seq 7).eval₂ C ![(X : ℤ[X]), X ^ 9]).support ⊆ (seq 7).support.image fun d => d 0 + 9 * d 1 := fun k hk => by
    rw [MvPolynomial.eval₂_eq', mem_support_iff, finsetSum_coeff] at hk
    obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    simp [Fin.prod_univ_two, ← pow_mul, ← pow_add] at hne
    exact Finset.mem_image.2 ⟨d, hd, hne.1.symm⟩
  have L := Finset.card_le_card (s := {2, 4, 6, 8, 9, 11, 13, 15, 18, 20, 22, 27, 29, 36}) (K.trans' (by
    rw [E]; simp [Finset.insert_subset_iff, coeff_X_pow]))
  have := (L.trans Finset.card_image_le).trans_eq (h 7 (by norm_num))
  simp [Nat.fib_add_two] at this

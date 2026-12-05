import OMAStatements.S_mo_73966

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_73966.main := by
  intro n w y s _
  let J : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    (if i = j then s^2 + ∑ k, w i k * y k^2 else 0) - w i j * y i * y j
  change J.det = _
  rw [Matrix.det_apply J]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  let f := fun i => if p i = i then 1 else y i
  let a := fun i => if p i = i then s^2 + ∑ k ∈ Finset.univ.erase i, w i k * y k^2
                    else -(w (p i) i)
  have h (i : Fin n) :
      ((if p i = i then s^2 + ∑ k, w (p i) k * y k^2 else 0) - w (p i) i * y (p i) * y i) =
        a i * (f (p i) * f i) := by
    by_cases hi : p i = i
    · simp only [a, f, hi, if_true, mul_one]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      ring
    · have hpi : p (p i) ≠ p i := fun he => hi (p.injective he)
      simp only [a, f, hi, hpi, if_false, zero_sub]
      ring
  change (∏ i, J (p i) i) = (∏ i, a i) * (∏ i, f i)^2
  dsimp only [J]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp p f, ← sq]

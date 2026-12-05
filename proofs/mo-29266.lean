import OMAStatements.S_mo_29266

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_29266.main := by
  intro n k A P i j hstep
  have hij : i ≠ j := by
    intro h
    subst j
    omega
  let δ : Fin n → ℂ := fun t =>
    (t.val : ℂ) * k ((P * Equiv.swap i j) t) - (t.val : ℂ) * k (P t)
  have hδ : (∑ t, δ t) = δ i + δ j := by
    calc
      (∑ t, δ t) =
          ∑ t, ((if t = i then δ i else 0) + (if t = j then δ j else 0)) := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases hti : t = i
        · subst t
          simp [hij]
        by_cases htj : t = j
        · subst t
          simp [hij.symm]
        simp [δ, hti, htj, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      _ = _ := by simp [Finset.sum_add_distrib]
  have hdiff :
      (∑ t : Fin n, (t.val : ℂ) * k ((P * Equiv.swap i j) t)) -
        (∑ t : Fin n, (t.val : ℂ) * k (P t)) = k (P i) - k (P j) := by
    rw [← Finset.sum_sub_distrib]
    change (∑ t, δ t) = _
    rw [hδ]
    simp [δ, Equiv.Perm.mul_apply]
    rw [hstep]
    push_cast
    ring
  have hsum :
      (∑ t : Fin n, (t.val : ℂ) * k ((P * Equiv.swap i j) t)) =
        (∑ t : Fin n, (t.val : ℂ) * k (P t)) + (k (P i) - k (P j)) := by
    linear_combination hdiff
  have hsign : (((P * Equiv.swap i j).sign : ℤ) : ℂ) = -((P.sign : ℤ) : ℂ) := by
    simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
  have hne : ((P.sign : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast Units.ne_zero P.sign
  dsimp only [A]
  rw [hsign, hsum, mul_add, Complex.exp_add]
  field_simp [hne, Complex.exp_ne_zero]

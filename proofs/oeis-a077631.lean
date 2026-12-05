import OMAStatements.S_oeis_a077631

open OMA.S_oeis_a077631

/-- The first occurrence of the terminal partial quotient for the square root of 242. -/
theorem OMA.A077631.period_242 : cfPeriod 242 = 10 := by
  let s := { k : ℕ | 1 ≤ k ∧ cfTerm 242 k = 2 * Nat.sqrt 242 }
  have h10 : 10 ∈ s := by decide +kernel
  have least := Nat.sInf_mem (show s.Nonempty from ⟨10, h10⟩)
  have early : ∀ i : Fin 10, ¬ (1 ≤ i.val ∧ cfTerm 242 i.val = 2 * Nat.sqrt 242) := by
    decide +kernel
  change sInf s = 10
  exact le_antisymm (Nat.sInf_le h10) (by
    by_contra! h
    exact early ⟨sInf s, h⟩ least)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a077631.main) := by
  intro h
  have bound := (h 2 (by decide)).2
  have val : cfPeriodSum 242 = 56 := by
    rw [cfPeriodSum, OMA.A077631.period_242]
    decide +kernel
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, OfNat.ofNat] at bound
  rw [val] at bound
  have square := Real.sq_sqrt (show (0:ℝ) ≤ 1215 by norm_num)
  norm_num [val] at bound
  nlinarith

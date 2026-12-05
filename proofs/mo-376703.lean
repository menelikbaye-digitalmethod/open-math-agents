import OMAStatements.S_mo_376703

open OMA.S_mo_376703

theorem OMA.solution : type_of% @OMA.S_mo_376703.main := by
  intro p n hp hn
  classical
  have pos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos _
  have hc (c a : ZMod p) :
      histogram (n := n) (MvPolynomial.C c) a = if c = a then p ^ n else 0 := by
    by_cases e : c = a <;> simp [histogram, e, Fintype.card_fun]
  have mass (g : MvPolynomial (Fin n) (ZMod p)) :
      ∑ a, (histogram g a : ℤ) = (p : ℤ) ^ n := by
    have H := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin n → ZMod p)) Finset.univ (fun x => MvPolynomial.eval x g)
    have H' : ∑ a, histogram g a = p ^ n := by simpa [histogram, Fintype.card_fun] using H
    exact_mod_cast H'
  constructor
  · refine ⟨MvPolynomial.C 0, MvPolynomial.C 1, ?_, ?_⟩
    · intro e
      have H := congrFun e 0
      rw [hc, hc] at H
      apply pos.ne'
      simpa only [if_true, if_pos rfl, if_neg (one_ne_zero : (1 : ZMod p) ≠ 0)] using H
    · simp only [distance, hc]
      have E (a : ZMod p) :
          |((if (0 : ZMod p) = a then p ^ n else 0 : ℕ) : ℤ) -
           ((if (1 : ZMod p) = a then p ^ n else 0 : ℕ) : ℤ)| =
          (if (0 : ZMod p) = a then (p : ℤ) ^ n else 0) +
          (if (1 : ZMod p) = a then (p : ℤ) ^ n else 0) := by
        by_cases h : (0 : ZMod p) = a
        · subst a
          simp
        · by_cases j : (1 : ZMod p) = a
          · subst a
            simp
          · simp [h, j]
      simp_rw [E]
      simp [Finset.sum_add_distrib, two_mul]
  · rintro d ⟨g, h, _, rfl⟩
    calc
      _ ≤ ∑ a, ((histogram g a : ℤ) + histogram h a) := by
        apply Finset.sum_le_sum
        intro a _
        exact abs_le.mpr ⟨by omega, by omega⟩
      _ = _ := by rw [Finset.sum_add_distrib, mass, mass, two_mul]

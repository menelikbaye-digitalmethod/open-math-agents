import OMAStatements.S_mo_345716

open OMA.S_mo_345716 MvPolynomial

-- Dirichlet gives p = 3 mod 4 beyond N; then x^2 + y^2 = 0 forces x = 0, so X 0 works.
theorem OMA.solution : type_of% @OMA.S_mo_345716.main := fun N => by
  obtain ⟨p, a, b, c⟩ := N.forall_exists_prime_gt_and_modEq (a := 3) four_ne_zero rfl
  have := Fact.mk b
  refine ⟨p, 2, b, a, .refl, rfl, 0, ![1, 0], 0, (by simpa [quadratic] using congrArg (eval ![0, 1]) ·), ⟨0, by simp⟩, fun x h => ?_⟩
  simp [quadratic, linear] at h ⊢
  grind [ZMod.mod_four_ne_three_of_sq_eq_neg_sq, Nat.ModEq]

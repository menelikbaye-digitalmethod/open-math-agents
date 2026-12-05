import OMAStatements.S_oeis_a206716

open OMA.S_oeis_a206716 Polynomial

lemma OMAb.eval_fold (L : List ℕ) :
    (L.foldr (fun (d : ℕ) p => Polynomial.C (d : ℤ) + Polynomial.X * p) 0).eval 2
      = ((Nat.ofDigits 2 L : ℕ) : ℤ) := by
  induction L with
  | nil => simp
  | cons d t ih =>
    simp only [List.foldr_cons]
    rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, ih,
      Nat.ofDigits_cons]
    push_cast
    ring

lemma OMAb.eval_binPoly (n : ℕ) : (binPoly n).eval 2 = (n : ℤ) := by
  unfold binPoly
  rw [OMAb.eval_fold, Nat.ofDigits_digits]

lemma OMAb.five_dvd (p : Polynomial ℤ) (h : Polynomial.aeval Complex.I p = 0) :
    (5 : ℤ) ∣ p.eval 2 := by
  have hq : (X ^ 2 + C (1 : ℤ) : Polynomial ℤ).Monic :=
    Polynomial.monic_X_pow_add_C 1 (by norm_num)
  have hq1 : (X ^ 2 + C (1 : ℤ) : Polynomial ℤ) ≠ 1 := by
    intro h1
    have h2 := congrArg Polynomial.natDegree h1
    rw [Polynomial.natDegree_X_pow_add_C] at h2
    simp at h2
  have hdeg := Polynomial.natDegree_modByMonic_lt p hq hq1
  rw [Polynomial.natDegree_X_pow_add_C] at hdeg
  obtain ⟨a, b, hr⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
    (show (p %ₘ (X ^ 2 + C (1 : ℤ))).natDegree ≤ 1 by omega)
  have hd := Polynomial.modByMonic_add_div p (X ^ 2 + C (1 : ℤ))
  have hI := congrArg (Polynomial.aeval Complex.I) hd
  rw [h, hr] at hI
  simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_pow, map_one,
    Complex.I_sq] at hI
  have hre := congrArg Complex.re hI
  have him := congrArg Complex.im hI
  simp at hre him
  have ha : a = 0 := by exact_mod_cast him
  have hb : b = 0 := by exact_mod_cast hre
  have e2 := congrArg (Polynomial.eval 2) hd
  rw [hr, ha, hb] at e2
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.C_0, zero_mul, zero_add, Polynomial.eval_zero] at e2
  norm_num at e2
  exact ⟨(p /ₘ (X ^ 2 + C (1 : ℤ))).eval 2, e2.symm⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a206716.main := by
  intro n hn
  obtain ⟨m, hm⟩ := OMAb.five_dvd (binPoly n) hn.2
  rw [OMAb.eval_binPoly] at hm
  refine ⟨m, ?_⟩
  have h : (n : ℚ) = 5 * (m : ℚ) := by exact_mod_cast hm
  rw [h]
  ring

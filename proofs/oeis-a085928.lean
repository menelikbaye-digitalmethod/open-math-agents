import OMAStatements.S_oeis_a085928

open OMA.S_oeis_a085928 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085928.main) := by
  intro finite
  obtain ⟨B, upper⟩ := finite.bddAbove
  have zeroAfter (n : ℕ) (hn : B < n) : a n = 0 := by
    by_contra h
    exact hn.not_ge (upper (show 1 ≤ n ∧ a n ≠ 0 from ⟨by omega, h⟩))
  have reverseLess (x : ℕ) (hx : x ≠ 0) : rev10 (concat10 x 0) < concat10 x 0 := by
    have concat : concat10 x 0 = 10 * x := by
      simp [concat10, digits10, hx, Nat.ofDigits_cons, Nat.ofDigits_digits]
    rw [concat, rev10, digits10, if_neg (by positivity : 10 * x ≠ 0),
      Nat.digits_base_mul (by decide) (by omega), Nat.ofDigits_reverse_zero_cons]
    have h : Nat.ofDigits 10 (Nat.digits 10 x).reverse < 10 ^ (Nat.digits 10 x).reverse.length :=
      Nat.ofDigits_lt_base_pow_length (by decide) (fun d hd =>
        Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd))
    rw [List.length_reverse] at h
    exact h.trans_le (Nat.base_pow_length_digits_le 10 x (by decide) hx)
  -- Two successive zeros force the preceding term to be zero as well.
  have impossible (n : ℕ) : a (n + 1) = 0 → a (n + 2) = 0 → False := by
    induction n with
    | zero => decide
    | succ n ih =>
      intro h1 h2
      have h := reverseLess (a (n + 1)) (fun h => ih h h1)
      simp only [a, h1] at h2
      omega
  exact impossible B (zeroAfter _ (by omega)) (zeroAfter _ (by omega))

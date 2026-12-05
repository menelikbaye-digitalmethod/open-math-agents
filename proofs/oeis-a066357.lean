import OMAStatements.S_oeis_a066357

/-!
Proof of Clément Garrot's 2-adic valuation identity for OEIS A066357.
With (m + 1) * catalan m = m.centralBinom and (2 * m)! = 2^m * m! * oddDouble m,
  a(n) * (oddDouble n)^2 = catalan n * (3 * oddDouble (2*n) - 2^(2*n + 1) * (oddDouble n)^2),
and the second factor is odd, so a(n) != 0 and v_2(|a(n)|) = v_2(catalan n).
-/

namespace OMA.P_oeis_a066357

private def oddDouble : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 1) * oddDouble m

private lemma oddDouble_odd (m : ℕ) : Odd (oddDouble m) := by
  induction m <;> simp_all [oddDouble, parity_simps]

private lemma two_mul_factorial (m : ℕ) :
    (2 * m).factorial = 2 ^ m * m.factorial * oddDouble m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ, ih]
    simp only [oddDouble, Nat.factorial_succ, pow_succ']
    ring

private lemma centralBinom_mul_factorial (m : ℕ) :
    m.centralBinom * m.factorial = 2 ^ m * oddDouble m := by
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
  rw [show 2 * m - m = m by omega, ← Nat.centralBinom_eq_two_mul_choose,
    two_mul_factorial] at hch
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) (by linarith)

private lemma centralBinom_two_mul_eq (n : ℕ) :
    (2 * n).centralBinom * oddDouble n ^ 2 = n.centralBinom * oddDouble (2 * n) := by
  have h1 := centralBinom_mul_factorial n
  have h2 := centralBinom_mul_factorial (2 * n)
  rw [two_mul_factorial] at h2
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ n * n.factorial by positivity)
  linear_combination oddDouble n * h2 - 2 ^ n * oddDouble (2 * n) * h1

private lemma catalan_step_identity (n : ℕ) :
    (n + 1) * (catalan (2 * n + 1) + 2 * catalan (2 * n)) =
      3 * (2 * n).centralBinom := by
  have hc1 := succ_mul_catalan_eq_centralBinom (2 * n)
  have hc2 := succ_mul_catalan_eq_centralBinom (2 * n + 1)
  have hcb := Nat.succ_mul_centralBinom_succ (2 * n)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * (2 * n + 1) by omega)
  linear_combination (2 * n + 1) * hc2 + hcb + 4 * (n + 1) * hc1

end OMA.P_oeis_a066357

theorem OMA.solution : type_of% @OMA.S_oeis_a066357.main := by
  intro n
  have h1 := OMA.P_oeis_a066357.catalan_step_identity n
  have h2 := succ_mul_catalan_eq_centralBinom n
  have h3 := OMA.P_oeis_a066357.centralBinom_two_mul_eq n
  have hc : catalan n ≠ 0 := fun h => by simp [h, (Nat.centralBinom_pos n).ne] at h2
  have ho := OMA.P_oeis_a066357.oddDouble_odd n
  have hm : Odd (3 * OMA.P_oeis_a066357.oddDouble (2 * n) -
      2 ^ (2 * n + 1) * OMA.P_oeis_a066357.oddDouble n ^ 2 : ℤ) := by
    simp [parity_simps]
    exact (by decide : Odd (3 : ℤ)).mul (OMA.P_oeis_a066357.oddDouble_odd _).natCast
  have key : OMA.S_oeis_a066357.a n * OMA.P_oeis_a066357.oddDouble n ^ 2 =
      catalan n * (3 * OMA.P_oeis_a066357.oddDouble (2 * n) -
        2 ^ (2 * n + 1) * OMA.P_oeis_a066357.oddDouble n ^ 2 : ℤ) := by
    apply mul_left_cancel₀ (show (n : ℤ) + 1 ≠ 0 by omega)
    unfold OMA.S_oeis_a066357.a
    zify at h1 h2 h3
    linear_combination OMA.P_oeis_a066357.oddDouble n ^ 2 * h1 + 3 * h3 -
      3 * OMA.P_oeis_a066357.oddDouble (2 * n) * h2
  have hne : OMA.S_oeis_a066357.a n ≠ 0 := fun h => mul_ne_zero (by exact_mod_cast hc)
    (by rintro h; simp [h] at hm) (key.symm.trans (by simp [h]))
  refine ⟨hne, ?_⟩
  have := congrArg (fun x : ℤ => x.natAbs.factorization 2) key
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
  rw [Nat.factorization_mul (Int.natAbs_ne_zero.2 hne) (pow_ne_zero 2 ho.pos.ne'),
    Nat.factorization_mul hc (by rintro h; simp_all)] at this
  simpa [Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat,
    Nat.factorization_eq_zero_of_not_dvd (Int.natAbs_odd.2 hm).not_two_dvd_nat] using this

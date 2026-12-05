import OMAReductions.R_mse_3587363_R1

/-!
The original obstruction by @lettucrisp is retained; reduction credit: @marcusbuffett.
The factorial square divides (2*p)!
by integrality of the central binomial coefficient, eliminating the predecessor-factorial
calculation. Prime divisibility then transfers directly through the perfect-power equation.
-/

theorem OMA.solution : OMA.R_mse_3587363_R1.H1 := by
  intro n k a b p hb heq hp hpk hnp2 h2p
  have hp2 : p ^ 2 ∣ n.factorial := by
    have h := Nat.dvd_factorial hp.pos (le_refl p)
    simpa [pow_two] using
      (mul_dvd_mul h h).trans ((Nat.factorial_mul_factorial_dvd_factorial_add p p).trans
        (Nat.factorial_dvd_factorial (by omega)))
  have ha : p ∣ a := hp.dvd_of_dvd_pow <| by
    rw [← heq]
    exact Nat.dvd_add (Nat.dvd_factorial hp.pos (by omega)) hpk
  apply hnp2
  apply (Nat.dvd_add_right hp2).mp
  rw [heq]
  exact (Nat.pow_dvd_pow p hb).trans (pow_dvd_pow_of_dvd ha b)

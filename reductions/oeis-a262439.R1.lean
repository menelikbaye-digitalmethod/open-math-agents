import OMAStatements.S_oeis_a262439

-- Reduction oeis-a262439.R1 of A262439: Number of primes not exceeding 1+n*(n+1)/2.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a262439_R1

open OMA.S_oeis_a262439

private lemma primeCountIncrement (n : ℕ) (hn : 3 ≤ n) :
    6 * a (n + 1) ≤ 6 * a n + 2 * (n + 1) + 12 := by
  let lo := 1 + n * (n + 1) / 2
  have hlo : 6 ≤ lo := by
    dsimp [lo]
    have hmul : 12 ≤ n * (n + 1) := by nlinarith
    omega
  have hshift : 1 + (n + 1) * (n + 1 + 1) / 2 = lo + (n + 1) := by
    have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 := by ring
    rw [hmul, Nat.add_mul_div_right _ _ (by decide : 0 < 2), ← Nat.add_assoc]
  unfold a
  rw [hshift]
  change 6 * Nat.primeCounting (lo + (n + 1)) ≤ 6 * Nat.primeCounting lo + 2 * (n + 1) + 12
  have hbound := Nat.primeCounting_add_le (a := 6) (by decide) hlo (n + 1)
  have htotient : Nat.totient 6 = 2 := by decide
  rw [htotient] at hbound
  omega

private lemma root_lt_of_logarithmic_increment {a b : ℝ} {n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hstrict : a ≠ b ∨ 1 < a)
    (hinc : b - a ≤ a * Real.log a / (n : ℝ)) :
    b ^ ((1 : ℝ) / ((n : ℝ) + 1)) < a ^ ((1 : ℝ) / (n : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn₁ : 0 < (n : ℝ) + 1 := by positivity
  have hlog : Real.log b - Real.log a < Real.log a / (n : ℝ) := by
    by_cases h : a = b
    · subst b
      rw [sub_self]
      exact div_pos (Real.log_pos (hstrict.resolve_left (not_not_intro rfl))) hn'
    · have hratio : b / a ≠ 1 := by
        intro heq
        apply h
        simpa only [one_mul] using ((div_eq_iff ha.ne').mp heq).symm
      calc
        Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
        _ < b / a - 1 := Real.log_lt_sub_one_of_pos (div_pos hb ha) hratio
        _ = (b - a) / a := by rw [sub_div, div_self ha.ne']
        _ ≤ Real.log a / (n : ℝ) := by
          apply (div_le_iff₀ ha).mpr
          calc
            b - a ≤ a * Real.log a / (n : ℝ) := hinc
            _ = (Real.log a / (n : ℝ)) * a := by ring
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos ha _)).mp
  rw [Real.log_rpow hb, Real.log_rpow ha]
  simp only [one_div, inv_mul_eq_div]
  apply (div_lt_div_iff₀ hn₁ hn').mpr
  have hcross := (lt_div_iff₀ hn').mp hlog
  linarith

private theorem fastPrimeCounting (n : ℕ) : Nat.primeCounting n =
    Nat.count (fun p => 2 ≤ p ∧ p.minFac = p) (n + 1) := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  exact Finset.filter_congr fun p _ => Nat.prime_def_minFac

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem triangular_finite : ∀ n < 64, 3 ≤ n → a (n + 1) ^ n < a n ^ (n + 1) := by
  simp only [a, fastPrimeCounting]
  decide +kernel

private theorem rootsAtSmallIndex (n : ℕ) (hn : 3 ≤ n) (hsmall : n < 64) :
    ((a (n + 1) : ℝ) ^ ((1 : ℝ) / (n + 1))) < (a n : ℝ) ^ ((1 : ℝ) / n) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hleft : 1 / ((n : ℝ) + 1) * ((n : ℝ) * ((n : ℝ) + 1)) = (n : ℝ) := by
    field_simp [hn1.ne']
  have hright : 1 / (n : ℝ) * ((n : ℝ) * ((n : ℝ) + 1)) = ((n + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp [hnR.ne']
  apply (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (mul_pos hnR hn1)).mp
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), hleft, hright,
    Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast triangular_finite n hsmall hn

/-- Every interval between consecutive shifted triangular numbers contains a prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧
    1 + n * (n + 1) / 2 < p ∧ p ≤ 1 + (n + 1) * (n + 2) / 2

/-- A lower estimate on the logarithmically weighted prime count.
This is the global counting input, with no requirement on primes in individual gaps. -/
def H2 : Prop :=
  ∀ n : ℕ, 64 ≤ n → (n + 1 : ℝ) / 3 + 2 ≤ (a n : ℝ) * Real.log (a n) / (n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262439.main := by
  intro hgap hlarge
  have hinc (n : ℕ) (hn : 1 ≤ n) : a n < a (n + 1) := by
    obtain ⟨p, hp, hlo, hhi⟩ := hgap n hn
    have hpHi : p < 1 + (n + 1) * (n + 1 + 1) / 2 + 1 := by
      rw [show n + 1 + 1 = n + 2 by omega]
      omega
    unfold a Nat.primeCounting Nat.primeCounting'
    exact (Nat.count_monotone Nat.Prime (show 1 + n * (n + 1) / 2 + 1 ≤ p by omega)).trans_lt
      (Nat.count_strict_mono hp hpHi)
  refine ⟨hinc, ?_⟩
  intro n hn
  by_cases hsmall : n < 64
  · exact rootsAtSmallIndex n hn hsmall
  · have hbound := primeCountIncrement n hn
    have hbound' : 6 * (a (n + 1) : ℝ) ≤ 6 * (a n : ℝ) + 2 * (n + 1 : ℝ) + 12 := by
      exact_mod_cast hbound
    have hdiff : (a (n + 1) : ℝ) - (a n : ℝ) ≤ (n + 1 : ℝ) / 3 + 2 := by linarith
    have hapos : 0 < a n := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hle := Nat.primeCounting_eq_zero_iff.mp (show Nat.primeCounting (1 + n * (n + 1) / 2) = 0 from hz)
      have hmul : 2 ≤ n * (n + 1) := by nlinarith
      omega
    have hstrict : (a n : ℝ) < (a (n + 1) : ℝ) := by exact_mod_cast hinc n (by omega)
    have hap : 0 < (a n : ℝ) := by exact_mod_cast hapos
    exact root_lt_of_logarithmic_increment hap (hap.trans hstrict) (by omega)
      (.inl hstrict.ne) (hdiff.trans (hlarge n (by omega)))

end OMA.R_oeis_a262439_R1

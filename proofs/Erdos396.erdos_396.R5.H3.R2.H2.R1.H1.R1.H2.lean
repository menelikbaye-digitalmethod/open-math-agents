import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2_H2_R1_H1_R1

-- Step Erdos396.erdos_396.R5.H3.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R5.H3.R2.H2.R1.H1.R1
-- Credit: @erickxsan

open Finset

namespace OMA.PrimeSum396

private lemma square_le_two_pow (d : ℕ) (hd : 4 ≤ d) : d ^ 2 ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ (2 : ℕ)]
    nlinarith [Nat.mul_le_mul_right d hd]

private lemma exponent_budget (A l q : ℕ) (hl : 16 * A + 12 ≤ l) :
    (l + 1) * (A * (2 * q / 2 ^ ((l - 1) / 2))) ≤ q := by
  let d := (l - 1) / 2
  have hd : 8 * A + 4 ≤ d := by dsimp [d]; omega
  have hl' : l + 1 ≤ 2 * d + 3 := by dsimp [d]; omega
  have hscale : 2 * A * (l + 1) ≤ 2 ^ d := by
    apply le_trans _ (square_le_two_pow d (by omega))
    calc
      2 * A * (l + 1) ≤ 2 * A * (2 * d + 3) := Nat.mul_le_mul_left _ hl'
      _ ≤ d ^ 2 := by nlinarith [Nat.mul_le_mul_right d hd, Nat.mul_le_mul_left A (show 3 ≤ d by omega)]
  have h := Nat.mul_le_mul_right (2 * q / 2 ^ d) hscale
  have hdiv := Nat.div_mul_le_self (2 * q) (2 ^ d)
  change (l + 1) * (A * (2 * q / 2 ^ d)) ≤ q
  nlinarith only [h, hdiv]

private lemma div_le_multiplicity (X p : ℕ) (hp : p.Prime) :
    X / p ≤ X.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b := Nat.log p X + 2) (by omega)]
  simpa using (Finset.single_le_sum (f := fun i => X / p ^ i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log p X + 2) by simp))

theorem bound (A : ℕ) : ∃ r ≥ 1, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    A * (∑ p ∈ (Icc 2 X).filter (fun p => p.Prime ∧ p ^ r ≤ X),
      (2 * (X / p)) / 2 ^ ((Nat.log p X - 1) / 2)) ≤ X := by
  refine ⟨16 * A + 12, by omega, 2, ?_⟩
  intro X hX
  let S := (Icc 2 X).filter (fun p => p.Prime ∧ p ^ (16 * A + 12) ≤ X)
  let b := fun p => (2 * (X / p)) / 2 ^ ((Nat.log p X - 1) / 2)
  change A * (∑ p ∈ S, b p) ≤ X
  have hsub : S ⊆ X.factorial.primeFactors := by
    intro p hp
    obtain ⟨hm, hprime, _⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, Nat.dvd_factorial hprime.pos (mem_Icc.mp hm).2,
      Nat.factorial_ne_zero X⟩
  apply (Nat.pow_le_pow_iff_right (by omega : 1 < X)).mp
  calc
    X ^ (A * ∑ p ∈ S, b p) = ∏ p ∈ S, X ^ (A * b p) := by
      rw [Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ p ∈ S, p ^ X.factorial.factorization p := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      obtain ⟨_, hprime, hpow⟩ := mem_filter.mp hp
      let l := Nat.log p X
      have hl := Nat.le_log_of_pow_le hprime.one_lt hpow
      calc
        X ^ (A * b p) ≤ (p ^ (l + 1)) ^ (A * b p) :=
          Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self hprime.one_lt X).le _
        _ = p ^ ((l + 1) * (A * b p)) := (pow_mul ..).symm
        _ ≤ p ^ X.factorial.factorization p := Nat.pow_le_pow_right hprime.pos
          ((exponent_budget A l (X / p) hl).trans (div_le_multiplicity X p hprime))
    _ ≤ ∏ p ∈ X.factorial.primeFactors, p ^ X.factorial.factorization p := by
      apply Finset.prod_le_prod_of_subset_of_one_le hsub (fun _ _ => Nat.zero_le _)
      intro p hp _
      exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    _ = X.factorial := (Nat.prod_primeFactors_pow_factorization X.factorial_ne_zero).symm
    _ ≤ X ^ X := Nat.factorial_le_pow X

end OMA.PrimeSum396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R1_H1_R1.H2 := by
  exact OMA.PrimeSum396.bound

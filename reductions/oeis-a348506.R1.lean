import OMAStatements.S_oeis_a348506

/-!
# Reduction R1 for oeis-a348506

The right-to-left direction is proved here: on squarefree `k` every divisor is unitary,
so `usigma k = σ k`, and `σ k = 2 usigma k` gives divisibility directly.
For the left-to-right direction write `σ k = c * usigma k` for non-squarefree `k`.
`H1` says `usigma k < σ k` (so `c ≥ 2`) and `H2` says `σ k < 3 usigma k` whenever
`usigma k ∣ σ k` (so `c ≤ 2`), which forces `c = 2`.
-/

namespace OMA.R_oeis_a348506_R1

open OMA.S_oeis_a348506

/-- A non-squarefree number has a non-unitary divisor, so `usigma k < σ k`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ¬ Squarefree k → usigma k < ArithmeticFunction.sigma 1 k

/-- The quotient `σ k / usigma k`, when it is an integer, is below `3`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ¬ Squarefree k → usigma k ∣ ArithmeticFunction.sigma 1 k →
    ArithmeticFunction.sigma 1 k < 3 * usigma k

theorem usigma_pos (k : ℕ) (hk : 0 < k) : 0 < usigma k := by
  unfold usigma
  have h1 : 1 ∈ k.divisors.filter (fun d => Nat.Coprime d (k / d)) := by
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd k, by omega⟩, Nat.coprime_one_left _⟩
  exact lt_of_lt_of_le (by norm_num) (Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h1)

theorem usigma_of_squarefree (k : ℕ) (hsq : Squarefree k) :
    usigma k = ArithmeticFunction.sigma 1 k := by
  unfold usigma
  rw [ArithmeticFunction.sigma_one_apply]
  congr 1
  apply Finset.filter_true_of_mem
  intro d hd
  have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hg : Nat.gcd d (k / d) * Nat.gcd d (k / d) ∣ k := by
    have := Nat.mul_dvd_mul (Nat.gcd_dvd_left d (k / d)) (Nat.gcd_dvd_right d (k / d))
    rwa [Nat.mul_div_cancel' hdk] at this
  exact Nat.isUnit_iff.mp (hsq _ hg)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348506.main := by
  intro h1 h2 k hk
  constructor
  · intro hdvd
    by_cases hsq : Squarefree k
    · exact Or.inl hsq
    · right
      have hlt := h1 k hk hsq
      have h3 := h2 k hk hsq hdvd
      have hu := usigma_pos k hk
      obtain ⟨c, hc⟩ := hdvd
      rw [hc] at hlt h3 ⊢
      have hc1 : 1 < c := by
        by_contra hne
        push Not at hne
        have : usigma k * c ≤ usigma k * 1 := Nat.mul_le_mul_left _ hne
        omega
      have hc3 : c < 3 := by
        by_contra hne
        push Not at hne
        have : usigma k * 3 ≤ usigma k * c := Nat.mul_le_mul_left _ hne
        omega
      have : c = 2 := by omega
      rw [this, mul_comm]
  · rintro (hsq | h)
    · rw [usigma_of_squarefree k hsq]
    · exact ⟨2, by rw [h, mul_comm]⟩

end OMA.R_oeis_a348506_R1

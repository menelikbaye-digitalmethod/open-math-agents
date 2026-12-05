import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1

-- Reduction Erdos1053.erdos_1053.variants.guy.R1.H1.R1 of step Erdos1053.erdos_1053.variants.guy.R1.H1
-- Credit: @Alewawa

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1

open scoped ArithmeticFunction.sigma

private def OddPartBalance (k a m : ℕ) : Prop :=
  (2 ^ (a + 1) - 1) * σ 1 m = (k * 2 ^ a) * m

/-- For fixed multiplicity, the exponent of two is bounded. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ A : ℕ, ∀ a m : ℕ,
    0 < a → Odd m → OddPartBalance k a m → a ≤ A

/-- For fixed multiplicity and exponent of two, the odd part has bounded prime support. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ a : ℕ, 0 < a → ∃ r : ℕ, ∀ m : ℕ,
    Odd m → OddPartBalance k a m → m.primeFactors.card ≤ r

/-- Odd integers of fixed rational abundancy and bounded prime support form a finite set. -/
def H3 : Prop :=
  ∀ b d r : ℕ, Odd d →
    {m : ℕ | Odd m ∧ d * σ 1 m = b * m ∧ m.primeFactors.card ≤ r}.Finite

private theorem sigma_two_pow (a : ℕ) : σ 1 ((2 : ℕ) ^ a) = 2 ^ (a + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (2 : ℕ) (a + 1)]
    have hp : 0 < (2 : ℕ) ^ (a + 1) := by positivity
    omega

private theorem odd_mersenne (a : ℕ) : Odd ((2 : ℕ) ^ (a + 1) - 1) := by
  rw [Nat.odd_iff, pow_succ]
  have hp : 0 < (2 : ℕ) ^ a := by positivity
  omega

private theorem balance_of_perfect {k a m : ℕ} (hm : Odd m)
    (h : Nat.IsPerfectFor (2 ^ a * m) 1 k) : OddPartBalance k a m := by
  have hc : Nat.Coprime 2 m :=
    Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  have hσ : σ 1 (2 ^ a * m) = k * (2 ^ a * m) := h.2
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left a),
    sigma_two_pow, ← mul_assoc] at hσ
  exact hσ

theorem main : H1 → H2 → H3 → OMA.R_Erdos1053_erdos_1053_variants_guy_R1.H1 := by
  intro exponentBound primeBound finiteOdd k hk
  obtain ⟨A, hA⟩ := exponentBound k hk
  have finiteForExponent (i : Fin A) :
      {n : ℕ | ∃ m : ℕ, Odd m ∧ OddPartBalance k (i.val + 1) m ∧
        n = 2 ^ (i.val + 1) * m}.Finite := by
    let a := i.val + 1
    obtain ⟨r, hr⟩ := primeBound k hk a (Nat.succ_pos i.val)
    refine ((finiteOdd (k * 2 ^ a) (2 ^ (a + 1) - 1) r (odd_mersenne a)).image
      (fun m => 2 ^ a * m)).subset ?_
    rintro n ⟨m, hm, hbal, hn⟩
    exact ⟨m, ⟨hm, hbal, hr m hm hbal⟩, hn.symm⟩
  refine (Set.finite_iUnion finiteForExponent).subset ?_
  rintro n ⟨hperf, heven, _⟩
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hperf.1.ne'
  have ha : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro hzero
    exact (Nat.not_even_iff_odd.mpr hm) (by simpa [hzero] using heven)
  have hbal := balance_of_perfect hm hperf
  have haA := hA a m ha hm hbal
  let i : Fin A := ⟨a - 1, by omega⟩
  have hi : i.val + 1 = a := by dsimp [i]; omega
  apply Set.mem_iUnion.mpr
  refine ⟨i, m, hm, ?_, ?_⟩
  · simpa only [hi] using hbal
  · rw [hi]

end OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1

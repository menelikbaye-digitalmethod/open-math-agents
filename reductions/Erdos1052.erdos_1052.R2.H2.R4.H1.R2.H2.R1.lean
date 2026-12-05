import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R2

/-! Reduce finiteness to a gap for divisor sums and a bound on the number of prime factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R2_H2_R1

/- For squarefree integers with at most r prime factors, the products
of the factors (1 + 1/p) have a gap below each positive rational.
Indeed, an infinite sequence approaching from below would, after fixing
the length and taking a subsequence, have every ordered prime coordinate
nondecreasing. The products on that subsequence are nonincreasing. -/
def H1 : Prop :=
  ∀ A B r : ℕ, 0 < A → 0 < B → ∃ C : ℕ, ∀ s : ℕ,
    Squarefree s → s.primeFactors.card ≤ r →
    let u := B * (∑ j ∈ s.divisors, j)
    u < A*s → u ≤ C * (A*s - u)

/- The arithmetic question is whether each represented index has a
representative with uniformly few prime factors for the fixed coefficients.
The representative may differ from the original solution. -/
def H2 : Prop :=
  ∀ A B : ℕ, 0 < A → 0 < B → ∃ r : ℕ, ∀ k s : ℕ,
    let t := 2^(2^k : ℕ)
    Odd s → Squarefree s →
    (t+1) * (B * (∑ j ∈ s.divisors, j)) = t * (A*s) →
    ∃ w : ℕ, Odd w ∧ Squarefree w ∧ w.primeFactors.card ≤ r ∧
      (t+1) * (B * (∑ j ∈ w.divisors, j)) = t * (A*w)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R2.H2 := by
  intro gap small A B hA hB
  obtain ⟨r, hr⟩ := small A B hA hB
  obtain ⟨C, hC⟩ := gap A B r hA hB
  apply (Finset.range (C+1)).finite_toSet.subset
  rintro k ⟨s, hs, hf, eqn⟩
  let t : ℕ := 2^(2^k : ℕ)
  obtain ⟨w, hw, hfw, count, balance⟩ := hr k s hs hf (by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using eqn)
  let u := B * (∑ j ∈ w.divisors, j)
  change (t+1)*u = t*(A*w) at balance
  have hwpos : 0 < w := by obtain ⟨a,ha⟩ := hw; omega
  have hu : 0 < u := by
    apply Nat.mul_pos hB
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨w, Nat.mem_divisors.mpr
      ⟨dvd_refl _, hwpos.ne'⟩, hwpos⟩
  have lt : u < A*w := by
    by_contra! hn
    have := Nat.mul_le_mul_left t hn
    rw [add_mul, one_mul] at balance
    omega
  have bound : u ≤ C * (A*w-u) := hC w hfw count lt
  have split : t * (A*w-u) = u := by
    rw [Nat.mul_sub, ← balance, add_mul, one_mul]
    omega
  have htC := Nat.le_of_mul_le_mul_right (split.le.trans bound) (Nat.sub_pos_of_lt lt)
  have hk : k < 2^k := Nat.lt_two_pow_self
  have he : 2^k < 2^(2^k : ℕ) := Nat.lt_two_pow_self
  change 2^(2^k : ℕ) ≤ C at htC
  exact Finset.mem_range.mpr (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R2_H2_R1

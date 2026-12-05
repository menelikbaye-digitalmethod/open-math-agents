import OMAStatements.S_oeis_a069056

-- Reduction oeis-a069056.R1 of A069056: Numbers k such that Sum_{d|k} d^2*mu(d) divides k^2.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a069056_R1

open ArithmeticFunction

/-- Remaining case 1: `n = 2 m` with `m > 1` odd (so `n ≡ 2 mod 4` and `n` is not a power of 2). -/
def H1 : Prop :=
  ∀ c n : ℕ, 2 < c → 1 < n → n % 4 = 2 → (∀ k : ℕ, n ≠ 2 ^ k) →
    ¬ (OMA.S_oeis_a069056.S c n ∣ (n : ℤ) ^ c)

/-- Remaining case 2: `4 ∣ n` and `n` is not a power of 2. -/
def H2 : Prop :=
  ∀ c n : ℕ, 2 < c → 1 < n → 4 ∣ n → (∀ k : ℕ, n ≠ 2 ^ k) →
    ¬ (OMA.S_oeis_a069056.S c n ∣ (n : ℤ) ^ c)

/-- `∑_{d ∣ n} μ(d) = 0` for `n > 1`. -/
lemma sum_moebius_eq_zero {n : ℕ} (hn : 1 < n) :
    ∑ d ∈ n.divisors, (moebius d : ℤ) = 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply] at h
  rw [h, one_apply_ne (by omega)]

/-- For odd `n > 1`, the sum `S c n` is even. -/
lemma two_dvd_S {c n : ℕ} (hn : 1 < n) (hodd : n % 2 = 1) :
    (2 : ℤ) ∣ OMA.S_oeis_a069056.S c n := by
  have key : OMA.S_oeis_a069056.S c n =
      ∑ d ∈ n.divisors, (((d : ℤ) ^ c - 1) * moebius d) +
        ∑ d ∈ n.divisors, (moebius d : ℤ) := by
    unfold OMA.S_oeis_a069056.S
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun d _ => by ring)
  rw [key, sum_moebius_eq_zero hn, add_zero]
  refine Finset.dvd_sum (fun d hd => ?_)
  apply Dvd.dvd.mul_right
  have hdodd : Odd d := Odd.of_dvd_nat (Nat.odd_iff.mpr hodd) (Nat.dvd_of_mem_divisors hd)
  have hz : Odd ((d : ℤ) ^ c) := (Int.odd_coe_nat d |>.mpr hdodd).pow
  obtain ⟨k, hk⟩ := hz
  exact ⟨k, by rw [hk]; ring⟩

/-- Proved family 1: every odd `n > 1`. -/
lemma odd_case {c n : ℕ} (hn : 1 < n) (hodd : n % 2 = 1) :
    ¬ (OMA.S_oeis_a069056.S c n ∣ (n : ℤ) ^ c) := by
  intro h
  have h2 : (2 : ℤ) ∣ (n : ℤ) ^ c := dvd_trans (two_dvd_S hn hodd) h
  have hno : Odd ((n : ℤ) ^ c) := (Int.odd_coe_nat n |>.mpr (Nat.odd_iff.mpr hodd)).pow
  exact (Int.not_even_iff_odd.mpr hno) (even_iff_two_dvd.mpr h2)

/-- `S c (2 ^ k) = 1 - 2 ^ c` for `k ≥ 1`. -/
lemma S_two_pow {c k : ℕ} (hk : 1 ≤ k) :
    OMA.S_oeis_a069056.S c (2 ^ k) = 1 - 2 ^ c := by
  unfold OMA.S_oeis_a069056.S
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∀ i ∈ Finset.range j,
      (((2 ^ (i + 1 + 1) : ℕ) : ℤ)) ^ c * moebius (2 ^ (i + 1 + 1)) = 0 := by
    intro i _
    rw [moebius_apply_prime_pow Nat.prime_two (by omega)]
    simp
  rw [Finset.sum_eq_zero hz, moebius_apply_prime_pow Nat.prime_two (by omega)]
  simp
  ring

/-- Proved family 2: every power of two `n = 2 ^ k`, `k ≥ 1`. -/
lemma two_pow_case {c k : ℕ} (hc : 2 < c) (hk : 1 ≤ k) :
    ¬ (OMA.S_oeis_a069056.S c (2 ^ k) ∣ (((2 ^ k : ℕ) : ℤ)) ^ c) := by
  rw [S_two_pow hk]
  intro h
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 3 := ⟨c - 3, by omega⟩
  have hcop : IsCoprime (1 - (2 : ℤ) ^ (c' + 3)) 2 :=
    ⟨1, 2 ^ (c' + 2), by ring⟩
  have hcop2 : IsCoprime (1 - (2 : ℤ) ^ (c' + 3)) ((2 : ℤ) ^ (k * (c' + 3))) :=
    hcop.pow_right
  have h' : (1 - (2 : ℤ) ^ (c' + 3)) ∣ (2 : ℤ) ^ (k * (c' + 3)) := by
    have e : (((2 ^ k : ℕ) : ℤ)) ^ (c' + 3) = (2 : ℤ) ^ (k * (c' + 3)) := by
      push_cast
      rw [← pow_mul]
    rw [← e]
    exact h
  have hu : IsUnit (1 - (2 : ℤ) ^ (c' + 3)) := hcop2.isUnit_of_dvd' dvd_rfl h'
  have hpos : (0 : ℤ) < 2 ^ c' := by positivity
  have e8 : (2 : ℤ) ^ (c' + 3) = 8 * 2 ^ c' := by ring
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> rw [e8] at h1 <;> linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069056.main := by
  intro h1 h2 c n hc hn
  rcases Nat.even_or_odd n with he | ho
  · have he' : n % 2 = 0 := Nat.even_iff.mp he
    by_cases hp : ∃ k : ℕ, n = 2 ^ k
    · obtain ⟨k, rfl⟩ := hp
      have hk : 1 ≤ k := by
        rcases k with _ | k
        · simp at hn
        · omega
      exact two_pow_case hc hk
    · simp only [not_exists] at hp
      rcases (by omega : n % 4 = 2 ∨ 4 ∣ n) with h | h
      · exact h1 c n hc hn h hp
      · exact h2 c n hc hn h hp
  · exact odd_case hn (Nat.odd_iff.mp ho)

end OMA.R_oeis_a069056_R1

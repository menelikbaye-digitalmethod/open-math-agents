import OMAStatements.S_oeis_a061652

-- Reduction oeis-a061652.R1 of A061652: Even superperfect numbers: 2^(p-1) where 2^p-1 is a Mersenne prime (A000668).
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here (Kanold-type structure theorem): an odd k with sigma(k) even is never
-- superperfect. Write sigma(k) = 2^a * u with u odd, a >= 1, and M = sigma(2^a) = 2^(a+1) - 1.
-- Then sigma(sigma(k)) = M * sigma(u) = 2k, so the odd number M divides k, say k = M * t.
-- The divisors t and k of k give sigma(k) >= k + t, hence 2^a * (2k) = (M + 1) * k <= M * 2^a * u,
-- so 2k <= M * u. If u > 1 then sigma(u) >= u + 1 gives 2k = M * sigma(u) > M * u, a
-- contradiction; if u = 1 then 2k = M is odd, a contradiction.
-- For odd k, sigma(k) is odd exactly when k is a perfect square, so this is the classical fact
-- that an odd superperfect number must be a square. Left open: the odd k with sigma(k) odd,
-- split by divisibility by 3.

namespace OMA.R_oeis_a061652_R1

/-- No odd multiple of 3 with odd `sigma(k)` satisfies `sigma(sigma(k)) = 2k`. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → Odd (ArithmeticFunction.sigma 1 k) → 3 ∣ k →
    ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 k) ≠ 2 * k

/-- No odd `k` prime to 3 with odd `sigma(k)` satisfies `sigma(sigma(k)) = 2k`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → Odd (ArithmeticFunction.sigma 1 k) → ¬ 3 ∣ k →
    ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 k) ≠ 2 * k

lemma geom2 (a : ℕ) : (∑ i ∈ Finset.range (a + 1), 2 ^ i) + 1 = 2 ^ (a + 1) := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (n + 1)]
    linarith

lemma sigma_ge_pair (n d : ℕ) (hn : n ≠ 0) (hd : d ∣ n) (hne : d ≠ n) :
    d + n ≤ ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]
  have hsub : ({d, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨hd, hn⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, hn⟩
  calc d + n = ∑ x ∈ ({d, n} : Finset ℕ), x := by rw [Finset.sum_pair hne]
    _ ≤ ∑ x ∈ n.divisors, x := Finset.sum_le_sum_of_subset hsub

lemma even_sigma_case (k : ℕ) (hk : Odd k) (he : Even (ArithmeticFunction.sigma 1 k))
    (hs : ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 k) = 2 * k) : False := by
  have hk0 : k ≠ 0 := by
    obtain ⟨c, hc⟩ := hk
    omega
  have hm0 : ArithmeticFunction.sigma 1 k ≠ 0 := by
    intro h
    rw [h, ArithmeticFunction.map_zero] at hs
    omega
  obtain ⟨a, u, hu, hmu⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have ha : a ≠ 0 := by
    rintro rfl
    rw [hmu, pow_zero, one_mul] at he
    exact (Nat.not_even_iff_odd.mpr hu) he
  have hM : ArithmeticFunction.sigma 1 (2 ^ a) + 1 = 2 * 2 ^ a := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    have := geom2 a
    rw [pow_succ] at this
    linarith
  have hcop : Nat.Coprime (2 ^ a) u := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    obtain ⟨c, rfl⟩ := hu
    omega
  have hmul : ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 k) =
      ArithmeticFunction.sigma 1 (2 ^ a) * ArithmeticFunction.sigma 1 u := by
    rw [hmu]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  generalize hMdef : ArithmeticFunction.sigma 1 (2 ^ a) = M at hM hmul
  have h2k : M * ArithmeticFunction.sigma 1 u = 2 * k := by rw [← hmul, hs]
  have hpa : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr ha)
  have hMk : M ∣ k := by
    have h1 : M ∣ k * 2 := ⟨ArithmeticFunction.sigma 1 u, by rw [mul_comm k 2, ← h2k]⟩
    have h2 : ¬ 2 ∣ M := by omega
    exact Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2)) h1
  obtain ⟨t, ht⟩ := hMk
  have htk : t ≠ k := by
    intro h
    rw [h] at ht
    have h3 : M * k = 1 * k := by linarith
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk0) h3
    omega
  have hσk := sigma_ge_pair k t hk0 ⟨M, by rw [ht, mul_comm]⟩ htk
  rw [hmu] at hσk
  by_cases hu1 : u = 1
  · subst hu1
    have h1 : ArithmeticFunction.sigma 1 1 = 1 := ArithmeticFunction.isMultiplicative_sigma.map_one
    rw [h1, mul_one] at h2k
    omega
  · have hu2 : 2 ≤ u := by
      obtain ⟨c, rfl⟩ := hu
      omega
    have hσu := sigma_ge_pair u 1 (by omega) (one_dvd u) (by omega)
    have e1 : 2 ^ a * (2 * k) ≤ 2 ^ a * (M * u) := by
      calc 2 ^ a * (2 * k) = (M + 1) * k := by rw [hM]; ring
        _ = M * t + M * k := by rw [← ht]; ring
        _ = M * (t + k) := by ring
        _ ≤ M * (2 ^ a * u) := Nat.mul_le_mul_left M hσk
        _ = 2 ^ a * (M * u) := by ring
    have e2 : 2 * k ≤ M * u := Nat.le_of_mul_le_mul_left e1 (by positivity)
    have e3 : M * (1 + u) ≤ M * ArithmeticFunction.sigma 1 u := Nat.mul_le_mul_left M hσu
    have hM1 : 1 ≤ M := by omega
    nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a061652.main := by
  intro h1 h2 hex
  obtain ⟨k, hk, hsp⟩ := hex
  unfold OMA.S_oeis_a061652.IsSuperperfect at hsp
  have hs : ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 k) = 2 * k := hsp.2
  rcases Nat.even_or_odd (ArithmeticFunction.sigma 1 k) with he | ho
  · exact even_sigma_case k hk he hs
  · by_cases h3 : 3 ∣ k
    · exact h1 k hk ho h3 hs
    · exact h2 k hk ho h3 hs

end OMA.R_oeis_a061652_R1

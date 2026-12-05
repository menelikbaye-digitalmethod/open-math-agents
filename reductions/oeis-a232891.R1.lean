import OMAStatements.S_oeis_a232891
import Mathlib

-- Reduction oeis-a232891.R1 of A232891: Least positive integer m <= n^2/2 + 3 such that {k*prime(k): k = 1,...,m} contains a complete system of residues modulo n, or 0 if
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`H1` is part (i) of the conjecture (the residue covering), unchanged. `H2` is part (ii) for odd
prime exponents only: `n * prime(n) + 1` is never `x ^ q` with `q` an odd prime. No exception is
needed there, since `3 * 5 + 1 = 16` is not an odd prime power.

`main` proves the rest of part (ii):
* even exponents (`not_square`): with `p = prime(n) ≥ n + 1` and `n * p + 1 = y ^ 2`, `y = z + 2`,
  we get `n * p = (z + 1) * (z + 3)`, so `p ∣ z + 1` or `p ∣ z + 3`. In the first case
  `n ≥ z + 3 > p > n`. In the second case `z + 3 = p * u` and `n = (z + 1) * u`; `u ≥ 2` gives
  `n ≥ 4n`, and `u = 1` gives `prime(n) = n + 2`, which only holds for `n = 3`
  (`nth_prime_eq_add_two`);
* odd exponents `m > 1` reduce to the odd prime `q = minFac m`, since `x ^ m = (x ^ (m / q)) ^ q`.
-/

namespace OMA.R_oeis_a232891_R1

/-- Part (i): for every `n > 0` the values `k * prime(k)`, `1 ≤ k ≤ n^2/2 + 3`, cover every residue
modulo `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ n ^ 2 + 6 ∧
    (k * Nat.nth Nat.Prime (k - 1)) % n = r

/-- Part (ii) for odd prime exponents: `n * prime(n) + 1` is never `x ^ q` with `q` an odd
prime. -/
def H2 : Prop :=
  ∀ n x q : ℕ, 0 < n → q.Prime → q ≠ 2 → n * Nat.nth Nat.Prime (n - 1) + 1 ≠ x ^ q

/-- `prime(n) = n + 2` only for `n = 3`. -/
theorem nth_prime_eq_add_two {n : ℕ} (hn : 0 < n) (h : Nat.nth Nat.Prime (n - 1) = n + 2) :
    n = 3 := by
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · interval_cases n
    · simp [Nat.nth_prime_zero_eq_two] at h
    · simp [Nat.nth_prime_one_eq_three] at h
    · rfl
    · simp [Nat.nth_prime_three_eq_seven] at h
  · have hm := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).add_le_nat (n - 5) 4
    rw [Nat.nth_prime_four_eq_eleven, show n - 5 + 4 = n - 1 by omega, h] at hm
    omega

/-- `n * prime(n) + 1` is a square only for `n = 3`. -/
theorem not_square {n y : ℕ} (hn : 0 < n) (h3 : n ≠ 3) :
    n * Nat.nth Nat.Prime (n - 1) + 1 ≠ y ^ 2 := by
  intro h
  have hp : (Nat.nth Nat.Prime (n - 1)).Prime := Nat.prime_nth_prime (n - 1)
  have hpn : n + 1 ≤ Nat.nth Nat.Prime (n - 1) := by
    have := Nat.add_two_le_nth_prime (n - 1)
    omega
  have hpd := h3
  generalize hpdef : Nat.nth Nat.Prime (n - 1) = p at h hp hpn
  have hp0 : 0 < p := hp.pos
  have hy : 2 ≤ y := by
    by_contra hy
    push Not at hy
    have hnp : 1 ≤ n * p := Nat.mul_pos hn hp0
    interval_cases y <;> omega
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 2 := ⟨y - 2, by omega⟩
  have hfac : n * p = (z + 1) * (z + 3) := by
    have e : (z + 2) ^ 2 = (z + 1) * (z + 3) + 1 := by ring
    omega
  rcases (Nat.Prime.dvd_mul hp).mp (Dvd.intro n (by rw [mul_comm]; exact hfac) : p ∣ (z + 1) * (z + 3)) with
    hd | hd
  · obtain ⟨u, hu⟩ := hd
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · rw [h0, mul_zero] at hu; omega
      · exact h0
    have hn' : n = u * (z + 3) := by
      apply Nat.eq_of_mul_eq_mul_left hp0
      rw [mul_comm p n, hfac, hu]; ring
    have h1 : z + 3 ≤ n := by rw [hn']; exact Nat.le_mul_of_pos_left _ hu1
    have h2 : p ≤ z + 1 := by rw [hu]; exact Nat.le_mul_of_pos_right _ hu1
    omega
  · obtain ⟨u, hu⟩ := hd
    have hn' : n = (z + 1) * u := by
      apply Nat.eq_of_mul_eq_mul_left hp0
      rw [mul_comm p n, hfac, hu]; ring
    rcases u with _ | _ | u
    · rw [mul_zero] at hu; omega
    · have hpz : p = n + 2 := by simp only [zero_add, mul_one] at hu hn'; omega
      exact hpd (nth_prime_eq_add_two hn (hpdef.trans hpz))
    · have h1 : 2 * p ≤ z + 3 := by rw [hu]; nlinarith
      have h2 : 2 * (z + 1) ≤ n := by rw [hn']; nlinarith
      omega

/-- Part (ii), given its odd prime exponent case `H2`. -/
theorem part2 (h2 : H2) (n : ℕ) (hn : 0 < n) (h3 : n ≠ 3) :
    ¬ ∃ x m : ℕ, 1 < m ∧ n * Nat.nth Nat.Prime (n - 1) + 1 = x ^ m := by
  rintro ⟨x, m, hm, h⟩
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
  · exact not_square hn h3 (h.trans (by ring) : _ = (x ^ k) ^ 2)
  · have hm1 : m ≠ 1 := by omega
    obtain ⟨q, hq, hqm⟩ : ∃ q, q.Prime ∧ q ∣ m := ⟨m.minFac, Nat.minFac_prime hm1, Nat.minFac_dvd m⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hqm)
    obtain ⟨t, rfl⟩ := hqm
    exact h2 n (x ^ t) q hn hq hq2 (by rw [h, pow_mul'])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232891.main := by
  intro h1 h2
  exact ⟨h1, fun n hn h3 => part2 h2 n hn h3⟩

end OMA.R_oeis_a232891_R1

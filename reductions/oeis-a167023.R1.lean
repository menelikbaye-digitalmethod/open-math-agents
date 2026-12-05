import OMAStatements.S_oeis_a167023

-- Reduction oeis-a167023.R1 of A167023: Fibonacci numbers where both neighbors are semiprimes.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Write `F = fib n` and `L m = fib (m - 1) + fib (m + 1)` (Lucas numbers). With `x = fib (2k)`,
`y = fib (2k + 1)` and Cassini's identity `y ^ 2 = x * y + x ^ 2 + 1` (proved here by induction),
every neighbor of a Fibonacci number factors:

* `fib (4k + 1) - 1 = fib (2k) * L (2k + 1)`,
* `fib (4k + 2) - 1 = fib (2k) * L (2k + 2)`,
* `fib (4k + 3) - 1 = fib (2k + 2) * L (2k + 1)`,
* `fib (4m + 4) + 1 = fib (2m + 1) * L (2m + 3)` and `fib (4m + 4) - 1 = fib (2m + 3) * L (2m + 1)`.

A semiprime `a * b` with `a, b > 1` forces `a` and `b` prime. Proved here, for `n ≥ 16`:
* `n ≢ 0 mod 4` is impossible: the factor `fib (2k)` or `fib (2k + 2)` is composite,
  because `fib d` divides `fib (2d)` (divisibility sequence).
* `n = 4m + 4` forces `fib (2m + 1)`, `fib (2m + 3)` and both Lucas cofactors to be prime;
  since `fib 3 = 2` divides `fib (3t)`, this forces `3 ∣ m + 1`, i.e. `n = 12j`;
  and `fib p` prime forces `p` prime, so `6j - 1`, `6j + 1` are twin primes, which also kills
  `j ≡ 1, 4 mod 5` (then `5` divides one of them).
* Finiteness then follows once the remaining cases `n = 12j` stop happening for large `j`.

Left open (split by `j mod 5`): for large `j`, the four numbers `fib (6j - 1)`, `fib (6j + 1)`,
`L (6j - 1)`, `L (6j + 1)` are never all prime.
-/

namespace OMA.R_oeis_a167023_R1

/-- For large `j ≡ 0 mod 5` with `6j ± 1` prime, `fib (6j ± 1)` and `L (6j ± 1)` are not all prime. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ j : ℕ, N ≤ j → j % 5 = 0 →
    (6 * j - 1).Prime → (6 * j + 1).Prime →
    (Nat.fib (6 * j - 1)).Prime → (Nat.fib (6 * j + 1)).Prime →
    (Nat.fib (6 * j - 2) + Nat.fib (6 * j)).Prime →
    ¬ (Nat.fib (6 * j) + Nat.fib (6 * j + 2)).Prime

/-- For large `j ≡ 2, 3 mod 5` with `6j ± 1` prime, `fib (6j ± 1)` and `L (6j ± 1)` are not all
prime. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ j : ℕ, N ≤ j → (j % 5 = 2 ∨ j % 5 = 3) →
    (6 * j - 1).Prime → (6 * j + 1).Prime →
    (Nat.fib (6 * j - 1)).Prime → (Nat.fib (6 * j + 1)).Prime →
    (Nat.fib (6 * j - 2) + Nat.fib (6 * j)).Prime →
    ¬ (Nat.fib (6 * j) + Nat.fib (6 * j + 2)).Prime

lemma fib_eq {a b : ℕ} (h : a = b) : Nat.fib a = Nat.fib b := congrArg Nat.fib h

/-- A semiprime product of two factors above `1` has both factors prime. -/
lemma semi_mul {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (h : ArithmeticFunction.cardFactors (a * b) = 2) : a.Prime ∧ b.Prime := by
  rw [ArithmeticFunction.cardFactors_mul (by omega) (by omega)] at h
  have h1 := ArithmeticFunction.cardFactors_pos_iff_one_lt.2 ha
  have h2 := ArithmeticFunction.cardFactors_pos_iff_one_lt.2 hb
  exact ⟨ArithmeticFunction.cardFactors_eq_one_iff_prime.1 (by omega),
    ArithmeticFunction.cardFactors_eq_one_iff_prime.1 (by omega)⟩

lemma fib_two_le {d : ℕ} (hd : 3 ≤ d) : 2 ≤ Nat.fib d := by
  have h := Nat.fib_mono hd
  have h3 : Nat.fib 3 = 2 := rfl
  omega

/-- `fib m` is not prime when some `d ≥ 3` properly divides `m`. -/
lemma fib_not_prime {d m : ℕ} (hd : 3 ≤ d) (hdm : d ∣ m) (hlt : d < m) :
    ¬ (Nat.fib m).Prime := by
  intro hp
  have h1 := fib_two_le hd
  have h2 : Nat.fib d < Nat.fib m := (Nat.fib_lt_fib (by omega)).2 hlt
  rcases hp.eq_one_or_self_of_dvd _ (Nat.fib_dvd d m hdm) with h | h <;> omega

/-- For odd `p ≥ 3`, `fib p` prime forces `p` prime. -/
lemma idx_prime (p : ℕ) (hp3 : 3 ≤ p) (hodd : p % 2 = 1) (hf : (Nat.fib p).Prime) : p.Prime := by
  by_contra hnp
  have hlt := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ p)).1 hnp
  have hdvd := Nat.minFac_dvd p
  have h2 := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have hne : p.minFac ≠ 2 := by
    intro h
    rw [h] at hdvd
    omega
  exact fib_not_prime (by omega) hdvd hlt hf

/-- Cassini's identity at even index, in `ℕ`. -/
lemma cassini (k : ℕ) :
    Nat.fib (2 * k + 1) ^ 2 = Nat.fib (2 * k) * Nat.fib (2 * k + 1) + Nat.fib (2 * k) ^ 2 + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fib_eq (show 2 * (k + 1) + 1 = 2 * k + 3 by ring),
      fib_eq (show 2 * (k + 1) = 2 * k + 2 by ring)]
    have f2 : Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) :=
      @Nat.fib_add_two (2 * k)
    have f3 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
      rw [fib_eq (show 2 * k + 3 = 2 * k + 1 + 2 by ring), @Nat.fib_add_two (2 * k + 1),
        fib_eq (show 2 * k + 1 + 1 = 2 * k + 2 by ring)]
    rw [f3, f2]
    nlinarith [ih]

lemma quad (k : ℕ) :
    Nat.fib (4 * k + 1) = Nat.fib (2 * k + 1) ^ 2 + Nat.fib (2 * k) ^ 2 ∧
    Nat.fib (4 * k + 2) = Nat.fib (2 * k) * Nat.fib (2 * k + 1) +
      Nat.fib (2 * k + 1) * (Nat.fib (2 * k) + Nat.fib (2 * k + 1)) ∧
    Nat.fib (4 * k + 3) = Nat.fib (4 * k + 1) + Nat.fib (4 * k + 2) ∧
    Nat.fib (4 * k + 4) = Nat.fib (4 * k + 2) + Nat.fib (4 * k + 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fib_eq (show 4 * k + 1 = 2 * (2 * k) + 1 by ring)]
    exact Nat.fib_two_mul_add_one (2 * k)
  · rw [fib_eq (show 4 * k + 2 = 2 * k + (2 * k + 1) + 1 by ring), Nat.fib_add (2 * k) (2 * k + 1),
      fib_eq (show 2 * k + 1 + 1 = 2 * k + 2 by ring), @Nat.fib_add_two (2 * k)]
  · rw [fib_eq (show 4 * k + 3 = 4 * k + 1 + 2 by ring), @Nat.fib_add_two (4 * k + 1),
      fib_eq (show 4 * k + 1 + 1 = 4 * k + 2 by ring)]
  · rw [fib_eq (show 4 * k + 4 = 4 * k + 2 + 2 by ring), @Nat.fib_add_two (4 * k + 2),
      fib_eq (show 4 * k + 2 + 1 = 4 * k + 3 by ring)]

lemma case1 (k : ℕ) :
    Nat.fib (4 * k + 1) - 1 = Nat.fib (2 * k) * (2 * Nat.fib (2 * k) + Nat.fib (2 * k + 1)) := by
  have h : Nat.fib (4 * k + 1) =
      Nat.fib (2 * k) * (2 * Nat.fib (2 * k) + Nat.fib (2 * k + 1)) + 1 := by
    rw [(quad k).1]
    nlinarith [cassini k]
  rw [h, Nat.add_sub_cancel]

lemma case2 (k : ℕ) :
    Nat.fib (4 * k + 2) - 1 = Nat.fib (2 * k) * (Nat.fib (2 * k) + 3 * Nat.fib (2 * k + 1)) := by
  have h : Nat.fib (4 * k + 2) =
      Nat.fib (2 * k) * (Nat.fib (2 * k) + 3 * Nat.fib (2 * k + 1)) + 1 := by
    rw [(quad k).2.1]
    nlinarith [cassini k]
  rw [h, Nat.add_sub_cancel]

lemma case3 (k : ℕ) :
    Nat.fib (4 * k + 3) - 1 =
      Nat.fib (2 * (k + 1)) * (2 * Nat.fib (2 * k) + Nat.fib (2 * k + 1)) := by
  obtain ⟨q1, q2, q3, _⟩ := quad k
  have f : Nat.fib (2 * (k + 1)) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := by
    rw [fib_eq (show 2 * (k + 1) = 2 * k + 2 by ring)]
    exact @Nat.fib_add_two (2 * k)
  have h : Nat.fib (4 * k + 3) =
      Nat.fib (2 * (k + 1)) * (2 * Nat.fib (2 * k) + Nat.fib (2 * k + 1)) + 1 := by
    rw [q3, q2, q1, f]
    nlinarith [cassini k]
  rw [h, Nat.add_sub_cancel]

lemma case0 (m : ℕ) :
    Nat.fib (4 * m + 4) + 1 =
      Nat.fib (2 * m + 1) * (Nat.fib (2 * m + 2) + Nat.fib (2 * m + 4)) ∧
    Nat.fib (4 * m + 4) - 1 = Nat.fib (2 * m + 3) * (Nat.fib (2 * m) + Nat.fib (2 * m + 2)) := by
  obtain ⟨q1, q2, q3, q4⟩ := quad m
  have c := cassini m
  have f2 : Nat.fib (2 * m + 2) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) :=
    @Nat.fib_add_two (2 * m)
  have f3 : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
    rw [fib_eq (show 2 * m + 3 = 2 * m + 1 + 2 by ring), @Nat.fib_add_two (2 * m + 1),
      fib_eq (show 2 * m + 1 + 1 = 2 * m + 2 by ring)]
  have f4 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
    rw [fib_eq (show 2 * m + 4 = 2 * m + 2 + 2 by ring), @Nat.fib_add_two (2 * m + 2),
      fib_eq (show 2 * m + 2 + 1 = 2 * m + 3 by ring)]
  have A : Nat.fib (4 * m + 4) =
      Nat.fib (2 * m + 3) * (Nat.fib (2 * m) + Nat.fib (2 * m + 2)) + 1 := by
    rw [q4, q3, q2, q1, f3, f2]
    nlinarith [c]
  refine ⟨?_, by rw [A, Nat.add_sub_cancel]⟩
  rw [q4, q3, q2, q1, f4, f3, f2]
  nlinarith [c]

/-- The structure theorem: for `n ≥ 16`, semiprime neighbors force `n = 12j` and four primes. -/
lemma reduce12 (n : ℕ) (hn : 16 ≤ n)
    (hs1 : ArithmeticFunction.cardFactors (Nat.fib n - 1) = 2)
    (hs2 : ArithmeticFunction.cardFactors (Nat.fib n + 1) = 2) :
    ∃ j, n = 12 * j ∧ 2 ≤ j ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime ∧
      (Nat.fib (6 * j - 1)).Prime ∧ (Nat.fib (6 * j + 1)).Prime ∧
      (Nat.fib (6 * j - 2) + Nat.fib (6 * j)).Prime ∧
      (Nat.fib (6 * j) + Nat.fib (6 * j + 2)).Prime := by
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 4 := ⟨n / 4 - 1, by omega⟩
    obtain ⟨e1, e2⟩ := case0 m
    rw [e1] at hs2
    rw [e2] at hs1
    have hz : 2 ≤ Nat.fib (2 * m + 1) := fib_two_le (by omega)
    have hz3 : 2 ≤ Nat.fib (2 * m + 3) := fib_two_le (by omega)
    have hw : 2 ≤ Nat.fib (2 * m) := fib_two_le (by omega)
    have hw2 : 2 ≤ Nat.fib (2 * m + 2) := fib_two_le (by omega)
    obtain ⟨pz, pL3⟩ := semi_mul (by omega) (by omega) hs2
    obtain ⟨pz3, pL1⟩ := semi_mul (by omega) (by omega) hs1
    have hm3 : m % 3 = 2 := by
      rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h3 | h3 | h3
      · exact absurd pz3 (fib_not_prime (d := 3) le_rfl (by omega) (by omega))
      · exact absurd pz (fib_not_prime (d := 3) le_rfl (by omega) (by omega))
      · exact h3
    obtain ⟨i, rfl⟩ : ∃ i, m = 3 * i + 2 := ⟨m / 3, by omega⟩
    refine ⟨i + 1, by ring, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show 6 * (i + 1) - 1 = 2 * (3 * i + 2) + 1 by omega]
      exact idx_prime _ (by omega) (by omega) pz
    · rw [show 6 * (i + 1) + 1 = 2 * (3 * i + 2) + 3 by omega]
      exact idx_prime _ (by omega) (by omega) pz3
    · rw [show 6 * (i + 1) - 1 = 2 * (3 * i + 2) + 1 by omega]
      exact pz
    · rw [show 6 * (i + 1) + 1 = 2 * (3 * i + 2) + 3 by omega]
      exact pz3
    · rw [show 6 * (i + 1) - 2 = 2 * (3 * i + 2) by omega,
        show 6 * (i + 1) = 2 * (3 * i + 2) + 2 by omega]
      exact pL1
    · rw [show 6 * (i + 1) + 2 = 2 * (3 * i + 2) + 4 by omega,
        show 6 * (i + 1) = 2 * (3 * i + 2) + 2 by omega]
      exact pL3
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    rw [case1 k] at hs1
    have hx : 2 ≤ Nat.fib (2 * k) := fib_two_le (by omega)
    exact fib_not_prime (d := k) (by omega) (dvd_mul_left k 2) (by omega)
      (semi_mul (by omega) (by omega) hs1).1
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
    rw [case2 k] at hs1
    have hx : 2 ≤ Nat.fib (2 * k) := fib_two_le (by omega)
    exact fib_not_prime (d := k) (by omega) (dvd_mul_left k 2) (by omega)
      (semi_mul (by omega) (by omega) hs1).1
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    rw [case3 k] at hs1
    have hx : 2 ≤ Nat.fib (2 * (k + 1)) := fib_two_le (by omega)
    have hx' : 2 ≤ Nat.fib (2 * k) := fib_two_le (by omega)
    exact fib_not_prime (d := k + 1) (by omega) (dvd_mul_left (k + 1) 2) (by omega)
      (semi_mul (by omega) (by omega) hs1).1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a167023.main := by
  rintro ⟨N1, hA⟩ ⟨N2, hB⟩
  refine (Set.finite_Iic (Nat.fib (12 * (N1 + N2 + 2)))).subset ?_
  rintro F ⟨⟨n, rfl⟩, hs1, hs2⟩
  rw [Set.mem_Iic]
  apply Nat.fib_mono
  by_contra hlt
  obtain ⟨j, rfl, hj, p1, p2, q1, q2, l1, l2⟩ := reduce12 n (by omega) hs1 hs2
  rcases (by omega : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4) with
    h | h | h | h | h
  · exact hA j (by omega) h p1 p2 q1 q2 l1 l2
  · rcases p1.eq_one_or_self_of_dvd 5 (by omega) with h' | h' <;> omega
  · exact hB j (by omega) (Or.inl h) p1 p2 q1 q2 l1 l2
  · exact hB j (by omega) (Or.inr h) p1 p2 q1 q2 l1 l2
  · rcases p2.eq_one_or_self_of_dvd 5 (by omega) with h' | h' <;> omega

end OMA.R_oeis_a167023_R1

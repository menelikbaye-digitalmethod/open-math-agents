import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R2.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R2.H1.R2.H2
-- Credit: @muhuuh

/-!
In this step the repeated prime `109815809` (first case) or `925697` (second case) has even exponent `e`,
and the only primes below 1899 dividing `n` are 2, 3, 5, 7, 19, 31, 223, 991, 1783.
If `e % (2 * d) = d`, then `w ^ d + 1` divides `w ^ e + 1`, which divides `2 * n` (`H1`), so every odd
prime factor of `w ^ d + 1` divides `n`. Small prime factors outside the list exclude these classes:
- `109815809`: d = 1, 2, 4, 8, 16, 32 by 13, 37, 17, 593, 257, 193, so `64 ∣ e`;
- `925697`: d = 1, 2, 4 by 41, 17, 233, so `8 ∣ e`.
`H2` is the step with these extra facts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2_H1_R2_H2_R1

/-- The unitary factor layer: if `e % (2 * d) = d` then `z ^ d + 1 ∣ 2 * n`. -/
def H1 : Prop :=
  ∀ n z d : ℕ, Erdos1052.IsUnitaryPerfect n → z.Prime → z ∣ n →
    n.factorization z % (2 * d) = d → z ^ d + 1 ∣ 2 * n

/-- The step with the extra divisibility of the exponent of the forced repeated prime. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    67280421310721 ^ 2 ∣ n → Even (n.factorization 67280421310721) → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n →
    (5 ∣ padicValNat 2 n → 286721 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (7 ∣ padicValNat 2 n → 1489153 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (13 ∣ padicValNat 2 n → 3329 ^ 2 ∣ n) →
    (17 ∣ padicValNat 2 n → 544001 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    ((n.factorization 67280421310721 % 1024 = 512 ∧ 109815809 ∈ S ∧
      Even (n.factorization 109815809) ∧ 64 ∣ n.factorization 109815809) ∨
      (n.factorization 67280421310721 % 4096 = 2048 ∧ 925697 ∈ S ∧
        Even (n.factorization 925697) ∧ 8 ∣ n.factorization 925697)) →
    4 ≤ S.card →
    padicValNat 2 n ≤ A

/-- An odd prime factor of `w ^ d + 1` divides `n` when `e % (2 * d) = d`. -/
theorem key (L : H1) {n w d c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hwp : w.Prime)
    (hwn : w ∣ n) (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ w ^ d + 1)
    (hl : n.factorization w % (2 * d) = d) : c ∣ n := by
  have h2n : c ∣ 2 * n := hcd.trans (L n w d hn hwp hwn hl)
  have hcop : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr hc2
  exact hcop.dvd_of_dvd_mul_left h2n

/-- A prime below 1899 outside the list cannot divide `n`. -/
theorem small {n : ℕ}
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (c : ℕ) (hc : c.Prime) (hcn : c ∣ n) (hlt : c < 1899)
    (hne : c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31 ∧ c ≠ 223 ∧ c ≠ 991 ∧ c ≠ 1783) :
    False := by
  obtain ⟨a, b, e, f, g, i, j, k, l⟩ := hne
  rcases hsmall c hc hcn hlt with h | h | h | h | h | h | h | h | h <;> contradiction

/-- The exponent of `109815809` is divisible by 64. -/
theorem sixtyfour (L : H1) {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hwS : 109815809 ∈ S) : 64 ∣ n.factorization 109815809 := by
  obtain ⟨hwp, -, hw2⟩ := (hS 109815809).1 hwS
  have hwn : 109815809 ∣ n := (dvd_pow_self 109815809 two_ne_zero).trans hw2
  by_contra hk
  have cases : n.factorization 109815809 % 2 = 1 ∨ n.factorization 109815809 % 4 = 2 ∨ n.factorization 109815809 % 8 = 4 ∨ n.factorization 109815809 % 16 = 8 ∨ n.factorization 109815809 % 32 = 16 ∨ n.factorization 109815809 % 64 = 32 := by omega
  rcases cases with h | h | h | h | h | h
  · exact small hsmall 13 (by norm_num)
      (key L (w := 109815809) (d := 1) hn hwp hwn (by norm_num) (by norm_num) (by norm_num) (by omega))
      (by norm_num) (by norm_num)
  · exact small hsmall 37 (by norm_num)
      (key L (w := 109815809) (d := 2) hn hwp hwn (by norm_num) (by norm_num) (by norm_num) (by omega))
      (by norm_num) (by norm_num)
  · exact small hsmall 17 (by norm_num)
      (key L (w := 109815809) (d := 4) hn hwp hwn (by norm_num) (by norm_num) (by norm_num) (by omega))
      (by norm_num) (by norm_num)
  · exact small hsmall 593 (by norm_num)
      (key L (w := 109815809) (d := 8) hn hwp hwn (by norm_num) (by norm_num) (by norm_num) (by omega))
      (by norm_num) (by norm_num)
  · exact small hsmall 257 (by norm_num)
      (key L (w := 109815809) (d := 16) hn hwp hwn (by norm_num) (by norm_num) (by norm_num) (by omega))
      (by norm_num) (by norm_num)
  · exact small hsmall 193 (by norm_num)
      (key L (w := 109815809) (d := 32) hn hwp hwn (by norm_num) (by norm_num) (by norm_num) (by omega))
      (by norm_num) (by norm_num)

/-- The exponent of `925697` is divisible by 8. -/
theorem eight (L : H1) {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hwS : 925697 ∈ S) : 8 ∣ n.factorization 925697 := by
  obtain ⟨hwp, -, hw2⟩ := (hS 925697).1 hwS
  have hwn : 925697 ∣ n := (dvd_pow_self 925697 two_ne_zero).trans hw2
  by_contra hk
  have cases : n.factorization 925697 % 2 = 1 ∨ n.factorization 925697 % 4 = 2 ∨ n.factorization 925697 % 8 = 4 := by omega
  rcases cases with h | h | h
  · exact small hsmall 41 (by norm_num)
      (key L (w := 925697) (d := 1) hn hwp hwn (by norm_num) (by norm_num) (by norm_num) (by omega))
      (by norm_num) (by norm_num)
  · exact small hsmall 17 (by norm_num)
      (key L (w := 925697) (d := 2) hn hwp hwn (by norm_num) (by norm_num) (by norm_num) (by omega))
      (by norm_num) (by norm_num)
  · exact small hsmall 233 (by norm_num)
      (key L (w := 925697) (d := 4) hn hwp hwn (by norm_num) (by norm_num) (by norm_num) (by omega))
      (by norm_num) (by norm_num)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2_H1_R2.H2 := by
  rintro L ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n hn hns S hS hsize hprod h4a h3 h5 h7 h19 hN h16a h64 h31 hsmall h223 h991 h1783
    h48 hlower hcard2 h128 h274177 hP hPeven hcard3 hn3 i5 i7 i13 i17 hcase hcard4
  have hcase' : (n.factorization 67280421310721 % 1024 = 512 ∧ 109815809 ∈ S ∧
      Even (n.factorization 109815809) ∧ 64 ∣ n.factorization 109815809) ∨
      (n.factorization 67280421310721 % 4096 = 2048 ∧ 925697 ∈ S ∧
        Even (n.factorization 925697) ∧ 8 ∣ n.factorization 925697) := by
    rcases hcase with ⟨x, m, e⟩ | ⟨x, m, e⟩
    · exact Or.inl ⟨x, m, e, sixtyfour L hn hS hsmall m⟩
    · exact Or.inr ⟨x, m, e, eight L hn hS hsmall m⟩
  exact hA n hn hns S hS hsize hprod h4a h3 h5 h7 h19 hN h16a h64 h31 hsmall h223 h991 h1783
    h48 hlower hcard2 h128 h274177 hP hPeven hcard3 hn3 i5 i7 i13 i17 hcase' hcard4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2_H1_R2_H2_R1

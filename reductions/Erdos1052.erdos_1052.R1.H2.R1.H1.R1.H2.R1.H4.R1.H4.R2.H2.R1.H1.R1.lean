import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H2.R1.H1.R1

The step is the branch where 11 is the only repeated odd prime of `n`; write `e = n.factorization 11`
(`8 ∣ e` by hypothesis) and `a = padicValNat 2 n` (`a % 4 = 2`). Every odd prime of `n` other than 11 is
simple, `5` has the single source `2 ^ a + 1`, and `3` has the single source `5 + 1`.

Proved here (no extra hypothesis), with the tools of the imported reductions: the 2-adic valuation of `e`
is not 3, 4, 5, 14 or 15. If `e % (2 * 2 ^ t) = 2 ^ t`, then `1 + 11 ^ (2 ^ t)` divides the unitary
factor `1 + 11 ^ e`, so each of its prime factors `q` (other than 2 and 11) is a simple prime of `n`, and
`q + 1` divides `2 * n`. In each case below `3 ∣ q + 1`, a second source of 3, which is impossible
(witnesses found by computer, checked here by `decide`):
t = 3: q = 17; t = 4: q = 51329; t = 5: q = 257; t = 14: q = 163841; t = 15: q = 65537.

`H1` is the case `e % 128 = 64` (2-adic valuation 6). `H2` is the case `128 ∣ e`, with the exclusions of the
valuations 14 and 15 added. The valuations 3, 4 and 5 are excluded in `main`. This mirrors the reduction of
the sibling step `..R2.H2.R1.H2` (sole repeated prime 19).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one
  one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- If `e % (2 * d) = d` and a prime `q ≠ 2, 5, 11` divides `1 + 11 ^ d`, then `q` is a simple prime of `n`
and `q + 1` is not a second source of 3. -/
theorem layer {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) (hl : n.factorization 11 % (2 * d) = d) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ≠ 5 → q ∣ 1 + 11 ^ d → ¬ 3 ∣ q + 1 := by
  have hz : Nat.Prime 11 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({11} : Finset ℕ))
  obtain ⟨_, _, uniq, _, _, _, kroot, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h5P : 5 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨⟨by decide, by decide, h5n, hn.2.ne'⟩, by decide⟩
  have lift : 1 + 11 ^ d ∣ 1 + 11 ^ n.factorization 11 := one_add_pow_dvd_of_odd_mul hl
  intro q hq hq2 hq11 hq5 hqd hb
  have hqP : q ∈ P := kroot q hq hq2 (by simpa using hq11) (hqd.trans lift)
  exact hq5 (uniq 3 (by decide) (by decide) (by simp) q hqP 5 h5P hb (by decide))

theorem ex3 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 16 ≠ 8 := fun hl =>
  layer (d := 8) hn hs h5n (by omega) 17 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem ex4 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 32 ≠ 16 := fun hl =>
  layer (d := 16) hn hs h5n (by omega) 51329 (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide)

theorem ex5 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 64 ≠ 32 := fun hl =>
  layer (d := 32) hn hs h5n (by omega) 257 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem ex14 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 32768 ≠ 16384 := fun hl =>
  layer (d := 16384) hn hs h5n (by omega) 163841 (by norm_num) (by decide) (by decide) (by decide)
    (by rw [show (16384 : ℕ) = 128 * 128 by norm_num, pow_mul]; decide) (by decide)

theorem ex15 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 65536 ≠ 32768 := fun hl =>
  layer (d := 32768) hn hs h5n (by omega) 65537 (by norm_num) (by decide) (by decide) (by decide)
    (by rw [show (32768 : ℕ) = 128 * 256 by norm_num, pow_mul]; decide) (by decide)

/-- The case where the 2-adic valuation of the exponent of 11 is exactly 6. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 128 = 64 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) →
    padicValNat 2 n ≤ A

/-- The case `128 ∣ e`, where the valuations 14 and 15 are already excluded. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    128 ∣ n.factorization 11 → n.factorization 11 % 32768 ≠ 16384 → n.factorization 11 % 65536 ≠ 32768 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hs he8 ha h20 h28 h3 h5 h7 h13 hr
  have k3 := ex3 hn hs h5
  have k4 := ex4 hn hs h5
  have k5 := ex5 hn hs h5
  have hcase : n.factorization 11 % 128 = 64 ∨ 128 ∣ n.factorization 11 := by
    clear * - he8 k3 k4 k5
    omega
  rcases hcase with hc | hc
  · exact le_trans (hA1 n hn hs hc ha h20 h28 h3 h5 h7 h13 hr) (le_max_left _ _)
  · exact le_trans (hA2 n hn hs hc (ex14 hn hs h5) (ex15 hn hs h5) ha h20 h28 h3 h5 h7 h13 hr)
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1

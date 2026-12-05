import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H2.R1.H2.R2

The step is the branch where 19 is the only repeated odd prime of `n`; write `e = n.factorization 19`
(`8 ∣ e` by hypothesis) and `a = padicValNat 2 n` (`a % 4 = 2`). Every odd prime of `n` other than 19 is
simple, `5` has the single source `2 ^ a + 1`, and `3` has the single source `5 + 1`.

Proved here (no extra hypothesis), with the tools of the imported reductions: the 2-adic valuation of `e`
is not 3, 5, 6, 7, 10, 11 or 14. If `e % (2 * 2 ^ t) = 2 ^ t`, then `1 + 19 ^ (2 ^ t)` divides the unitary
factor `1 + 19 ^ e`, so each of its prime factors `q` (other than 2 and 19) is a simple prime of `n`, and
`q + 1` divides `2 * n`. The explicit witnesses (found by computer, checked here by `decide`):
* t = 3: q = 563377, 101 ∣ q + 1, and 3 ∣ 101 + 1;
* t = 5: q = 151681, 149 ∣ q + 1, and 3 ∣ 149 + 1;
* t = 6: q = 36097, 18049 ∣ q + 1, and 5 ∣ 18049 + 1;
* t = 7: q = 257, 3 ∣ q + 1;
* t = 10: q = 18433, 13 ∣ q + 1, but 13 does not divide `n`;
* t = 11: q = 286721, 3 ∣ q + 1;
* t = 14: q = 65537, 3 ∣ q + 1.
A second source of 3 or of 5 is impossible (3 and 5 are simple), which gives the contradiction.
Note #263315 on this step describes the same kind of exclusion; these witnesses were computed independently.

`H1` is the case `e % 32 = 16` (2-adic valuation 4). `H2` is the case `32 ∣ e`, with the exclusions above
for valuations 5, 6, 7, 10, 11 and 14 added. Valuation 3 is excluded in `main`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one
  one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- If `e % (2 * d) = d` and a prime `q ≠ 2, 5, 19` divides `1 + 19 ^ d`, then `q` is a simple prime of `n`:
`q + 1` is not a second source of 3 or 5, `q ≠ 13`, and the same holds one step further for every odd prime
`s ≠ 19` dividing `q + 1`. -/
theorem layer {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19)
    (ha : padicValNat 2 n % 4 = 2) (h5n : 5 ∣ n) (h13n : ¬ 13 ∣ n)
    (hl : n.factorization 19 % (2 * d) = d) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 19 → q ≠ 5 → q ∣ 1 + 19 ^ d →
      ¬ 3 ∣ q + 1 ∧ ¬ 5 ∣ q + 1 ∧ q ≠ 13 ∧
      ∀ s : ℕ, s.Prime → s ≠ 2 → s ≠ 19 → s ∣ q + 1 →
        (s ≠ 5 → ¬ 3 ∣ s + 1) ∧ ¬ 5 ∣ s + 1 ∧ s ≠ 13 := by
  have hz : Nat.Prime 19 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({19} : Finset ℕ))
  obtain ⟨step, _, uniq, once, _, _, kroot, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h5P : 5 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨⟨by decide, by decide, h5n, hn.2.ne'⟩, by decide⟩
  have h5s : 5 ∣ 2 ^ padicValNat 2 n + 1 :=
    (by decide : 5 ∣ 2 ^ 2 + 1).trans
      (by simpa only [Nat.add_comm 1 _] using one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 2) ha)
  have bad3 (q : ℕ) (h : q ∈ P) (hb : 3 ∣ q + 1) : q = 5 :=
    uniq 3 (by decide) (by decide) (by simp) q h 5 h5P hb (by decide)
  have bad5 (q : ℕ) (h : q ∈ P) : ¬ 5 ∣ q + 1 :=
    once 5 (by decide) (by decide) (by simp) h5s q h
  have no13 (q : ℕ) (h : q ∈ P) : q ≠ 13 := by
    rintro rfl
    exact h13n (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2)
  have lift : 1 + 19 ^ d ∣ 1 + 19 ^ n.factorization 19 := one_add_pow_dvd_of_odd_mul hl
  intro q hq hq2 hq19 hq5 hqd
  have hqP : q ∈ P := kroot q hq hq2 (by simpa using hq19) (hqd.trans lift)
  refine ⟨fun hb => hq5 (bad3 q hqP hb), bad5 q hqP, no13 q hqP, ?_⟩
  intro s hsp hs2 hs19 hsd
  have hsP : s ∈ P := step s hsp hs2 (by simpa using hs19) q hqP hsd
  exact ⟨fun h5 hb => h5 (bad3 s hsP hb), bad5 s hsP, no13 s hsP⟩

theorem ex3 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19)
    (ha : padicValNat 2 n % 4 = 2) (h5n : 5 ∣ n) (h13n : ¬ 13 ∣ n) :
    n.factorization 19 % 16 ≠ 8 := by
  intro hl
  have L := layer (d := 8) hn hs ha h5n h13n (by omega) 563377 (by norm_num) (by decide) (by decide)
    (by decide) (by decide)
  exact (L.2.2.2 101 (by norm_num) (by decide) (by decide) (by decide)).1 (by decide) (by decide)

theorem ex5 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19)
    (ha : padicValNat 2 n % 4 = 2) (h5n : 5 ∣ n) (h13n : ¬ 13 ∣ n) :
    n.factorization 19 % 64 ≠ 32 := by
  intro hl
  have L := layer (d := 32) hn hs ha h5n h13n (by omega) 151681 (by norm_num) (by decide) (by decide)
    (by decide) (by decide)
  exact (L.2.2.2 149 (by norm_num) (by decide) (by decide) (by decide)).1 (by decide) (by decide)

theorem ex6 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19)
    (ha : padicValNat 2 n % 4 = 2) (h5n : 5 ∣ n) (h13n : ¬ 13 ∣ n) :
    n.factorization 19 % 128 ≠ 64 := by
  intro hl
  have L := layer (d := 64) hn hs ha h5n h13n (by omega) 36097 (by norm_num) (by decide) (by decide)
    (by decide) (by decide)
  exact (L.2.2.2 18049 (by norm_num) (by decide) (by decide) (by decide)).2.1 (by decide)

theorem ex7 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19)
    (ha : padicValNat 2 n % 4 = 2) (h5n : 5 ∣ n) (h13n : ¬ 13 ∣ n) :
    n.factorization 19 % 256 ≠ 128 := by
  intro hl
  have L := layer (d := 128) hn hs ha h5n h13n (by omega) 257 (by norm_num) (by decide) (by decide)
    (by decide) (by decide)
  exact L.1 (by decide)

theorem ex10 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19)
    (ha : padicValNat 2 n % 4 = 2) (h5n : 5 ∣ n) (h13n : ¬ 13 ∣ n) :
    n.factorization 19 % 2048 ≠ 1024 := by
  intro hl
  have L := layer (d := 1024) hn hs ha h5n h13n (by omega) 18433 (by norm_num) (by decide) (by decide)
    (by decide) (by rw [show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]; decide)
  exact (L.2.2.2 13 (by norm_num) (by decide) (by decide) (by decide)).2.2 rfl

theorem ex11 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19)
    (ha : padicValNat 2 n % 4 = 2) (h5n : 5 ∣ n) (h13n : ¬ 13 ∣ n) :
    n.factorization 19 % 4096 ≠ 2048 := by
  intro hl
  have L := layer (d := 2048) hn hs ha h5n h13n (by omega) 286721 (by norm_num) (by decide) (by decide)
    (by decide) (by rw [show (2048 : ℕ) = 128 * 16 by norm_num, pow_mul]; decide)
  exact L.1 (by decide)

theorem ex14 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19)
    (ha : padicValNat 2 n % 4 = 2) (h5n : 5 ∣ n) (h13n : ¬ 13 ∣ n) :
    n.factorization 19 % 32768 ≠ 16384 := by
  intro hl
  have L := layer (d := 16384) hn hs ha h5n h13n (by omega) 65537 (by norm_num) (by decide) (by decide)
    (by decide) (by rw [show (16384 : ℕ) = 128 * 128 by norm_num, pow_mul]; decide)
  exact L.1 (by decide)

/-- The case where the 2-adic valuation of the exponent of 19 is exactly 4. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 16 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) →
    padicValNat 2 n ≤ A

/-- The case `32 ∣ e`, where the valuations 5, 6, 7, 10, 11 and 14 are already excluded. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    32 ∣ n.factorization 19 → n.factorization 19 % 64 ≠ 32 → n.factorization 19 % 128 ≠ 64 →
    n.factorization 19 % 256 ≠ 128 → n.factorization 19 % 2048 ≠ 1024 →
    n.factorization 19 % 4096 ≠ 2048 → n.factorization 19 % 32768 ≠ 16384 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hs he8 ha h20 h28 h3 h5 h7 h13 hr
  have h16 := ex3 hn hs ha h5 h13
  have hcase : n.factorization 19 % 32 = 16 ∨ 32 ∣ n.factorization 19 := by
    clear * - he8 h16
    omega
  rcases hcase with hc | hc
  · exact le_trans (hA1 n hn hs hc ha h20 h28 h3 h5 h7 h13 hr) (le_max_left _ _)
  · exact le_trans (hA2 n hn hs hc (ex5 hn hs ha h5 h13) (ex6 hn hs ha h5 h13) (ex7 hn hs ha h5 h13)
      (ex10 hn hs ha h5 h13) (ex11 hn hs ha h5 h13) (ex14 hn hs ha h5 h13) ha h20 h28 h3 h5 h7 h13 hr)
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H2_R2

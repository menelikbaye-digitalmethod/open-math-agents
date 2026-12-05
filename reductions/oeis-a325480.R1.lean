import OMAStatements.S_oeis_a325480

-- Reduction oeis-a325480.R1 of A325480: largest run of n consecutive integers with at most n prime divisors.
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A325480 (`∀ i < terms.length, IsGreatest (S (i + 3)) (terms.getD i 0)`)

We prove directly that:
* Whenever `∏ j ∈ Finset.range n, (m + j)` divides a product of powers of at most `n` primes,
  `m ∈ S n`.
* Using this certificate lemma, we establish membership `terms.getD i 0 ∈ S (i + 3)` for the first
  six indices `i = 0, ..., 5` (`n = 3, ..., 8`, corresponding to `16, 24, 24, 45, 48, 49`).

This reduces the full 37-term conjecture to three clean subgoals:
* `H1`: membership `terms.getD i 0 ∈ S (i + 3)` for the remaining indices `6 ≤ i < 37`.
* `H2`: maximality `∀ m ∈ S (i + 3), m ≤ terms.getD i 0` for `i < 18` (`n ∈ [3, 20]`).
* `H3`: maximality `∀ m ∈ S (i + 3), m ≤ terms.getD i 0` for `18 ≤ i < 37` (`n ∈ [21, 39]`).
-/

namespace OMA.R_oeis_a325480_R1

open OMA.S_oeis_a325480

/-- Membership for the remaining 31 indices `6 ≤ i < 37`. -/
def H1 : Prop := ∀ i : ℕ, 6 ≤ i → i < terms.length → terms.getD i 0 ∈ S (i + 3)

/-- Maximality for the first 18 indices `i < 18` (`n = 3, ..., 20`). -/
def H2 : Prop := ∀ i : ℕ, i < 18 → ∀ m ∈ S (i + 3), m ≤ terms.getD i 0

/-- Maximality for the remaining 19 indices `18 ≤ i < 37` (`n = 21, ..., 39`). -/
def H3 : Prop := ∀ i : ℕ, 18 ≤ i → i < terms.length → ∀ m ∈ S (i + 3), m ≤ terms.getD i 0

lemma mem_S_of_dvd_prod {m n : ℕ} (hm : 1 ≤ m) (P : Finset ℕ) (hPcard : P.card ≤ n)
    (hPprime : ∀ q ∈ P, q.Prime) (e : ℕ → ℕ)
    (hdvd : (∏ j ∈ Finset.range n, (m + j)) ∣ ∏ q ∈ P, q ^ e q) : m ∈ S n := by
  refine ⟨hm, ?_⟩
  have hsub : (∏ j ∈ Finset.range n, (m + j)).primeFactors ⊆ P := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_lhs : p ∣ ∏ j ∈ Finset.range n, (m + j) := Nat.dvd_of_mem_primeFactors hp
    have hp_dvd : p ∣ ∏ q ∈ P, q ^ e q := dvd_trans hp_dvd_lhs hdvd
    obtain ⟨q, hqP, hpq⟩ := (hp_prime.prime.dvd_finset_prod_iff _).mp hp_dvd
    have hpq' : p ∣ q := hp_prime.dvd_of_dvd_pow hpq
    have hqp : q.Prime := hPprime q hqP
    rcases hqp.eq_one_or_self_of_dvd p hpq' with h1 | rfl
    · exact absurd h1 hp_prime.ne_one
    · exact hqP
  exact le_trans (Finset.card_le_card hsub) hPcard

lemma mem_S3_16 : 16 ∈ S 3 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 17} : Finset ℕ) (by decide)
    (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num)
    (fun q => if q = 2 then 5 else if q = 3 then 2 else 1)
  norm_num [Finset.prod_range_succ]

lemma mem_S4_24 : 24 ∈ S 4 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 13} : Finset ℕ) (by decide)
    (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)
    (fun q => if q = 2 then 4 else if q = 3 then 4 else if q = 5 then 2 else 1)
  norm_num [Finset.prod_range_succ]

lemma mem_S5_24 : 24 ∈ S 5 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 13} : Finset ℕ) (by decide)
    (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun q => if q = 2 then 6 else if q = 3 then 4 else if q = 5 then 2 else 1)
  norm_num [Finset.prod_range_succ]

lemma mem_S6_45 : 45 ∈ S 6 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 23, 47} : Finset ℕ) (by decide)
    (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun q => if q = 2 then 6 else if q = 3 then 3 else if q = 5 then 3 else if q = 7 then 2 else 1)
  norm_num [Finset.prod_range_succ]

lemma mem_S7_48 : 48 ∈ S 7 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 13, 17, 53} : Finset ℕ) (by decide)
    (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun q => if q = 2 then 8 else if q = 3 then 5 else if q = 5 then 2 else if q = 7 then 2 else 1)
  norm_num [Finset.prod_range_succ]

lemma mem_S8_49 : 49 ∈ S 8 := by
  apply mem_S_of_dvd_prod (by norm_num) ({2, 3, 5, 7, 11, 13, 17, 53} : Finset ℕ) (by decide)
    (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun q => if q = 2 then 7 else if q = 3 then 4 else if q = 5 then 3 else if q = 7 then 3 else 1)
  norm_num [Finset.prod_range_succ]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a325480.main := by
  intro h1 h2 h3 i hi
  constructor
  · by_cases hi6 : i < 6
    · interval_cases i
      · exact mem_S3_16
      · exact mem_S4_24
      · exact mem_S5_24
      · exact mem_S6_45
      · exact mem_S7_48
      · exact mem_S8_49
    · exact h1 i (by omega) hi
  · by_cases hi18 : i < 18
    · exact h2 i hi18
    · exact h3 i (by omega) hi

end OMA.R_oeis_a325480_R1

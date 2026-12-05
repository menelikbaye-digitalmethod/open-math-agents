import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R3.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R3.H4
-- Credit: @survexman
--
-- The owner of 3 is split: exactly one of 29, 59 divides n (3 divides only one p + 1). In both cases the forced
-- primes are made explicit: 313 ∣ 5 ^ 4 + 1, 157 ∣ 313 + 1, 79 ∣ 157 + 1 and 3 ∣ q + 1, so 3, 79, 157, 313 all divide n.
-- H1 is the case 29 ∣ n (and 59 ∤ n), H2 the case 59 ∣ n (and 29 ∤ n).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    let a := padicValNat 2 n
    128 ≤ a → a % 4 = 2 →
    (∀ d : ℕ, d ∣ a → d % 2 = 1 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ p : ℕ, p.Prime → p ∣ a → p ≤ 79 → p = 2 ∨ p = 3) →
    ¬ 9 ∣ a → 29 ∣ n → ¬ 59 ∣ n → 3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n → a ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    let a := padicValNat 2 n
    128 ≤ a → a % 4 = 2 →
    (∀ d : ℕ, d ∣ a → d % 2 = 1 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ p : ℕ, p.Prime → p ∣ a → p ≤ 79 → p = 2 ∨ p = 3) →
    ¬ 9 ∣ a → 59 ∣ n → ¬ 29 ∣ n → 3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n → a ≤ A

/-- The forced primes: with `q ∣ n` for `q = 29` or `59`, the primes `3, 79, 157, 313` divide `n`, and `q` is the
only one of `29, 59` that divides `n`. -/
theorem forced {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (hq : q = 29 ∨ q = 59) (hqn : q ∣ n) :
    3 ∣ n ∧ 79 ∣ n ∧ 157 ∣ n ∧ 313 ∣ n ∧ ∀ q' : ℕ, q' = 29 ∨ q' = 59 → q' ∣ n → q' = q := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [he] at E
  have hmem : ∀ q' : ℕ, q' = 29 ∨ q' = 59 → q' ∣ n →
      q' ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by
    intro q' hq' hq'n
    have hq'p : q'.Prime := by rcases hq' with rfl | rfl <;> norm_num
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨?_, Nat.mem_primeFactors.mpr ⟨hq'p, hq'n, h.2.ne'⟩⟩, ?_⟩
    · omega
    · rw [Finset.mem_singleton]
      omega
  have hPn : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), p ∣ n :=
    fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hqP := hmem q hq hqn
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) = P at hP E hmem hPn hqP
  generalize n.factorization 2 = m at E
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, -, S7, -⟩ := facts hP (prime_dvd_prime_pow (e := 4) Nat.prime_five) E
  have h313P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have h157P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 h313P (by norm_num)
  have h79P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 h157P (by norm_num)
  have h3q : 3 ∣ q + 1 := by rcases hq with rfl | rfl <;> norm_num
  have h3P := S1 3 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP h3q
  refine ⟨hPn 3 h3P, hPn 79 h79P, hPn 157 h157P, hPn 313 h313P, fun q' hq' hq'n => ?_⟩
  have h3q' : 3 ∣ q' + 1 := by rcases hq' with rfl | rfl <;> norm_num
  exact S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) q' (hmem q' hq' hq'n) q hqP h3q' h3q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hS he => ?_⟩
  intro a h128 ha hd hp h9 hq
  rcases hq with hq | hq
  · obtain ⟨f3, f79, f157, f313, funiq⟩ := forced h hS he (Or.inl rfl) hq
    have hno : ¬ 59 ∣ n := fun h59 => absurd (funiq 59 (Or.inr rfl) h59) (by norm_num)
    exact le_trans (h1 n h hS he h128 ha hd hp h9 hq hno f3 f79 f157 f313) (le_max_left _ _)
  · obtain ⟨f3, f79, f157, f313, funiq⟩ := forced h hS he (Or.inr rfl) hq
    have hno : ¬ 29 ∣ n := fun h29 => absurd (funiq 29 (Or.inl rfl) h29) (by norm_num)
    exact le_trans (h2 n h hS he h128 ha hd hp h9 hq hno f3 f79 f157 f313) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3_H4_R1

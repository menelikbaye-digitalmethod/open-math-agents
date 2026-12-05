import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @Stackcalw
-- H1 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →     n.factorization 3 = 11 →     padicValNat 2 n % 4 = 2 →     262 ≤ padicValNat 2 n →     (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →       padicValNat 2 n % (2 * d) ≠ d) →     269 ∣ padicValNat 2 n →     (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288} : Finset ℕ),       padicValNat 2 n % (2 * d) ≠ d) →     padicValNat 2 n ≤ A
--
-- This step follows from Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1,
-- already proved by @eilamc14 (proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.lean, PR 45880).
-- Everything before the final theorem is that proof (credit @eilamc14 and the sources it names),
-- copied with its last theorem renamed OMAParent.parentSolution; only the final theorem is new.

-- The binary-source collision at odd multiples of 538 also occurs in
-- @adammcarter's even_0 sieve for the exponent-five branch. Here it
-- rules out the entire exponent-eleven step, using 538 = 2 * 269.
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open Finset

theorem OMAParent.parentSolution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n unit repeated _ ha _ _ hd
  exfalso
  have hn := unit.2.ne'
  have hm : n.factorization 2 % (2*538) = 538 := by
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  have lift := one_add_pow_dvd_of_odd_mul (z := 2) hm
  rw [show (2:ℕ)^538 = (2^200)^2 * 2^138 by rw [← pow_mul, ← pow_add]] at lift
  have d5 := (show 5 ∣ 1+(2^200)^2*2^138 by norm_num).trans lift
  have d3229 := (show 3229 ∣ 1+(2^200)^2*2^138 by norm_num).trans lift
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect unit, hn⟩
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit
  have qn : 3229 ∣ n := by
    apply (show Nat.Coprime 3229 2 by decide).dvd_of_dvd_mul_left
    rw [← bal]
    exact d3229.trans (dvd_prod_of_mem (fun p => 1+p^n.factorization p) m2)
  have prime : Nat.Prime 3229 := by norm_num
  have mq := Nat.mem_primeFactors.mpr ⟨prime, qn, hn⟩
  have exp : n.factorization 3229 = 1 := by
    have pos := prime.factorization_pos_of_dvd hn qn
    by_contra! h
    have sq := (prime.pow_dvd_iff_le_factorization hn).2 (show 2 ≤ n.factorization 3229 by omega)
    have bad := (repeated 3229).mp ⟨prime, by decide, sq⟩
    omega
  have sub : ({2,3229} : Finset ℕ) ⊆ n.primeFactors := by
    intro p h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl <;> assumption
  have seeds := prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [bal] at seeds
  simp only [prod_insert (show (2:ℕ) ∉ ({3229} : Finset ℕ) by decide), prod_singleton, exp, pow_one] at seeds
  have twice := (Nat.mul_dvd_mul d5 (show 5 ∣ 1+3229 by decide)).trans seeds
  have sq : 5^2 ∣ n := (show Nat.Coprime 25 2 by decide).dvd_of_dvd_mul_left twice
  have bad := (repeated 5).mp ⟨by decide, by decide, sq⟩
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1
  obtain ⟨A, hA⟩ := OMAParent.parentSolution
  refine ⟨A, fun n => ?_⟩
  intros
  apply hA n <;> first | assumption | exact Or.inl ‹_› | exact Or.inr (Or.inl ‹_›) | exact Or.inr (Or.inr ‹_›)

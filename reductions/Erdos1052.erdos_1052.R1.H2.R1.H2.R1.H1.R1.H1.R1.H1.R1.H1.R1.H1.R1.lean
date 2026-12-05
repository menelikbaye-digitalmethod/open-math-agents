import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @sarrazola

/-!
Seed purity in the two-prime kernel S = {65537, q}.

Write a for the exponent of two in n and t = a/16 for its odd part. The
first step is a general lifting-the-exponent fact. A simple odd prime p of a
unitary perfect number that divides 2^a+1 cannot divide a. If p divided a,
then p would divide 2^(a/p)+1 by Fermat, and lifting the exponent would put
p^2 into 2^a+1. Since 2^a+1 divides n, p would then be repeated.

In this kernel every odd prime outside S is simple. So every prime of t that
divides the seed 2^a+1 is 65537 or q. The second step keeps the bound on a
with this restriction on the prime divisors of t added.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- The seed 2^a+1 divides a unitary perfect number with a positive exponent of two. -/
theorem seed_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pos : 0 < padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n := by
  have prod := prod_eq_two_mul h
  have two : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat pos, h.2.ne'⟩
  have d : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    prod ▸ Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) two
  rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm] at d
  have even : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 pos.ne'
  have cop : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 => by
      have := (Nat.dvd_add_right even).mp h2
      omega)).symm
  exact cop.dvd_of_dvd_mul_left d

/-- Seed purity: a simple odd prime dividing the seed does not divide the exponent of two. -/
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ≠ 2 → n.factorization p = 1 →
    p ∣ 2 ^ padicValNat 2 n + 1 → ¬ p ∣ padicValNat 2 n

/-- The two-prime kernel, with every seed prime of the odd part of a in S. -/
def H2 : Prop :=
  ∀ q : Fin 40422, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    2735 ≤ q.val → S = {65537, q.val} → 128 ∣ n.factorization 65537 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n / 16 → p ∣ 2 ^ padicValNat 2 n + 1 →
      p = 65537 ∨ p = q.val) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q
  obtain ⟨A, bound⟩ := h2 q
  refine ⟨A, ?_⟩
  intro n hn hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard h32
    h65 hq hSeq h128
  apply bound n hn hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard h32
    h65 hq hSeq h128
  intro p hp ht hseed
  by_contra out
  push Not at out
  have pos : 0 < padicValNat 2 n := lt_of_lt_of_le (by decide) h48
  have pn : p ∣ n := hseed.trans (seed_dvd hn pos)
  have p2 : p ≠ 2 := by
    rintro rfl
    have even : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 pos.ne'
    have h21 := (Nat.dvd_add_right even).mp hseed
    exact absurd h21 (by decide)
  have notS : p ∉ S := by
    rw [hSeq]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact out
  have nsq : ¬ p ^ 2 ∣ n := fun sq => notS ((hS p).mpr ⟨hp, p2, sq⟩)
  have lo := hp.factorization_pos_of_dvd hn.2.ne' pn
  have hi : ¬ 2 ≤ n.factorization p := fun le =>
    nsq ((hp.pow_dvd_iff_le_factorization hn.2.ne').mpr le)
  have one : n.factorization p = 1 := le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hi)) lo
  exact h1 n p hn hp p2 one hseed (ht.trans (Nat.div_dvd_of_dvd h16))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

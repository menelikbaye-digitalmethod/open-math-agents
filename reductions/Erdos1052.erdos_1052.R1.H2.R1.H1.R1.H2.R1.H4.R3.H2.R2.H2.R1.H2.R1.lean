import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1

/-! When 61 and 73 are both present, the seven known simple prime components
have abundancy 311296/155855. This leaves too little room for any further
simple prime below 752. Starting at that threshold, H1 is a finite support
calculation in the prime-product equation; H2 is the uniform bound with
only the surviving configurations in this branch.

The unitary product identities and the one-repeated-prime balance are from
the merged reductions of Adam Carter. The setup for the 19 case builds on
the parent reduction by sobrien032. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop := ∀ a e : ℕ, ∀ P : Finset ℕ, 64 ≤ a → 32 ≤ e → a % 4 = 2 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    (2^a+1)*(1+19^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*19^e*(∏ p ∈ P, p) →
    ({3,5,7,31,37,61,73} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 752 → p ∈ ({3,5,7,31,37,61,73} : Finset ℕ)) →
    853 ∈ P ∨ 1021 ∈ P ∨ 1063 ∈ P ∨ (1951 ∈ P ∧ 2887 ∈ P) ∨
    (1951 ∈ P ∧ 3583 ∈ P) ∨ (2887 ∈ P ∧ 3583 ∈ P)

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 19) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ 1+19^n.factorization 19 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 256 ∣ n.factorization 19 → 31 ∣ n → 37 ∣ n →
    (61 ∣ n → 73 ∣ n → 853 ∣ n ∨ 1021 ∣ n ∨ 1063 ∣ n ∨ (1951 ∣ n ∧ 2887 ∣ n) ∨
       (1951 ∣ n ∧ 3583 ∣ n) ∨ (2887 ∣ n ∧ 3583 ∣ n)) → padicValNat 2 n ≤ A

theorem simple_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (components : ∀ p ∈ S, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ 2 := by
  let weight (p : ℕ) : ℚ := (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
  have support : S ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(components p hp).1, (components p hp).2.1, h.2.ne'⟩
  have unit (p : ℕ) (hp : p ∈ n.primeFactors) : 1 ≤ weight p := by
    have pos : 0 < (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
    apply (le_div_iff₀ (pow_pos pos _)).mpr
    simp
  have total : ∏ p ∈ n.primeFactors, weight p = 2 := by
    have top := congrArg (Nat.cast : ℕ → ℚ) (prod_eq_two_mul h)
    have bot := congrArg (Nat.cast : ℕ → ℚ) (prod_primeFactors_pow_self h.2.ne')
    push_cast at top bot
    have pos : 0 < (n : ℚ) := by exact_mod_cast h.2
    simp [weight, Finset.prod_div_distrib, top, bot, ne_of_gt pos]
  calc
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) = ∏ p ∈ S, weight p := by
      refine prod_congr rfl fun p hp => ?_
      obtain ⟨pr, divides, noSquare⟩ := components p hp
      have lo := pr.factorization_pos_of_dvd h.2.ne' divides
      have hi := mt (pr.pow_dvd_iff_le_factorization h.2.ne').mpr noSquare
      have one : n.factorization p = 1 := by omega
      have pos : 0 < (p : ℚ) := by exact_mod_cast pr.pos
      simp [weight, one, add_div, ne_of_gt pos, add_comm]
    _ ≤ ∏ p ∈ n.primeFactors, weight p :=
      prod_le_prod_of_subset_of_one_le support
        (fun p hp => (unit p (support hp)).trans' zero_le_one) (fun p hp _ => unit p hp)
    _ = 2 := total

theorem extra_prime_lower_bound {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19)
    (base : ∀ p ∈ ({3, 5, 7, 31, 37, 61, 73} : Finset ℕ), p ∣ n)
    (hq : q.Prime) (qd : q ∣ n) (q2 : q ≠ 2) (q19 : q ≠ 19)
    (fresh : q ∉ ({3, 5, 7, 31, 37, 61, 73} : Finset ℕ)) : 752 ≤ q := by
  let S : Finset ℕ := {3, 5, 7, 31, 37, 61, 73}
  have fixed : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 19 := by decide
  have budget := simple_budget h (insert q S) (by
    intro p hp
    rcases mem_insert.mp hp with rfl | hb
    · exact ⟨hq, qd, fun hs => q19 ((single p).mp ⟨hq, q2, hs⟩)⟩
    · obtain ⟨pr, ne2, ne19⟩ := fixed p hb
      exact ⟨pr, base p hb, fun hs => ne19 ((single p).mp ⟨pr, ne2, hs⟩)⟩)
  rw [prod_insert (by exact fresh : q ∉ S)] at budget
  norm_num [S, Finset.prod_insert] at budget
  have pos : 0 < (q : ℚ) := by exact_mod_cast hq.pos
  by_contra! small
  have ub : (q : ℚ) ≤ 751 := by exact_mod_cast (show q ≤ 751 by omega)
  have inv := one_div_le_one_div_of_le pos ub
  norm_num [one_div] at inv
  linarith only [budget, inv]

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1.H2 := by
  rintro force ⟨A, bound⟩
  refine ⟨max 63 A, ?_⟩
  intro n h single h20 h28 h4 hseed d3 d5 d7 nd13 e256 d31 d37
  by_cases large : 64 ≤ padicValNat 2 n
  · apply le_trans (bound n h single h20 h28 h4 hseed d3 d5 d7 nd13 e256 d31 d37 ?_) (le_max_right _ _)
    intro d61 d73
    let B : Finset ℕ := {3,5,7,31,37,61,73}
    have base : ∀ p ∈ B, p ∣ n := by simp [B, d3, d5, d7, d31, d37, d61, d73]
    have hz : Nat.Prime 19 := by decide
    obtain ⟨d19, simple⟩ := simple_of_unique_repeated h.2.ne' single
    have epos := hz.factorization_pos_of_dvd h.2.ne' d19
    have e32 : 32 ≤ n.factorization 19 := le_trans (by decide : 32 ≤ 256) (Nat.le_of_dvd epos e256)
    obtain ⟨primes, balance⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz, d19, h.2.ne'⟩) (by decide) simple
    rw [Nat.factorization_def n Nat.prime_two] at balance
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({19} : Finset ℕ))
    have divides (p : ℕ) (hp : p ∈ P) : p ∣ n :=
      Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)
    have fixed : ∀ p ∈ B, p.Prime ∧ p ≠ 2 ∧ p ≠ 19 := by decide
    have sub : B ⊆ P := by
      intro p hp
      obtain ⟨pr, h2, h19⟩ := fixed p hp
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨pr, base p hp, h.2.ne'⟩⟩, by simpa using h19⟩
    have gap (p : ℕ) (hp : p ∈ P) (small : p < 752) : p ∈ B := by
      by_contra fresh
      have h19 : p ≠ 19 := by simpa using (mem_filter.mp hp).2
      exact (Nat.not_le_of_lt small) (extra_prime_lower_bound h single base (primes p hp).1 (divides p hp) (primes p hp).2 h19 fresh)
    rcases force (padicValNat 2 n) (n.factorization 19) P large e32 h4 primes balance sub gap with hx | hx | hx | hx | hx | hx
    · exact Or.inl (divides _ hx)
    · exact Or.inr (Or.inl (divides _ hx))
    · exact Or.inr (Or.inr (Or.inl (divides _ hx)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨divides _ hx.1, divides _ hx.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨divides _ hx.1, divides _ hx.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨divides _ hx.1, divides _ hx.2⟩))))
  · exact le_trans (Nat.le_of_lt_succ (Nat.lt_of_not_ge large)) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1_H2_R1

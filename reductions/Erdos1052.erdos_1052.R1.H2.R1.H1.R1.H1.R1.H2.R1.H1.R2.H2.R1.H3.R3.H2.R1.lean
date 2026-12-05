import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R3.H2
-- Credit: @proxical

-- uses note #290246

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)

/-- The prime supplying 19 also supplies at least one factor of 3. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ (a p k : ℕ) (R : Finset ℕ),
    1000 ^ 6 < a → 128 ∣ a →
    (p.Prime ∧ p ∉ ({2, 3, 5, 19, 7, 17, 67, 83, 331, 661} : Finset ℕ)) → p ∉ R →
    (∀ q ∈ R, q.Prime ∧ q ∉ ({2, 3, 5, 19, 7, 17, 67, 83, 331, 661} : Finset ℕ) ∧ ¬ 5 ∣ q + 1 ∧ ¬ 19 ∣ q + 1) →
    ¬ 5 ∣ p + 1 →
    p + 1 = 57 * k → ¬ 19 ∣ k →
    (2 ^ a + 1) * 32768 * k * (∏ q ∈ R, (q + 1)) =
      2 ^ a * 729 * p * (∏ q ∈ R, q) →
    a ≤ A

/-- The prime supplying 19 supplies no factor of 3. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (a p b : ℕ) (R : Finset ℕ),
    1000 ^ 6 < a → 128 ∣ a →
    (p.Prime ∧ p ∉ ({2, 3, 5, 19, 7, 17, 67, 83, 331, 661} : Finset ℕ)) → p ∉ R →
    (∀ q ∈ R, q.Prime ∧ q ∉ ({2, 3, 5, 19, 7, 17, 67, 83, 331, 661} : Finset ℕ) ∧ ¬ 5 ∣ q + 1 ∧ ¬ 19 ∣ q + 1) →
    ¬ 5 ∣ p + 1 →
    p + 1 = 19 * b → b % 3 = 2 → ¬ 19 ∣ b →
    (2 ^ a + 1) * 32768 * b * (∏ q ∈ R, (q + 1)) =
      2 ^ a * 2187 * p * (∏ q ∈ R, q) →
    a ≤ A

private theorem nineteen_not_dvd_binary {a : ℕ} (ha : 128 ∣ a) : ¬ 19 ∣ 2 ^ a + 1 := by
  intro hd
  have hp : (2 : ℕ) ^ a ≡ 2 ^ (a % 18) [MOD 19] := calc
    _ = 2 ^ (a % 18) * (2 ^ 18) ^ (a / 18) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ _ [MOD 19] := by
      have h : (2 : ℕ) ^ 18 ≡ 1 [MOD 19] := by decide
      simpa only [one_pow, mul_one] using
        (Nat.ModEq.refl ((2 : ℕ) ^ (a % 18))).mul (h.pow (a / 18))
  have hzero := hp.add_right 1
  change (2 ^ a + 1) % 19 = (2 ^ (a % 18) + 1) % 19 at hzero
  rw [Nat.mod_eq_zero_of_dvd hd] at hzero
  have heven : a % 18 % 2 = 0 := by
    obtain ⟨t, ht⟩ := ha
    omega
  have residues : ∀ t : Fin 18, t.val % 2 = 0 → (2 ^ t.val + 1) % 19 ≠ 0 := by decide
  exact residues ⟨a % 18, Nat.mod_lt _ (by decide)⟩ heven hzero.symm

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3.H2 := by
  classical
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n perfect unique he _ _ _ h5n lower _ ha h19n
  let a := padicValNat 2 n
  have hn0 := perfect.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((unique r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one perfect h3pf (by decide) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have h3P : 3 ∉ P := by simp [P]
  obtain ⟨advance, _, donor_unique, _, _, donor_square_add, from3, _⟩ := facts hP
    (prime_dvd_prime_pow (e := 11) Nat.prime_three) E
  have hp19 : Nat.Prime 19 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have h5P : 5 ∈ P := by
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp5, h5n, hn0⟩⟩, by decide⟩
  have h19P : 19 ∈ P := by
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp19, h19n, hn0⟩⟩, by decide⟩
  let F : Finset ℕ := {7, 17, 67, 83, 331, 661}
  let Q := P \ F
  let R := (Q.erase 5).erase 19
  have E₀ := E1052Strip.strip_eleven (E1052Strip.forced_fixed advance from3) E
  change (2 ^ a + 1) * 8192 * (∏ q ∈ Q, (q + 1)) = 2 ^ (a + 1) * 6561 * (∏ q ∈ Q, q) at E₀
  have h5Q : 5 ∈ Q := mem_sdiff.mpr ⟨h5P, by decide⟩
  have h19Q : 19 ∈ Q.erase 5 := mem_erase.mpr ⟨by decide, mem_sdiff.mpr ⟨h19P, by decide⟩⟩
  rw [← mul_prod_erase Q (fun q => q + 1) h5Q, ← mul_prod_erase Q (fun q => q) h5Q,
    ← mul_prod_erase (Q.erase 5) (fun q => q + 1) h19Q,
    ← mul_prod_erase (Q.erase 5) (fun q => q) h19Q, pow_succ] at E₀
  change (2 ^ a + 1) * 8192 * (6 * (20 * (∏ q ∈ R, (q + 1)))) =
    (2 ^ a * 2) * 6561 * (5 * (19 * (∏ q ∈ R, q))) at E₀
  have E₁ : (2 ^ a + 1) * 32768 * (∏ q ∈ R, (q + 1)) =
      2 ^ a * 2187 * 19 * (∏ q ∈ R, q) := by
    nlinarith only [E₀]
  have h19num : 19 ∣ (2 ^ a + 1) * 32768 * (∏ q ∈ R, (q + 1)) := by
    rw [E₁]
    exact ⟨2 ^ a * 2187 * (∏ q ∈ R, q), by ring⟩
  have hnot19 : ¬ 19 ∣ (2 ^ a + 1) * 32768 := by
    intro h
    rcases hp19.dvd_mul.mp h with h | h
    · exact nineteen_not_dvd_binary ha h
    · exact (by decide : ¬ 19 ∣ (32768 : ℕ)) h
  obtain ⟨p, hpR, hd⟩ := (hp19.prime.dvd_finsetProd_iff (fun q : ℕ => q + 1)).mp
    ((hp19.dvd_mul.mp h19num).resolve_left hnot19)
  have belongs {q : ℕ} (hq : q ∈ R) : q ∈ P ∧
      q ∉ ({2, 3, 5, 19, 7, 17, 67, 83, 331, 661} : Finset ℕ) := by
    obtain ⟨hq19, hq⟩ := mem_erase.mp hq
    obtain ⟨hq5, hq⟩ := mem_erase.mp hq
    obtain ⟨hqP, hqF⟩ := mem_sdiff.mp hq
    have hq3 : q ≠ 3 := fun eq => h3P (eq ▸ hqP)
    refine ⟨hqP, ?_⟩
    simpa only [F, mem_insert, not_or] using
      (show q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 19 ∧ q ∉ F from
        ⟨(hP q hqP).2, hq3, hq5, hq19, hqF⟩)
  have hpP := (belongs hpR).1
  have no_five {q : ℕ} (hq : q ∈ R) : ¬ 5 ∣ q + 1 := by
    intro hq5
    exact (mem_erase.mp hq).1
      (donor_unique 5 hp5 (by decide) (by decide) q (belongs hq).1 19 h19P hq5 (by decide))
  let T := R.erase p
  have hT : ∀ q ∈ T, q.Prime ∧ q ∉ ({2, 3, 5, 19, 7, 17, 67, 83, 331, 661} : Finset ℕ) ∧
      ¬ 5 ∣ q + 1 ∧ ¬ 19 ∣ q + 1 := by
    intro q hq
    obtain ⟨hqp, hqR⟩ := mem_erase.mp hq
    obtain ⟨hqP, hqF⟩ := belongs hqR
    refine ⟨(hP q hqP).1, hqF, no_five hqR, ?_⟩
    intro hq19
    exact hqp (donor_unique 19 hp19 (by decide) (by decide) q hqP p hpP hq19 hd)
  obtain ⟨b, hb⟩ := hd
  have hb19 : ¬ 19 ∣ b := by
    rintro ⟨w, hw⟩
    apply donor_square_add 19 hp19 (by decide) (by decide) p hpP
    exact ⟨w, by rw [hb, hw]; ring⟩
  rw [← mul_prod_erase R (fun q => q + 1) hpR, ← mul_prod_erase R (fun q => q) hpR, hb] at E₁
  have E₂ : (2 ^ a + 1) * 32768 * b * (∏ q ∈ T, (q + 1)) =
      2 ^ a * 2187 * p * (∏ q ∈ T, q) := by
    change (2 ^ a + 1) * 32768 * (19 * b * (∏ q ∈ T, (q + 1))) =
      2 ^ a * 2187 * 19 * (p * (∏ q ∈ T, q)) at E₁
    nlinarith only [E₁]
  have hpp : p.Prime ∧ p ∉ ({2, 3, 5, 19, 7, 17, 67, 83, 331, 661} : Finset ℕ) :=
    ⟨(hP p hpP).1, (belongs hpR).2⟩
  have hpT : p ∉ T := notMem_erase p R
  by_cases h3b : 3 ∣ b
  · obtain ⟨k, hk⟩ := h3b
    have heq : p + 1 = 57 * k := by omega
    have hk19 : ¬ 19 ∣ k := by
      intro h
      apply hb19
      rw [hk]
      exact h.mul_left 3
    have E₃ : (2 ^ a + 1) * 32768 * k * (∏ q ∈ T, (q + 1)) =
        2 ^ a * 729 * p * (∏ q ∈ T, q) := by
      rw [hk] at E₂
      nlinarith only [E₂]
    exact (hA₁ a p k T lower ha hpp hpT hT (no_five hpR) heq hk19 E₃).trans
      (le_max_left _ _)
  · have hp3 : p % 3 ≠ 0 := by
      intro h
      rcases (Nat.dvd_prime hpp.1).mp (Nat.dvd_of_mod_eq_zero h) with h | h
      · omega
      · exact h3P (h.symm ▸ hpP)
    have hb3 : b % 3 ≠ 0 := fun h => h3b (Nat.dvd_of_mod_eq_zero h)
    have hmod : b % 3 = 2 := by omega
    exact (hA₂ a p b T lower ha hpp hpT hT (no_five hpR) hb hmod hb19 E₂).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3_H2_R1

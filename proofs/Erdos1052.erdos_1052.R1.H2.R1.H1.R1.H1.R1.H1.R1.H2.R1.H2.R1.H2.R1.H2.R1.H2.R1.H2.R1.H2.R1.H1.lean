import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul budget_kernel3)

private lemma refute_388 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7)
    (h388 : padicValNat 2 n % (2 * 388) = 388) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, ha] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  set m := padicValNat 2 n
  have h3P : 3 ∉ P := by simp [P]
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun hc h' => hc (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, _, S7, _⟩ := facts hP hK E
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 388) h388
  rw [show (2 : ℕ) ^ 388 = (2 ^ 200) ^ 1 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 1 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
  have g255 : 25507121 ∈ P := S2 25507121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25507121 (by norm_num))
  have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 25507121 g255 (by norm_num)
  have g16937 : 16937 ∈ P := S1 16937 (by norm_num) (by norm_num) (hnz (by norm_num)) 25507121 g255 (by norm_num)
  have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
  let U : Finset ℕ := {17, 25507121, 251, 16937, 137}
  have hU : U ⊆ P := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h38 : 3 ^ (7 + 1) ∣ ∏ p ∈ U, (p + 1) := by
    simp only [U]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
    norm_num
  exact budget_kernel3 hP h3P E hU (h38.trans (dvd_mul_left _ _))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff he _ _ _ h388 => ?_⟩
  intros
  exact False.elim (refute_388 h hiff he h388)

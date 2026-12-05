import OMAReductions.R_oeis_a246907_R1
import Mathlib.Tactic

-- Credit: @jjbaloo2023

namespace OMA.R_oeis_a246907_R1_H1_R1

open ArithmeticFunction

lemma sum_mod_two_of_odd (s : Finset ℕ) :
    (∀ d ∈ s, d % 2 = 1) → (∑ d ∈ s, d) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro h
    have hhead := h a (by simp)
    have htail := ih (fun d hd => h d (Finset.mem_insert_of_mem hd))
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    omega

lemma prod_mod_two_one (s : Finset ℕ) (f : ℕ → ℕ) :
    (∀ d ∈ s, f d % 2 = 1) → (∏ d ∈ s, f d) % 2 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro h
    have hhead := h a (by simp)
    have htail := ih (fun d hd => h d (Finset.mem_insert_of_mem hd))
    rw [Finset.prod_insert ha, Nat.mul_mod, hhead, htail]

lemma pair_le_sigma {n a b : ℕ} (hn : n ≠ 0) (ha : a ∣ n) (hb : b ∣ n)
    (hab : a ≠ b) : a + b ≤ sigma 1 n := by
  classical
  rw [sigma_one_apply]
  have hsub : ({a, b} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_divisors.mpr ⟨ha, hn⟩
    · have heq : d = b := Finset.mem_singleton.mp hd
      subst d
      exact Nat.mem_divisors.mpr ⟨hb, hn⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) hsub
    (fun _ _ _ => Nat.zero_le _)
  simpa only [Finset.sum_pair hab] using h

lemma self_lt_sigma {n : ℕ} (hn : 2 ≤ n) : n < sigma 1 n := by
  have h := pair_le_sigma (n := n) (a := 1) (b := n) (by omega)
    (one_dvd n) (dvd_refl n) (by omega)
  omega

lemma even_three_mul_le_two_sigma {m : ℕ} (hm : 0 < m) (h2 : 2 ∣ m) :
    3 * m ≤ 2 * sigma 1 m := by
  obtain ⟨c, rfl⟩ := h2
  have hc : 0 < c := by omega
  have h := pair_le_sigma (n := 2 * c) (a := c) (b := 2 * c)
    (by omega) (dvd_mul_left c 2) (dvd_refl _) (by omega)
  omega

lemma sigma_mod_two_of_odd {n : ℕ} (ho : Odd n) :
    sigma 1 n % 2 = n.divisors.card % 2 := by
  rw [sigma_one_apply]
  apply sum_mod_two_of_odd
  intro d hd
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hnmod := Nat.odd_iff.mp ho
  by_contra hbad
  have hd2 : 2 ∣ d := by omega
  have hn2 := Nat.mod_eq_zero_of_dvd (hd2.trans hdn)
  omega

lemma sigma_odd_iff_isSquare {n : ℕ} (ho : Odd n) :
    sigma 1 n % 2 = 1 ↔ IsSquare n := by
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have hparity := sigma_mod_two_of_odd ho
  constructor
  · intro hodd
    have hprod : (∏ p ∈ n.primeFactors, (n.factorization p + 1)) % 2 = 1 := by
      rw [← Nat.card_divisors hn0]
      omega
    have heven : ∀ p ∈ n.primeFactors, n.factorization p % 2 = 0 := by
      intro p hp
      by_contra hbad
      have h2 : 2 ∣ n.factorization p + 1 := by omega
      have hd : n.factorization p + 1 ∣ ∏ q ∈ n.primeFactors, (n.factorization q + 1) :=
        Finset.dvd_prod_of_mem (fun q => n.factorization q + 1) hp
      have hm := Nat.mod_eq_zero_of_dvd (h2.trans hd)
      omega
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn0
      _ = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)) ^ 2 := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_mul]
        congr 1
        have := heven p hp
        omega
      _ = (∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)) ^ 2 := by
        rw [Finset.prod_pow]
      _ = _ := by ring
  · rintro ⟨a, rfl⟩
    have ha0 : a ≠ 0 := by intro he; subst a; simp at hn0
    have heven (p : ℕ) : (a * a).factorization p % 2 = 0 := by
      rw [Nat.factorization_mul ha0 ha0, Finsupp.add_apply]
      omega
    have hprod := prod_mod_two_one (a * a).primeFactors
      (fun p => (a * a).factorization p + 1) (fun p _ => by have := heven p; omega)
    rw [← Nat.card_divisors hn0] at hprod
    omega

lemma square_mod_four_ne_three {n : ℕ} (hs : IsSquare n) : n % 4 ≠ 3 := by
  rcases hs with ⟨a, rfl⟩
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rw [Nat.mul_mod]
  rcases ha with h | h | h | h <;> rw [h] <;> decide

lemma odd_solution_structure {n : ℕ} (hn : 2 ≤ n) (ho : Odd n)
    (heq : sigma 1 (n + sigma 1 n) = 3 * n) :
    ¬ n.Prime ∧ ¬ IsSquare n ∧ Odd (n + sigma 1 n) ∧ IsSquare (n + sigma 1 n) ∧
      2 * n < n + sigma 1 n ∧ n + sigma 1 n < 3 * n := by
  let m := n + sigma 1 n
  have hself := self_lt_sigma hn
  have hm : 2 * n < m := by dsimp [m]; omega
  have hmpos : 0 < m := by omega
  have heq' : sigma 1 m = 3 * n := heq
  have hmOdd : Odd m := by
    rcases Nat.even_or_odd m with he | hodd
    · rcases he with ⟨c, hc⟩
      have h2 : 2 ∣ m := ⟨c, by omega⟩
      have hlow := even_three_mul_le_two_sigma hmpos h2
      omega
    · exact hodd
  have hσOdd : sigma 1 m % 2 = 1 := by
    have hmod := Nat.odd_iff.mp ho
    omega
  have hmSquare : IsSquare m := (sigma_odd_iff_isSquare hmOdd).mp hσOdd
  have hnNotSquare : ¬ IsSquare n := by
    intro hs
    have hσmod := (sigma_odd_iff_isSquare ho).mpr hs
    have hnmod := Nat.odd_iff.mp ho
    have hmmod := Nat.odd_iff.mp hmOdd
    dsimp [m] at hmmod
    omega
  have hnNotPrime : ¬ n.Prime := by
    intro hp
    have hσ : sigma 1 n = n + 1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (sigma_one_apply_prime_pow (i := 1) hp)
    have hnmod := Nat.odd_iff.mp ho
    have hmmod : m % 4 = 3 := by dsimp [m]; omega
    exact square_mod_four_ne_three hmSquare hmmod
  have hupper : m < 3 * n := by
    have h := self_lt_sigma (show 2 ≤ m by omega)
    omega
  exact ⟨hnNotPrime, hnNotSquare, hmOdd, hmSquare, hm, hupper⟩

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ¬ n.Prime → ¬ IsSquare n →
    Odd (n + sigma 1 n) → IsSquare (n + sigma 1 n) →
    2 * n < n + sigma 1 n → n + sigma 1 n < 3 * n →
    sigma 1 (n + sigma 1 n) ≠ 3 * n

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n →
    (n.Prime ∨ IsSquare n ∨ Even (n + sigma 1 n) ∨ ¬ IsSquare (n + sigma 1 n) ∨
      n + sigma 1 n ≤ 2 * n ∨ 3 * n ≤ n + sigma 1 n) →
    sigma 1 (n + sigma 1 n) ≠ 3 * n

theorem main : H1 → H2 → OMA.R_oeis_a246907_R1.H1 := by
  classical
  intro h1 h2 n hn ho
  by_cases hp : n.Prime
  · exact h2 n hn ho (Or.inl hp)
  by_cases hs : IsSquare n
  · exact h2 n hn ho (Or.inr (Or.inl hs))
  by_cases he : Even (n + sigma 1 n)
  · exact h2 n hn ho (Or.inr (Or.inr (Or.inl he)))
  by_cases hm : IsSquare (n + sigma 1 n)
  · by_cases hlo : 2 * n < n + sigma 1 n
    · by_cases hhi : n + sigma 1 n < 3 * n
      · have hmOdd : Odd (n + sigma 1 n) :=
          (Nat.even_or_odd _).resolve_left he
        exact h1 n hn ho hp hs hmOdd hm hlo hhi
      · exact h2 n hn ho (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · exact h2 n hn ho (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exact h2 n hn ho (Or.inr (Or.inr (Or.inr (Or.inl hm))))

theorem proved_H2 : H2 := by
  intro n hn ho hcut heq
  obtain ⟨hcomp, hnSquare, hmOdd, hmSquare, hlo, hhi⟩ := odd_solution_structure hn ho heq
  rcases hcut with hp | hs | he | hm | hl | hh
  · exact hcomp hp
  · exact hnSquare hs
  · have h0 := Nat.even_iff.mp he
    have h1 := Nat.odd_iff.mp hmOdd
    omega
  · exact hm hmSquare
  · omega
  · omega

end OMA.R_oeis_a246907_R1_H1_R1

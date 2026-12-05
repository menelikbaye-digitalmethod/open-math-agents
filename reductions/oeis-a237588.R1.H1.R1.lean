import OMAReductions.R_oeis_a237588_R1
import Mathlib

-- Reduction oeis-a237588.R1.H1.R1 of step oeis-a237588.R1.H1
-- Credit: @ds-oeis-2

/-!
# A237588, step H1: odd `n > 1`

The step asks that `sigma(n) - 2n + 1 ≠ 0` for every odd `n > 1`.

If `n` is not a square, then every divisor is odd and the divisors pair up as `d` and `n/d`
with `d ≠ n/d`; hence `sigma(n)` is even.  Since `n` is odd, `2n - 1` is odd as well, so
`sigma(n) - 2n + 1` is odd and cannot vanish.  This non-square case is proved outright below.

The square case is split by whether `3` divides `n`, since the small prime `3` is the first
place where the divisor sum changes behaviour modulo `3`.
-/

namespace OMA.R_oeis_a237588_R1_H1_R1

open ArithmeticFunction OMA.S_oeis_a237588

/-- Odd squares divisible by `3`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → IsSquare n → 3 ∣ n → a n ≠ 0

/-- Odd squares not divisible by `3`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → IsSquare n → ¬ 3 ∣ n → a n ≠ 0

lemma sum_mod_two_card (s : Finset ℕ) (h : ∀ x ∈ s, x % 2 = 1) :
    (∑ x ∈ s, x) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha' : a % 2 = 1 := h a (Finset.mem_insert_self _ _)
    have hs : ∀ x ∈ s, x % 2 = 1 := fun x hx => h x (Finset.mem_insert_of_mem hx)
    have hS : (∑ x ∈ s, x) % 2 = s.card % 2 := ih hs
    rw [Nat.add_mod, ha', hS]
    omega

lemma even_prod {s : Finset ℕ} {f : ℕ → ℕ} :
    Even (∏ x ∈ s, f x) ↔ ∃ x ∈ s, Even (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.even_mul, ih]
    simp

lemma isSquare_of_even_factorization {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, Even (n.factorization p)) : IsSquare n := by
  let a := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  refine ⟨a, ?_⟩
  have hnprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    Nat.prod_primeFactors_pow_factorization hn
  rw [hnprod]
  dsimp [a]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨k, hk⟩ := h p hp
  have hhalf : (n.factorization p) / 2 = k := by omega
  rw [hhalf, hk, pow_add]

lemma even_card_divisors_of_not_square {n : ℕ} (hn : n ≠ 0) (hns : ¬ IsSquare n) :
    Even n.divisors.card := by
  rw [Nat.card_divisors hn]
  by_contra h
  rw [even_prod] at h
  push Not at h
  apply hns
  apply isSquare_of_even_factorization hn
  intro p hp
  have hne : ¬ Even (n.factorization p + 1) := h p hp
  simpa [Nat.even_add_one] using hne

lemma sigma_even_of_odd_not_square {n : ℕ} (hn : Odd n) (hns : ¬ IsSquare n) :
    Even (ArithmeticFunction.sigma 1 n) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hns ⟨0, rfl⟩
  rw [ArithmeticFunction.sigma_one_apply]
  have hdiv : ∀ d ∈ n.divisors, d % 2 = 1 := by
    intro d hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    rcases Odd.of_dvd_nat hn hdn with ⟨k, hk⟩
    omega
  have hsum := sum_mod_two_card n.divisors hdiv
  have hcard := even_card_divisors_of_not_square hn0 hns
  have hzero : (∑ x ∈ n.divisors, x) % 2 = 0 := by
    rw [hsum, Nat.even_iff.mp hcard]
  exact Nat.even_iff.mpr hzero

theorem main : H1 → H2 → OMA.R_oeis_a237588_R1.H1 := by
  intro h1 h2 n ho hn
  by_cases hsq : IsSquare n
  · by_cases h3 : 3 ∣ n
    · exact h1 n ho hn hsq h3
    · exact h2 n ho hn hsq h3
  · have hsigma : Even (ArithmeticFunction.sigma 1 n) :=
      sigma_even_of_odd_not_square ho hsq
    obtain ⟨s, hs⟩ := hsigma
    obtain ⟨t, ht⟩ := ho
    have hs' : ((s + s : ℕ) : ℤ) = 2 * (s : ℤ) := by
      push_cast
      ring
    rw [a, hs, hs', ht]
    omega

end OMA.R_oeis_a237588_R1_H1_R1

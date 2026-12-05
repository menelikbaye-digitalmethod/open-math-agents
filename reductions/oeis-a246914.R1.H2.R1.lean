import OMAReductions.R_oeis_a246914_R1
import Mathlib

-- Reduction oeis-a246914.R1.H2.R1 of step oeis-a246914.R1.H2
-- Credit: @ds-oeis-2

/-!
# A246914, step H2: no `sigma(2p+1) = kp + 3` with `k >= 5`

For even `k` the right-hand side `p*k + 3` is odd.  Since `2p + 1` is odd, an odd divisor sum
forces `2p + 1` to be a square, which is impossible: a square `d*d = 2p + 1` would give
`p = (d-1)(d+1)/2`, and one of the two factors is `1`.  Thus the whole even-`k` case is proved
below.

The remaining odd `k` are split by `k % 4 = 1` (`H1`) and `k % 4 = 3` (`H2`).
-/

namespace OMA.R_oeis_a246914_R1_H2_R1

open ArithmeticFunction

/-- The odd case `k = 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → 5 ≤ k → k % 4 = 1 → sigma 1 (2 * p + 1) ≠ p * k + 3

/-- The odd case `k = 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 5 ≤ k → k % 4 = 3 → sigma 1 (2 * p + 1) ≠ p * k + 3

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

lemma no_square {p : ℕ} (hp : p.Prime) (d : ℕ) : d * d ≠ 2 * p + 1 := by
  intro h
  have hodd : Odd (2 * p + 1) := ⟨p, rfl⟩
  obtain ⟨k, hk⟩ := Odd.of_dvd_nat hodd (show d ∣ 2 * p + 1 from ⟨d, h.symm⟩)
  have hd : d * d = 2 * (2 * (k * (k + 1))) + 1 := by
    rw [hk]
    ring
  have he : p = 2 * (k * (k + 1)) := by omega
  rcases hp.eq_two_or_odd with htwo | hoddp
  · have hk0 : k ≠ 0 := by
      intro hk0
      simp [htwo, hk0] at he
    have hk1 : 1 ≤ k := by omega
    have hlarge : 2 ≤ k * (k + 1) := by
      simpa using (Nat.mul_le_mul hk1 (show 2 ≤ k + 1 by omega))
    omega
  · omega

theorem main : H1 → H2 → OMA.R_oeis_a246914_R1.H2 := by
  intro h1 h2 p k hp hk
  intro heq
  by_cases hke : Even k
  · -- even k: the right side is odd, so 2p+1 would be a square
    obtain ⟨t, rfl⟩ := hke
    have hodd_sigma : Odd (ArithmeticFunction.sigma 1 (2 * p + 1)) := by
      rw [heq]
      exact ⟨p * t + 1, by ring⟩
    have hm_odd : Odd (2 * p + 1) := ⟨p, rfl⟩
    have hsquare : IsSquare (2 * p + 1) := by
      by_contra hns
      exact (Nat.not_even_iff_odd.mpr hodd_sigma) (sigma_even_of_odd_not_square hm_odd hns)
    obtain ⟨d, hd⟩ := hsquare
    exact no_square hp d hd.symm
  · have hko : Odd k := Nat.not_even_iff_odd.mp hke
    have hmod : k % 4 = 1 ∨ k % 4 = 3 := by
      obtain ⟨c, hc⟩ := hko
      omega
    rcases hmod with hmod | hmod
    · exact h1 p k hp hk hmod heq
    · exact h2 p k hp hk hmod heq

end OMA.R_oeis_a246914_R1_H2_R1

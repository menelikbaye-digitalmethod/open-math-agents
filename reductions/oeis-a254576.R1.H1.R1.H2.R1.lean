import OMAReductions.R_oeis_a254576_R1_H1_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Euler's product formula excludes at most four prime factors.
The even factor contributed by each prime then forces the index to be 1 modulo 96. -/
namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1

private theorem lower_totient (n : ℕ) (hfive : ∀ q ∈ n.primeFactors, 5 ≤ q)
    (hc : n.primeFactors.card ≤ 4) :
    (n : ℚ) * (4 / 5) ^ 4 ≤ (n.totient : ℚ) := by
  have hloc : ∀ q ∈ n.primeFactors, (4 / 5 : ℚ) ≤ 1 - (q : ℚ)⁻¹ := by
    intro q hq
    have hqQ : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hfive q hq
    have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 5) hqQ
    rw [one_div, one_div] at hi
    linarith
  have hprod : (4 / 5 : ℚ) ^ n.primeFactors.card ≤
      ∏ q ∈ n.primeFactors, (1 - (q : ℚ)⁻¹) := by
    simpa only [Finset.prod_const] using
      (Finset.prod_le_prod (s := n.primeFactors)
        (f := fun _ => (4 / 5 : ℚ)) (fun _ _ => by norm_num) hloc)
  have hb : (4 / 5 : ℚ) ^ 4 ≤ (4 / 5 : ℚ) ^ n.primeFactors.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
  rw [Nat.totient_eq_mul_prod_factors]
  exact mul_le_mul_of_nonneg_left (hb.trans hprod) (by positivity)

private theorem totient_even_factors (n : ℕ) (hn : n ≠ 0)
    (hf : ∀ q ∈ n.primeFactors, 5 ≤ q) : 2 ^ n.primeFactors.card ∣ n.totient := by
  classical
  rw [Nat.totient_eq_prod_factorization hn, Nat.prod_factorization_eq_prod_primeFactors]
  have ht := Finset.prod_dvd_prod_of_dvd (s := n.primeFactors) (fun _ => (2 : ℕ))
    (fun q => q ^ (n.factorization q - 1) * (q - 1)) (fun q hq => by
      have hp := (Nat.mem_primeFactors.mp hq).1
      have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by have := hf q hq; omega))
      exact dvd_mul_of_dvd_right (show 2 ∣ q - 1 by omega) _)
  simpa only [Finset.prod_const] using ht

/-- The remaining large-cardinality case where five divides p − 2. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
    5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → 5 ∣ p - 2 →
    p - 1 ≠ Nat.totient (p - 2) * 3

/-- The remaining large-cardinality case where five does not divide p − 2. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
    5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → ¬ 5 ∣ p - 2 →
    p - 1 ≠ Nat.totient (p - 2) * 3

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1.H2 := by
  intro h1 h2 p hp hs h3 he
  have hp7 : 7 ≤ p := by
    by_contra hh
    have hle : p ≤ 6 := by omega
    interval_cases p <;> first
      | (exact (by decide : ¬ Nat.Prime 0) hp)
      | (exact (by decide : ¬ Nat.Prime 1) hp)
      | (exact (by decide : ¬ Nat.Prime 4) hp)
      | (exact (by decide : ¬ Nat.Prime 6) hp)
      | (exact h3 (by decide))
      | (exact (by decide : ¬ (3 - 1 = Nat.totient (3 - 2) * 3)) he)
  let n := p - 2
  have hn5 : 5 ≤ n := by dsimp [n]; omega
  have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hno : n % 2 = 1 := by dsimp [n]; omega
  have hn3 : ¬ 3 ∣ n := h3
  have hf : ∀ q ∈ n.primeFactors, 5 ≤ q := by
    intro q hq
    obtain ⟨hprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hq
    have hlo := hprime.two_le
    by_contra hnq
    have hle : q ≤ 4 := by omega
    interval_cases q
    · omega
    · exact hn3 hdvd
    · exact (by decide : ¬ Nat.Prime 4) hprime
  have hN : n + 1 = n.totient * 3 := by
    change p - 1 = n.totient * 3 at he
    have hx : p - 1 = n + 1 := by dsimp [n]; omega
    rwa [hx] at he
  have hc : 5 ≤ n.primeFactors.card := by
    by_contra hz
    have hb := lower_totient n hf (by omega)
    have heq : (n : ℚ) + 1 = (n.totient : ℚ) * 3 := by exact_mod_cast hN
    have hbound : (5 : ℚ) ≤ n := by exact_mod_cast hn5
    norm_num at hb
    linarith
  have hd32 : 32 ∣ n.totient := by
    exact (Nat.pow_dvd_pow 2 hc).trans (totient_even_factors n (by omega) hf)
  have hdP : 32 ∣ p - 1 := he ▸ dvd_mul_of_dvd_left hd32 3
  have hd3 : 3 ∣ p - 1 := he ▸ dvd_mul_left 3 _
  have hd96 : 96 ∣ p - 1 :=
    (show Nat.Coprime 32 3 by decide).mul_dvd_of_dvd_of_dvd hdP hd3
  have hr : p % 96 = 1 := by omega
  by_cases hm : 5 ∣ p - 2
  · exact h1 p hp hs h3 hc hr hm he
  · exact h2 p hp hs h3 hc hr hm he

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1


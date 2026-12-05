import FormalConjectures.OEIS.«231577»
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

-- Credit: @perturbedmuffin

/-!
Normalize the von Mangoldt weight by log of the candidate value, so a
prime contributes 1 even where the exponential term dominates the
triangular term. The Möbius identity splits the normalized weight at
the binary logarithm of n. For each odd short divisor d, the
divisibility condition is periodic in x, with periods from d and the
multiplicative order of 2 modulo d. The long divisors require a signed
estimate. A separate bound removes the weight on proper prime powers.
-/

namespace OMA.R_OeisA231577_conjecture_R2

open scoped ArithmeticFunction ArithmeticFunction.Moebius BigOperators

private def value (n x : ℕ) : ℕ :=
  2 ^ x + (n - x) * (n - x + 1) / 2

private def candidates (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun x => (n - x) % 4 = 1 ∨ (n - x) % 4 = 2

private noncomputable def smallDivisorSum (n : ℕ) : ℝ :=
  ∑ x ∈ candidates n,
    (∑ d ∈ (value n x).divisors.filter (fun d => d ≤ n.log2 + 1),
      -((μ d : ℝ) * Real.log d)) / Real.log (value n x)

private noncomputable def largeDivisorSum (n : ℕ) : ℝ :=
  ∑ x ∈ candidates n,
    (∑ d ∈ (value n x).divisors.filter (fun d => n.log2 + 1 < d),
      -((μ d : ℝ) * Real.log d)) / Real.log (value n x)

private noncomputable def properPowerWeight (n : ℕ) : ℝ :=
  ∑ x ∈ (candidates n).filter (fun x => ¬ (value n x).Prime),
    Λ (value n x) / Real.log (value n x)

-- The divisor identity is also used in OeisA2407.conjecture.R2.
private theorem sum_moebius_split (m B : ℕ) :
    (∑ d ∈ m.divisors.filter (fun d => d ≤ B), -((μ d : ℝ) * Real.log d)) +
    (∑ d ∈ m.divisors.filter (fun d => B < d), -((μ d : ℝ) * Real.log d)) = Λ m := by
  calc
    _ = ∑ d ∈ m.divisors, -((μ d : ℝ) * Real.log d) := by
      simpa only [not_le] using Finset.sum_filter_add_sum_filter_not m.divisors
        (fun d => d ≤ B) (fun d => -((μ d : ℝ) * Real.log d))
    _ = Λ m := by
      rw [Finset.sum_neg_distrib]
      change -(∑ d ∈ m.divisors, (μ d : ℝ) * ArithmeticFunction.log d) = Λ m
      rw [ArithmeticFunction.sum_moebius_mul_log_eq, neg_neg]

private theorem sum_split (n : ℕ) :
    smallDivisorSum n + largeDivisorSum n =
      ∑ x ∈ candidates n, Λ (value n x) / Real.log (value n x) := by
  unfold smallDivisorSum largeDivisorSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← add_div, sum_moebius_split]

private theorem pos_of_prime (n x : ℕ) (hx : x ∈ Finset.Ico 1 n)
    (hprime : (value n x).Prime) : 0 < OeisA231577.a n := by
  unfold OeisA231577.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨x, hx, by simp [show (2 ^ x + (n - x) * (n - x + 1) / 2).Prime from hprime]⟩

private theorem initial_cases (n : ℕ) (hn : 1 < n) (hsmall : n ≤ 12) : 0 < OeisA231577.a n := by
  interval_cases n
  · exact pos_of_prime 2 1 (by decide) (by norm_num [value])
  · exact pos_of_prime 3 1 (by decide) (by norm_num [value])
  · exact pos_of_prime 4 2 (by decide) (by norm_num [value])
  · exact pos_of_prime 5 3 (by decide) (by norm_num [value])
  · exact pos_of_prime 6 1 (by decide) (by norm_num [value])
  · exact pos_of_prime 7 1 (by decide) (by norm_num [value])
  · exact pos_of_prime 8 3 (by decide) (by norm_num [value])
  · exact pos_of_prime 9 3 (by decide) (by norm_num [value])
  · exact pos_of_prime 10 1 (by decide) (by norm_num [value])
  · exact pos_of_prime 11 5 (by decide) (by norm_num [value])
  · exact pos_of_prime 12 2 (by decide) (by norm_num [value])

private def cancellationScale (C n : ℕ) : ℝ := (C : ℝ) * ((n.log2 : ℝ) + 1)

/-- The small-divisor contribution from the periodic triangular and
exponential residues stays uniformly positive. -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 12 < n → c ≤ smallDivisorSum n

/-- A logarithmic fraction of the small-divisor contribution survives
cancellation by the complementary Möbius terms. -/
def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, 12 < n →
  -(cancellationScale C n) * smallDivisorSum n ≤
    (cancellationScale C n + 1) * largeDivisorSum n

/-- Proper powers account for at most a fixed fraction strictly below
one of the normalized von Mangoldt mass. -/
def H3 : Prop := ∃ D : ℕ, ∀ n : ℕ, 12 < n →
  ((D : ℝ) + 1) * properPowerWeight n ≤
    (D : ℝ) * (smallDivisorSum n + largeDivisorSum n)

theorem main : H1 → H2 → H3 → type_of% @OeisA231577.conjecture := by
  intro hsmall hlarge hpower n hn
  by_cases hpref : n ≤ 12
  · exact initial_cases n hn hpref
  have hn' : 12 < n := by omega
  obtain ⟨c, hc, hsmall⟩ := hsmall
  obtain ⟨C, hC⟩ := hlarge
  obtain ⟨D, hD⟩ := hpower
  have hs : 0 < smallDivisorSum n := lt_of_lt_of_le hc (hsmall n hn')
  let scale := cancellationScale C n
  have hb : -scale * smallDivisorSum n ≤ (scale + 1) * largeDivisorSum n := hC n hn'
  have hpos : 0 < smallDivisorSum n + largeDivisorSum n := by
    have hprod : 0 < (scale + 1) * (smallDivisorSum n + largeDivisorSum n) := by
      nlinarith only [hs, hb]
    exact (mul_pos_iff_of_pos_left (by unfold scale cancellationScale; positivity)).mp hprod
  by_contra hnone
  have hw (x : ℕ) (hx : x ∈ candidates n) : ¬ (value n x).Prime :=
    fun hp => hnone (pos_of_prime n x (Finset.mem_filter.mp hx).1 hp)
  have heq : properPowerWeight n = smallDivisorSum n + largeDivisorSum n := by
    rw [properPowerWeight, Finset.filter_true_of_mem hw, sum_split]
  have hh := hD n hn'
  rw [heq] at hh
  nlinarith

end OMA.R_OeisA231577_conjecture_R2

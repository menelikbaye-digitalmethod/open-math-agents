import FormalConjectures.OEIS.«2407»
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

-- Credit: @perturbedmuffin

/-!
Separate the von Mangoldt sum into short and long Möbius divisor sums.
For the short sum, the polynomial has two roots at primes congruent to
1 modulo 3 and no roots at the other primes. Counting residue classes
turns the main term into a sum weighted by this multiplicative root count.
The large divisors require a signed estimate. The proper prime powers are
sparse for reasons independent of either estimate.
-/

namespace OMA.R_OeisA2407_conjecture_R2

open scoped ArithmeticFunction ArithmeticFunction.Moebius BigOperators

/-- A positive main term for the contribution of divisors up to the square root
of the block length. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ B ≥ N,
    c * B ≤
      ∑ k ∈ Finset.Ico B (2 * B),
        ∑ d ∈ (3 * k * (k + 1) + 1).divisors.filter (fun d => d ^ 2 ≤ B),
          -((μ d : ℝ) * Real.log d)

/-- The long divisor contribution cannot cancel a fixed positive multiple
of the block length in every sufficiently late block. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ B ≥ N,
    0 ≤ ε * B +
      ∑ k ∈ Finset.Ico B (2 * B),
        ∑ d ∈ (3 * k * (k + 1) + 1).divisors.filter (fun d => B < d ^ 2),
          -((μ d : ℝ) * Real.log d)

/-- The von Mangoldt weight from proper prime powers is sublinear.
For squares, the identity (2a)^2 − 3(2k+1)^2 = 1 separates distinct solutions.
For exponents at least three, count bases up to a constant times B^(2/3)
and exponents up to a constant times log B. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ B ≥ N,
    (∑ k ∈ (Finset.Ico B (2 * B)).filter (fun k => ¬ (3 * k * (k + 1) + 1).Prime),
      Λ (3 * k * (k + 1) + 1)) ≤ ε * B

lemma sum_moebius_split (n B : ℕ) :
    (∑ d ∈ n.divisors.filter (fun d => d ^ 2 ≤ B), -((μ d : ℝ) * Real.log d)) +
    (∑ d ∈ n.divisors.filter (fun d => B < d ^ 2), -((μ d : ℝ) * Real.log d)) = Λ n := by
  calc
    _ = ∑ d ∈ n.divisors, -((μ d : ℝ) * Real.log d) := by
      simpa only [not_le] using Finset.sum_filter_add_sum_filter_not n.divisors
        (fun d => d ^ 2 ≤ B) (fun d => -((μ d : ℝ) * Real.log d))
    _ = Λ n := by
      rw [Finset.sum_neg_distrib]
      change -(∑ d ∈ n.divisors, (μ d : ℝ) * ArithmeticFunction.log d) = Λ n
      rw [ArithmeticFunction.sum_moebius_mul_log_eq, neg_neg]

theorem main : H1 → H2 → H3 → type_of% @OeisA2407.conjecture := by
  intro shortEstimate longEstimate powerEstimate hfinite
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove hfinite
  obtain ⟨c, hc, N₁, h₁⟩ := shortEstimate
  obtain ⟨N₃, h₃⟩ := powerEstimate (c / 4) (by positivity)
  obtain ⟨B, hB, hlong⟩ := longEstimate (c / 4) (by positivity) (M + N₁ + N₃ + 1)
  let F := fun k : ℕ => 3 * k * (k + 1) + 1
  let block := Finset.Ico B (2 * B)
  let short := ∑ k ∈ block,
    ∑ d ∈ (F k).divisors.filter (fun d => d ^ 2 ≤ B), -((μ d : ℝ) * Real.log d)
  let long := ∑ k ∈ block,
    ∑ d ∈ (F k).divisors.filter (fun d => B < d ^ 2), -((μ d : ℝ) * Real.log d)
  have hbpos : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hshort : c * B ≤ short := h₁ B (by omega)
  have hlarge : 0 ≤ (c / 4) * B + long := hlong
  have hsum : short + long = ∑ k ∈ block, Λ (F k) := by
    dsimp only [short, long]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => sum_moebius_split (F k) B
  have hall (k : ℕ) (hk : k ∈ block) : ¬ (F k).Prime := by
    intro hp
    have hk' := (Finset.mem_Ico.mp hk).1
    have hle : k ≤ F k := by
      have h := Nat.mul_le_mul_left (3 * k) (show 1 ≤ k + 1 by omega)
      rw [Nat.mul_one] at h
      dsimp [F]
      omega
    have hA : OeisA2407.A (F k) :=
      ⟨hp, k, by omega, by dsimp [F]; ring⟩
    exact (not_lt_of_ge (hM hA)) (show M < F k by omega)
  have hproper : (∑ k ∈ block.filter (fun k => ¬ (F k).Prime), Λ (F k)) ≤ (c / 4) * B :=
    h₃ B (by omega)
  rw [Finset.filter_true_of_mem hall] at hproper
  rw [← hsum] at hproper
  linarith [mul_pos hc hbpos]

end OMA.R_OeisA2407_conjecture_R2

import FormalConjectures.Mathoverflow.«434111»
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

-- Reduction MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence.R4
-- Credit: @perturbedmuffin

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R4

open MathOverflow434111 Filter Asymptotics
open scoped ArithmeticFunction Classical

/-- The unnormalized von Mangoldt sum on the even prime sums has mean 2. -/
def H1 : Prop :=
  (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m, Λ (S (2 * k)) / 2) ~[atTop]
    (fun m : ℕ => (m : ℝ))

/-- On the prime hits, replacing half the logarithm of the term by the logarithm
of the upper index has sublinear total absolute error. -/
def H2 : Prop :=
  (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m,
    if (S (2 * k)).Prime then |Real.log (m : ℝ) - Real.log (S (2 * k)) / 2| else 0)
    =o[atTop] (fun m : ℕ => (m : ℝ))

/-- Nonprime prime powers contribute sublinearly to the unnormalized sum. -/
def H3 : Prop :=
  (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m,
    if (S (2 * k)).Prime then 0 else Λ (S (2 * k)) / 2)
    =o[atTop] (fun m : ℕ => (m : ℝ))

theorem subtract_prime_powers (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, Λ (S (2 * k)) / 2) -
      (∑ k ∈ Finset.Icc 1 m, if (S (2 * k)).Prime then 0 else Λ (S (2 * k)) / 2) =
    ∑ k ∈ Finset.Icc 1 m, if (S (2 * k)).Prime then Real.log (S (2 * k)) / 2 else 0 := by
  classical
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hp : (S (2 * k)).Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [hp]

theorem replacement_cost (m : ℕ) :
    |Real.log (m : ℝ) * (((Finset.Icc 1 m).filter (fun k => (S (2 * k)).Prime)).card : ℝ) -
      (∑ k ∈ Finset.Icc 1 m, if (S (2 * k)).Prime then Real.log (S (2 * k)) / 2 else 0)| ≤
      ∑ k ∈ Finset.Icc 1 m,
        if (S (2 * k)).Prime then |Real.log (m : ℝ) - Real.log (S (2 * k)) / 2| else 0 := by
  classical
  rw [← Finset.sum_boole (fun k => (S (2 * k)).Prime) (Finset.Icc 1 m) (R := ℝ),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro k _
  by_cases hp : (S (2 * k)).Prime <;> simp [hp]

theorem main : H1 → H2 → H3 →
    type_of% @MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence := by
  intro hMangoldt hReplace hPowers
  unfold H1 at hMangoldt
  unfold H2 at hReplace
  unfold H3 at hPowers
  let logPrimes : ℕ → ℝ := fun m =>
    ∑ k ∈ Finset.Icc 1 m, if (S (2 * k)).Prime then Real.log (S (2 * k)) / 2 else 0
  let scaledCount : ℕ → ℝ := fun m =>
    Real.log (m : ℝ) * (((Finset.Icc 1 m).filter (fun k => (S (2 * k)).Prime)).card : ℝ)
  have hPrime : logPrimes ~[atTop] (fun m : ℕ => (m : ℝ)) :=
    (hMangoldt.sub_isLittleO hPowers).congr_left
      (Eventually.of_forall subtract_prime_powers)
  have hError :
      (fun m => scaledCount m - logPrimes m) =o[atTop] (fun m : ℕ => (m : ℝ)) := by
    refine (IsBigO.of_bound' (Eventually.of_forall fun m => ?_)).trans_isLittleO hReplace
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (replacement_cost m).trans (le_abs_self _)
  have hScaled : scaledCount ~[atTop] (fun m : ℕ => (m : ℝ)) :=
    (hPrime.add_isLittleO hError).congr_left (Eventually.of_forall fun m => by
      simp only [Pi.add_apply]
      ring)
  refine (hScaled.div (IsEquivalent.refl (l := atTop) (u := fun m : ℕ => Real.log (m : ℝ)))).congr_left ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
  have hm' : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hLog := (Real.log_pos hm').ne'
  simp only [Pi.div_apply, scaledCount]
  rw [mul_comm, mul_div_cancel_right₀ _ hLog]

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R4

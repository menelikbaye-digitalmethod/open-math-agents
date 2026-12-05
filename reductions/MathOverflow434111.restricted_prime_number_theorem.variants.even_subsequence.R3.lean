import FormalConjectures.Mathoverflow.«434111»
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Prime.Nth

/-! Reduce the even-subsequence conjecture to a von Mangoldt-weighted count and a prime-power correction. -/

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R3

open MathOverflow434111 Filter Asymptotics
open scoped ArithmeticFunction Classical

private lemma weighted_sub_nonprime_eq_card (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, Λ (S (2 * k)) / Real.log (S (2 * k))) -
        (∑ k ∈ Finset.Icc 1 m,
          if Nat.Prime (S (2 * k)) then 0 else Λ (S (2 * k)) / Real.log (S (2 * k))) =
      (((Finset.Icc 1 m).filter (fun k => Nat.Prime (S (2 * k)))).card : ℝ) := by
  classical
  rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_boole (fun k => Nat.Prime (S (2 * k))) (Finset.Icc 1 m) (R := ℝ)]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hp : Nat.Prime (S (2 * k))
  · have hpos : 0 < (S (2 * k) : ℝ) := by exact_mod_cast hp.pos
    have hne : (S (2 * k) : ℝ) ≠ 1 := by exact_mod_cast hp.ne_one
    have hlog : Real.log (S (2 * k)) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hpos hne
    rw [if_pos hp, if_pos hp, sub_zero, ArithmeticFunction.vonMangoldt_apply_prime hp,
      div_self hlog]
  · rw [if_neg hp, if_neg hp, sub_self]

def H1 : Prop :=
  (fun m : ℕ =>
    ∑ k ∈ Finset.Icc 1 m, Λ (S (2 * k)) / Real.log (S (2 * k))) ~[atTop]
    (fun m : ℕ => (m : ℝ) / Real.log m)

def H2 : Prop :=
  (fun m : ℕ =>
    ∑ k ∈ Finset.Icc 1 m,
      if Nat.Prime (S (2 * k)) then 0 else Λ (S (2 * k)) / Real.log (S (2 * k))) =o[atTop]
    (fun m : ℕ => (m : ℝ) / Real.log m)

theorem main : H1 → H2 →
    type_of% @MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence := by
  intro hW hQ
  unfold H1 at hW
  unfold H2 at hQ
  refine (hW.sub_isLittleO hQ).congr_left ?_
  exact Filter.Eventually.of_forall fun m => weighted_sub_nonprime_eq_card m

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R3

import OMAStatements.S_oeis_a002124
import Mathlib

namespace OMA.P_oeis_a002124

open OMA.S_oeis_a002124

lemma comps_zero : {l | IsOddPrimeComp 0 l} = {[]} := by
  ext (_ | ⟨a, t⟩) <;> simp +contextual [IsOddPrimeComp]

lemma comps_succ (m : ℕ) : {l | IsOddPrimeComp (m + 1) l} =
    ⋃ p ∈ ((Finset.range (m + 2)).filter fun p => p.Prime ∧ p % 2 = 1 : Set ℕ),
      List.cons p '' {t | IsOddPrimeComp (m + 1 - p) t} := by
  ext (_ | ⟨p, t⟩) <;> simp [IsOddPrimeComp]
  grind

lemma comps_finite (n : ℕ) : {l | IsOddPrimeComp n l}.Finite := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · simp [comps_zero]
    · rw [comps_succ]
      exact (Finset.finite_toSet _).biUnion fun p hp => (ih _ (by simp at hp; have := hp.2.1.pos; omega)).image _

lemma A002124_succ (m : ℕ) : A002124 (m + 1) =
    ∑ p ∈ (Finset.range (m + 2)).filter (fun p => p.Prime ∧ p % 2 = 1), A002124 (m + 1 - p) := by
  rw [A002124, comps_succ, Set.Finite.ncard_biUnion (Set.toFinite _) (fun _ _ => (comps_finite _).image _),
    finsum_mem_coe_finset]
  · exact Finset.sum_congr rfl fun p _ => Set.ncard_image_of_injective _ List.cons_injective
  · intro p _ q _ hne
    exact Set.disjoint_left.2 (by rintro _ ⟨t1, _, rfl⟩ ⟨t2, _, h⟩; exact hne (List.cons.inj h).1.symm)

open PowerSeries in
/-- The claimed identity reads `Q * A = 1 - X ^ 6`, while `A = 1 + P * A` for the series `P` of odd primes;
together they force `(1 - P) * (1 - X ^ 6) = Q`, which fails at the coefficient of `X ^ 25`
(`25` is not prime but `19` is). -/
theorem disproof : ¬ type_of% @OMA.S_oeis_a002124.main := by
  intro h
  set A : ℤ⟦X⟧ := mk fun n => (A002124 n : ℤ)
  set P : ℤ⟦X⟧ := mk fun n => if n.Prime ∧ n % 2 = 1 then 1 else 0
  have hA : A = 1 + P * A := by
    ext (_ | m)
    · simp [A, P, A002124, comps_zero]
    · rw [map_add, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i P * coeff j A)]
      simp [A, P, A002124_succ, Finset.sum_filter]
  have := congrArg (coeff 25) (show (1 - P) * (1 - X ^ 6) = 1 - X ^ 3 - X ^ 5 - X ^ 6 - X ^ 7 + X ^ 9 by
    linear_combination (P - 1) * h + (1 - X ^ 3 - X ^ 5 - X ^ 6 - X ^ 7 + X ^ 9) * hA)
  norm_num [P, mul_sub, coeff_mul_X_pow', coeff_X_pow] at this

end OMA.P_oeis_a002124

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002124.main) := OMA.P_oeis_a002124.disproof

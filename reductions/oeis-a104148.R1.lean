import OMAStatements.S_oeis_a104148
import Mathlib

/-!
# A104148: the gap at `n^3` from a Cramér-type prime-gap bound at cubes

The target asks for a constant `C` with `a(n) ≤ C * log^2(n+2)` eventually, where `a(n)` is the
distance from `(n+2)^3` to the largest prime or square below it.

`main` proves these cases unconditionally for every `n`:

* if `(n+2)^3 - 1` is prime or a square, it is the largest candidate below the cube, so `a(n) = 1`;
* else if `(n+2)^3 - 2` is prime or a square, likewise `a(n) = 2`;
* otherwise a prime `p` within `C * log^2(n+2)` of the cube certifies `a(n) ≤ C * log^2(n+2)`,
  since the largest candidate is at least `p`.

Only the third case remains. `H1` and `H2` are exactly the Cramér-type prime-gap bound at cubes
(`(log x)^2`, not the unconditional `x^0.525` of Baker–Harman–Pintz) in that residual case, for
even and odd `n` respectively; each is a strict restriction of Cramér's conjecture at cubes, since
the two proved cases are excluded and only one parity class is covered. Cramér's conjecture is
open, so the target has no unconditional proof.
-/

namespace OMA.R_oeis_a104148_R1

open OMA.S_oeis_a104148

/-- Cramér-type prime-gap bound at the cubes with even index, in the residual case. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, Even n →
    ¬ (((n + 2) ^ 3 - 1).Prime ∨ ∃ k : ℕ, (n + 2) ^ 3 - 1 = k ^ 2) →
    ¬ (((n + 2) ^ 3 - 2).Prime ∨ ∃ k : ℕ, (n + 2) ^ 3 - 2 = k ^ 2) →
    ∃ p : ℕ, p.Prime ∧ p < (n + 2) ^ 3 ∧
      (((n + 2) ^ 3 - p : ℕ) : ℝ) ≤ C * (Real.log ((n : ℝ) + 2)) ^ 2

/-- Cramér-type prime-gap bound at the cubes with odd index, in the residual case. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, Odd n →
    ¬ (((n + 2) ^ 3 - 1).Prime ∨ ∃ k : ℕ, (n + 2) ^ 3 - 1 = k ^ 2) →
    ¬ (((n + 2) ^ 3 - 2).Prime ∨ ∃ k : ℕ, (n + 2) ^ 3 - 2 = k ^ 2) →
    ∃ p : ℕ, p.Prime ∧ p < (n + 2) ^ 3 ∧
      (((n + 2) ^ 3 - p : ℕ) : ℝ) ≤ C * (Real.log ((n : ℝ) + 2)) ^ 2

/-- Every prime or square below the cube is at most the chosen maximum. -/
lemma le_previousPrimeOrSquare {n m : ℕ}
    (hm : m.Prime ∨ ∃ k : ℕ, m = k ^ 2) (hm1 : 1 ≤ m) (hm2 : m ≤ (n + 2) ^ 3 - 1) :
    m ≤ previousPrimeOrSquare n := by
  classical
  unfold previousPrimeOrSquare
  exact Finset.le_max'
    ((Finset.Icc 1 ((n + 2) ^ 3 - 1)).filter (fun m => m.Prime ∨ ∃ k : ℕ, m = k ^ 2)) m
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm2⟩, hm⟩)

/-- The cube is at least `8`. -/
lemma cube_ge_eight (n : ℕ) : 8 ≤ (n + 2) ^ 3 := by
  have h2 : 2 ≤ n + 2 := by omega
  have h8 : 2 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left h2 3
  norm_num at h8
  omega

/-- A prime or square at the top of the range is the maximum. -/
lemma eq_top_of_mem {n : ℕ}
    (h : ((n + 2) ^ 3 - 1).Prime ∨ ∃ k : ℕ, (n + 2) ^ 3 - 1 = k ^ 2) :
    previousPrimeOrSquare n = (n + 2) ^ 3 - 1 := by
  classical
  unfold previousPrimeOrSquare
  refine le_antisymm
    (Finset.max'_le _ _ _ (fun y hy => (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2)) ?_
  exact Finset.le_max'
    ((Finset.Icc 1 ((n + 2) ^ 3 - 1)).filter (fun m => m.Prime ∨ ∃ k : ℕ, m = k ^ 2))
    ((n + 2) ^ 3 - 1)
    (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by have := cube_ge_eight n; omega, le_rfl⟩, h⟩)

/-- A prime or square one below the top of the range is the maximum. -/
lemma eq_second_of_mem {n : ℕ}
    (hnot : ¬ (((n + 2) ^ 3 - 1).Prime ∨ ∃ k : ℕ, (n + 2) ^ 3 - 1 = k ^ 2))
    (h : ((n + 2) ^ 3 - 2).Prime ∨ ∃ k : ℕ, (n + 2) ^ 3 - 2 = k ^ 2) :
    previousPrimeOrSquare n = (n + 2) ^ 3 - 2 := by
  classical
  unfold previousPrimeOrSquare
  refine le_antisymm (Finset.max'_le _ _ _ (fun y hy => ?_)) (Finset.le_max'
    ((Finset.Icc 1 ((n + 2) ^ 3 - 1)).filter (fun m => m.Prime ∨ ∃ k : ℕ, m = k ^ 2))
    ((n + 2) ^ 3 - 2)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := cube_ge_eight n; omega, by omega⟩, h⟩))
  have hy1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
  have hy2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
  have hyp := (Finset.mem_filter.mp hy).2
  rcases Nat.lt_or_ge y ((n + 2) ^ 3 - 1) with hlt | hge
  · omega
  · have hyx : y = (n + 2) ^ 3 - 1 := le_antisymm hy2 hge
    exact absurd (hyx ▸ hyp) hnot

/-- `log^2` at `2` is a lower bound at every index. -/
lemma log_sq_ge (n : ℕ) : (Real.log 2) ^ 2 ≤ (Real.log ((n : ℝ) + 2)) ^ 2 := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hlog : Real.log 2 ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (by norm_num) h2
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a104148.main := by
  rintro ⟨C1, hC1, h1⟩ ⟨C2, hC2, h2⟩
  refine ⟨max (max C1 C2) 8, le_trans (le_trans hC1 (le_max_left _ _)) (le_max_left _ _), ?_⟩
  refine Filter.Eventually.of_forall (fun n => ?_)
  have hC8 : (8 : ℝ) ≤ max (max C1 C2) 8 := le_max_right _ _
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hsq := log_sq_ge n
  have hprod : (8 : ℝ) * (Real.log 2) ^ 2 ≤
      max (max C1 C2) 8 * (Real.log ((n : ℝ) + 2)) ^ 2 :=
    mul_le_mul hC8 hsq (by positivity) (by norm_num)
  have key1 : (1 : ℝ) ≤ max (max C1 C2) 8 * (Real.log ((n : ℝ) + 2)) ^ 2 := by nlinarith
  have key2 : (2 : ℝ) ≤ max (max C1 C2) 8 * (Real.log ((n : ℝ) + 2)) ^ 2 := by nlinarith
  have step : ∀ C : ℝ, C ≤ max (max C1 C2) 8 →
      (∃ p : ℕ, p.Prime ∧ p < (n + 2) ^ 3 ∧
        (((n + 2) ^ 3 - p : ℕ) : ℝ) ≤ C * (Real.log ((n : ℝ) + 2)) ^ 2) →
      (gap n : ℝ) ≤ max (max C1 C2) 8 * (Real.log ((n : ℝ) + 2)) ^ 2 := by
    rintro C hC ⟨p, hpp, hpx, hbound⟩
    have hm : p ≤ previousPrimeOrSquare n :=
      le_previousPrimeOrSquare (Or.inl hpp) (by have := hpp.two_le; omega) (by omega)
    have hsub : (n + 2) ^ 3 - previousPrimeOrSquare n ≤ (n + 2) ^ 3 - p :=
      Nat.sub_le_sub_left hm _
    have hcast : (((n + 2) ^ 3 - previousPrimeOrSquare n : ℕ) : ℝ) ≤
        (((n + 2) ^ 3 - p : ℕ) : ℝ) := by exact_mod_cast hsub
    have hsq0 : (0 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ 2 := sq_nonneg _
    have hle : C * (Real.log ((n : ℝ) + 2)) ^ 2 ≤
        max (max C1 C2) 8 * (Real.log ((n : ℝ) + 2)) ^ 2 :=
      mul_le_mul_of_nonneg_right hC hsq0
    have hgap : gap n = (n + 2) ^ 3 - previousPrimeOrSquare n := rfl
    rw [hgap]
    calc (((n + 2) ^ 3 - previousPrimeOrSquare n : ℕ) : ℝ)
        ≤ (((n + 2) ^ 3 - p : ℕ) : ℝ) := hcast
      _ ≤ C * (Real.log ((n : ℝ) + 2)) ^ 2 := hbound
      _ ≤ max (max C1 C2) 8 * (Real.log ((n : ℝ) + 2)) ^ 2 := hle
  by_cases hA : ((n + 2) ^ 3 - 1).Prime ∨ ∃ k : ℕ, (n + 2) ^ 3 - 1 = k ^ 2
  · have hgap : gap n = 1 := by
      unfold gap
      rw [eq_top_of_mem hA]
      exact Nat.sub_sub_self (by have := cube_ge_eight n; omega)
    rw [hgap]
    push_cast
    linarith
  · by_cases hB : ((n + 2) ^ 3 - 2).Prime ∨ ∃ k : ℕ, (n + 2) ^ 3 - 2 = k ^ 2
    · have hgap : gap n = 2 := by
        unfold gap
        rw [eq_second_of_mem hA hB]
        exact Nat.sub_sub_self (by have := cube_ge_eight n; omega)
      rw [hgap]
      push_cast
      linarith
    · by_cases hn : Even n
      · exact step C1 (le_trans (le_max_left _ _) (le_max_left _ _)) (h1 n hn hA hB)
      · exact step C2 (le_trans (le_max_right _ _) (le_max_left _ _))
          (h2 n (Nat.not_even_iff_odd.mp hn) hA hB)

end OMA.R_oeis_a104148_R1

import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1

/-!
# Reduction through the average over charge signs

At fixed sites and fixed charge magnitudes, independent choices of the charge
signs are represented by the signs of auxiliary distances in one polynomial
system. The first hypothesis bounds the total count in that shared system.
The second controls how much the count for a particular sign choice can exceed
the average. The shared root budget alone does not control that concentration.
-/

open scoped BigOperators

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R2

open Arxiv.«2607.27197»

/-- Cubic sign-average bound, stated without division. For the signed-radius
system, the (n) distance equations have degree two, and the three field
equations obtained by clearing denominators have degree (3n-2). A
nondegenerate equilibrium lifts to a simple root. Distinct sign choices
give disjoint lifts, so the Bézout budget applies to their total. The bound
uses ((6n)^3), which also allows an argument by perturbation with pure
powers of degree (6n) followed by monomial reduction. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∑ ε : Fin n → Bool,
      (nondegenerateEquilibria (fun j => if ε j then |q j| else -|q j|) a).encard) ≤
        ((2 ^ n : ℕ) : ℕ∞) * (((6 * n) ^ 3 : ℕ) : ℕ∞)

/-- Polynomial comparison of the original count to one plus the sign
average for its fixed sites and magnitudes. The added one keeps the
comparison scale away from zero. This remains open and is implied by a
polynomial worst-case bound. -/
def H2 : Prop :=
  ∃ A d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    affineSpan ℝ (Set.range a) = ⊤ →
    ((2 ^ n : ℕ) : ℕ∞) * (equilibria q a).encard ≤
      ((A * n ^ d : ℕ) : ℕ∞) *
        ((∑ ε : Fin n → Bool,
          (nondegenerateEquilibria (fun j => if ε j then |q j| else -|q j|) a).encard) +
            ((2 ^ n : ℕ) : ℕ∞))

theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1.H3 := by
  intro havg hcomp
  obtain ⟨A, d, hcomp⟩ := hcomp
  refine ⟨A * 217, d + 3, ?_⟩
  intro n hn q a ha hq hnd hspan
  let N : ℕ∞ := ((2 ^ n : ℕ) : ℕ∞)
  let M : ℕ∞ := ∑ ε : Fin n → Bool,
    (nondegenerateEquilibria (fun j => if ε j then |q j| else -|q j|) a).encard
  have hN0 : N ≠ 0 := by simp [N]
  have hNtop : N ≠ ⊤ := by simp [N]
  have hOne : 1 ≤ n ^ 3 := Nat.succ_le_of_lt (pow_pos hn _)
  have hCube : (6 * n) ^ 3 + 1 ≤ 217 * n ^ 3 := by
    calc
      (6 * n) ^ 3 + 1 = 216 * n ^ 3 + 1 := by norm_num [mul_pow]
      _ ≤ 216 * n ^ 3 + n ^ 3 := Nat.add_le_add_left hOne _
      _ = 217 * n ^ 3 := by rw [← Nat.succ_mul]
  have hCube' : (((6 * n) ^ 3 + 1 : ℕ) : ℕ∞) ≤ ((217 * n ^ 3 : ℕ) : ℕ∞) := by
    exact_mod_cast hCube
  have hM : M + N ≤ N * ((217 * n ^ 3 : ℕ) : ℕ∞) := by
    calc
      M + N ≤ N * (((6 * n) ^ 3 : ℕ) : ℕ∞) + N := add_le_add_left (havg n hn q a ha hq) N
      _ = N * (((6 * n) ^ 3 + 1 : ℕ) : ℕ∞) := by simp [mul_add]
      _ ≤ N * ((217 * n ^ 3 : ℕ) : ℕ∞) := (ENat.mul_le_mul_left_iff hN0 hNtop).mpr hCube'
  have hscaled : ((A * n ^ d : ℕ) : ℕ∞) * (M + N) ≤
      ((A * n ^ d : ℕ) : ℕ∞) * (N * ((217 * n ^ 3 : ℕ) : ℕ∞)) := by
    by_cases hA : A = 0
    · simp [hA]
    · have hAn : ((A * n ^ d : ℕ) : ℕ∞) ≠ 0 := by
        exact_mod_cast (mul_ne_zero hA (pow_ne_zero d hn.ne'))
      exact (ENat.mul_le_mul_left_iff hAn (ENat.natCast_ne_top _)).mpr hM
  have hExp : (A * n ^ d) * (217 * n ^ 3) = A * 217 * n ^ (d + 3) := by
    rw [pow_add]
    ac_rfl
  apply (ENat.mul_le_mul_left_iff hN0 hNtop).mp
  calc
    N * (equilibria q a).encard ≤ ((A * n ^ d : ℕ) : ℕ∞) * (M + N) :=
      hcomp n hn q a ha hq hnd hspan
    _ ≤ ((A * n ^ d : ℕ) : ℕ∞) * (N * ((217 * n ^ 3 : ℕ) : ℕ∞)) := hscaled
    _ = N * ((A * 217 * n ^ (d + 3) : ℕ) : ℕ∞) := by
      rw [mul_left_comm, ← Nat.cast_mul, hExp]

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R2

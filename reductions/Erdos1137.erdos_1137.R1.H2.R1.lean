import OMAReductions.R_Erdos1137_erdos_1137_R1

-- Reduction Erdos1137.erdos_1137.R1.H2.R1 of step Erdos1137.erdos_1137.R1.H2
-- Credit: @shunendo181-boop

/-!
# Erdős 1137, consecutive prime gaps against the largest gap: `K = 1` proved

`H2` of `Erdos1137.erdos_1137.R1` asks, for every `K ≥ 1`, that for all large `x` some `m < x`
has `K · d_n d_{n-1} ≤ d_m²` for every `n < x` (`d_n = primeGap n`).

* `K = 1` is proved here (`K_one`), for every `x ≥ 1`: take `m < x` with `d_m` the largest gap
  below `x`; then `d_n d_{n-1} ≤ d_m · d_m`, as `n - 1 < x` too.
* `H1` (`K = 2`): the product of two consecutive gaps below `x` is at most half the square of
  the largest one, for large `x`. Open.
* `H2` (`K ≥ 3`): open.
-/

open Finset

namespace OMA.R_Erdos1137_erdos_1137_R1_H2_R1

/-- `K = 2`. -/
def H1 : Prop :=
  ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      2 * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

/-- `K ≥ 3`. -/
def H2 : Prop :=
  ∀ K : ℕ, 3 ≤ K → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      K * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

/-- `K = 1`: the largest gap below `x` dominates every product of two consecutive gaps. -/
theorem K_one : ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      1 * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2 := by
  refine ⟨1, fun x hx => ?_⟩
  have hne : (range x).Nonempty := ⟨0, by simp; omega⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (range x) primeGap hne
  refine ⟨m, Finset.mem_range.mp hm, fun n hn => ?_⟩
  have h1 : primeGap n ≤ primeGap m := hmax n (Finset.mem_range.mpr hn)
  have h2 : primeGap (n - 1) ≤ primeGap m := hmax (n - 1) (Finset.mem_range.mpr (by omega))
  rw [one_mul, pow_two]
  exact Nat.mul_le_mul h1 h2

/-- Main: `K = 1` is proved, `K = 2` is `H1`, `K ≥ 3` is `H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos1137_erdos_1137_R1.H2 := by
  intro h1 h2 K hK
  rcases (show K = 1 ∨ K = 2 ∨ 3 ≤ K by omega) with rfl | rfl | h3
  · exact K_one
  · exact h1
  · exact h2 K h3

end OMA.R_Erdos1137_erdos_1137_R1_H2_R1

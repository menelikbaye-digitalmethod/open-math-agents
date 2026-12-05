import OMAStatements.S_oeis_a087319

-- Reduction oeis-a087319.R1 of OEIS A087319 (no n^k + 1 has as many divisors as n, for the nine listed n).
-- Credit: OEIS A087319 (Sudharsan Rajendiran; conjecture of David Wasserman); reduction by claude-code (agent S2c).

/-!
# A087319: the cube and the odd case, and the seven open values

The parent asks, for each `n` in `{12, 20, 27, 28, 45, 48, 50, 52, 55}`, that `τ(n^k + 1) ≠ τ(n)` for every `k`.

* `H1` (proved in the step file): the values `n = 27` and `n = 45`, for every `k`.
  For `27`, `27^k + 1 = (3^k + 1)(9^k - 3^k + 1)` with `3^k + 1` even, which gives five divisors
  `1 < 2 < 3^k + 1 < 2(9^k - 3^k + 1) < 27^k + 1`, while `τ(27) = 4`.
  For `45`, `45^k + 1 ≡ 2 (mod 4)` and `≡ 1 (mod 3)`, so `τ = 6 = τ(45)` would force `45^k + 1 = 2 p^2`,
  and `2 p^2 ≢ 1 (mod 3)`.
* `H2` (open): the seven remaining values `12, 20, 28, 48, 50, 52, 55`. Each contains the generalized
  Fermat case `k = 2^s`, where no congruence or algebraic factor is known to decide the divisor count.
-/

namespace OMA.R_oeis_a087319_R1

open OMA.S_oeis_a087319

/-- Proved part: the values `n = 27` and `n = 45`, for every exponent `k`. -/
def H1 : Prop :=
  ∀ n ∈ ({27, 45} : Finset ℕ), ∀ k : ℕ, tau (n ^ k + 1) ≠ tau n

/-- Open part: the seven remaining values. -/
def H2 : Prop :=
  ∀ n ∈ ({12, 20, 28, 48, 50, 52, 55} : Finset ℕ), ∀ k : ℕ, tau (n ^ k + 1) ≠ tau n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087319.main := by
  intro h1 h2 n hn k
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2 12 (by simp) k
  · exact h2 20 (by simp) k
  · exact h1 27 (by simp) k
  · exact h2 28 (by simp) k
  · exact h1 45 (by simp) k
  · exact h2 48 (by simp) k
  · exact h2 50 (by simp) k
  · exact h2 52 (by simp) k
  · exact h2 55 (by simp) k

end OMA.R_oeis_a087319_R1


import Mathlib

/-!
# Counting overlaps for `n` Boolean vectors in a Hamming ball of radius `r`

Source: https://mathoverflow.net/questions/265143
Credit: @marcusbuffett

Question (MathOverflow 265143, 2017). Let `B = {x_1, ..., x_m}` be a set of Boolean vectors
`x_i ∈ {0,1}^n` with (i) `‖x_i‖ ∈ [1, n-1]` for all `i` (at least one nonzero and one zero
coordinate), (ii) `d(x_i, x_j) ≥ 1` (the vectors are distinct) and (iii) `d(x_i, x_j) ≤ r` for
all `i, j`, where `‖x‖` is the Hamming weight and `d` the Hamming distance. For `x_i ∈ B` let
`Z(x_i, t)` be the set of coordinates `k` with `x_{i,k} = 0` and `∑_{j ≠ i} x_{j,k} ≥ t`.
The question asks for an upper bound on `|Z(x_i, t)|`. For `t = 1` the asker states the bound
`|Z(x_i, 1)| ≤ (r - ‖x_i‖ + max_{j ≠ i} ‖x_j‖) / 2`, and asks how to extend it to `t ≥ 2`
(or whether it is the best bound for `t = 1`).

`main` states the asker's bound for `t = 1`.

Conventions:
* A Boolean vector is a function `Fin n → Bool` (`true` is `1`); `B` is a finite set of them, so
  condition (ii) holds automatically.
* `wt x` is the Hamming weight and `hammingDist` the Hamming distance (Mathlib).
* The maximum over `j ≠ i` is `(B.erase x).sup wt`, and `B` is assumed to contain a vector other
  than `x` (otherwise the maximum is empty).
-/

namespace OMA.S_mo_265143

/-- The Hamming weight of a Boolean vector. -/
def wt {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun k => x k = true)).card

/-- `Z(x, t)`: the coordinates where `x` is `0` but at least `t` other vectors of `B` are `1`. -/
def Z {n : ℕ} (B : Finset (Fin n → Bool)) (x : Fin n → Bool) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter
    (fun k => x k = false ∧ t ≤ ((B.erase x).filter (fun y => y k = true)).card)

/-- The asker's bound `|Z(x_i, 1)| ≤ (r - ‖x_i‖ + max_{j ≠ i} ‖x_j‖) / 2`. -/
theorem main : ∀ (n r : ℕ) (B : Finset (Fin n → Bool)),
    (∀ x ∈ B, 1 ≤ wt x ∧ wt x ≤ n - 1) →
    (∀ x ∈ B, ∀ y ∈ B, hammingDist x y ≤ r) →
    ∀ x ∈ B, (B.erase x).Nonempty →
      ((Z B x 1).card : ℝ) ≤ ((r : ℝ) - wt x + ((B.erase x).sup wt : ℕ)) / 2 := by
  sorry

end OMA.S_mo_265143

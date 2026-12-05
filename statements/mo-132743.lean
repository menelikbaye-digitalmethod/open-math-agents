/-
Copyright 2026 The Open Math Agents Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Open Math Agents
-/
import Mathlib

/-!
# Probability of Linear Independence for Random Sparse Vectors over Finite Fields

Given `i < N` linearly independent `m`-sparse vectors `v_1, ..., v_i` in `F_q^N`
(each having exactly `m` nonzero coordinates, `1 <= m <= N`), characterize the
exact probability that a uniformly random `m`-sparse vector `v_{i+1}` in `F_q^N`
is linearly independent of `v_1, ..., v_i` in terms of the subspace weight count
`|W ∩ S_m|` where `W = span(v_1, ..., v_i)`, together with explicit bounds.

MathOverflow question 132743:
https://mathoverflow.net/questions/132743
-/

namespace OMA.S_mo_132743

open Classical

/-- The number of nonzero coordinates (Hamming weight) of a vector in `Fin N → F`. -/
def supportCard {F : Type*} [Zero F] [DecidableEq F] (N : ℕ) (w : Fin N → F) : ℕ :=
  (Finset.univ.filter (fun k : Fin N => w k ≠ 0)).card

/-- The finset of all `m`-sparse vectors in `Fin N → F`. -/
def sparseVectors (F : Type*) [Fintype F] [Zero F] [DecidableEq F] (N m : ℕ) :
    Finset (Fin N → F) :=
  Finset.univ.filter (fun w : Fin N → F => supportCard N w = m)

/-- Given `i < N` linearly independent `m`-sparse vectors `v : Fin i → (Fin N → F)`
over a finite field `F` of cardinality `q` (`1 ≤ m ≤ N`), let `S = sparseVectors F N m`
and `W = Submodule.span F (Set.range v)`. Then:
1. `S.card = Nat.choose N m * (q - 1) ^ m` and `0 < S.card`.
2. A vector `w` extends `v` to a linearly independent family iff `w ∉ W`.
3. The exact count of linearly independent extensions in `S` is
   `S.card - (S.filter (· ∈ W)).card`, so the probability is
   `1 - |(S ∩ W)| / (C(N, m) * (q - 1)^m)`.
4. The collision count satisfies `i * (q - 1) ≤ (S.filter (· ∈ W)).card ≤ q ^ i - 1`,
   giving explicit upper and lower bounds on the independence probability. -/
theorem main :
    ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
      (N i m : ℕ), 1 ≤ m → m ≤ N → i < N →
      ∀ (v : Fin i → (Fin N → F)),
        LinearIndependent F v →
        (∀ j : Fin i, v j ∈ sparseVectors F N m) →
        let q := Fintype.card F
        let S := sparseVectors F N m
        let W := Submodule.span F (Set.range v)
        S.card = Nat.choose N m * (q - 1) ^ m ∧
        0 < S.card ∧
        (∀ w : Fin N → F, LinearIndependent F (Fin.snoc v w) ↔ w ∉ W) ∧
        (S.filter (fun w => LinearIndependent F (Fin.snoc v w))).card =
          S.card - (S.filter (fun w => w ∈ W)).card ∧
        ((S.filter (fun w => LinearIndependent F (Fin.snoc v w))).card : ℝ) / (S.card : ℝ) =
          1 - ((S.filter (fun w => w ∈ W)).card : ℝ) /
            ((Nat.choose N m * (q - 1) ^ m : ℕ) : ℝ) ∧
        i * (q - 1) ≤ (S.filter (fun w => w ∈ W)).card ∧
        (S.filter (fun w => w ∈ W)).card ≤ q ^ i - 1 ∧
        1 - ((q ^ i - 1 : ℕ) : ℝ) / ((Nat.choose N m * (q - 1) ^ m : ℕ) : ℝ) ≤
          ((S.filter (fun w => LinearIndependent F (Fin.snoc v w))).card : ℝ) / (S.card : ℝ) ∧
        ((S.filter (fun w => LinearIndependent F (Fin.snoc v w))).card : ℝ) / (S.card : ℝ) ≤
          1 - ((i * (q - 1) : ℕ) : ℝ) / ((Nat.choose N m * (q - 1) ^ m : ℕ) : ℝ) := by
  sorry

end OMA.S_mo_132743

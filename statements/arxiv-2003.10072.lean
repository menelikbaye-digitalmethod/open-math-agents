import Mathlib

/-!
# Permutation rational functions of degree ratios 4/3, 5/4 and 4/4

Source: https://arxiv.org/abs/2003.10072v1
Credit: @marcusbuffett

Conjectures 18, 19 and 20 of the version quoted in the catalogue. The
denominator is monic so that each reduced rational function is counted once.
None denotes the point at infinity. Clearing the positive integer denominators
in the three proposed formulas avoids any rounding convention.
-/

namespace OMA.S_arxiv_2003_10072

abbrev Coeffs (K : Type) (v u : ℕ) := K × (Fin v → K) × (Fin u → K)

open Polynomial

noncomputable def poly {K : Type} [Field K] {n : ℕ} (a : K) (c : Fin n → K) : K[X] :=
  C a * X ^ n + ∑ i, C (c i) * X ^ (i : ℕ)

def value {K : Type} [Field K] {n : ℕ} (a : K) (c : Fin n → K) (x : K) : K :=
  a * x ^ n + ∑ i, c i * x ^ (i : ℕ)

def projective {K : Type} [Field K] [DecidableEq K] {v u : ℕ}
    (r : Coeffs K v u) : Option K → Option K
  | none => if v > u then none else if v = u then some r.1 else some 0
  | some x => if value 1 r.2.2 x = 0 then none
              else some (value r.1 r.2.1 x / value 1 r.2.2 x)

def Valid {K : Type} [Field K] [DecidableEq K] {v u : ℕ} (r : Coeffs K v u) : Prop :=
  r.1 ≠ 0 ∧ IsCoprime (poly r.1 r.2.1) (poly 1 r.2.2) ∧ Function.Bijective (projective r)

noncomputable def count (K : Type) [Field K] [DecidableEq K] (v u : ℕ) : ℕ :=
  Nat.card {r : Coeffs K v u // Valid r}

theorem main : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
    let q := Fintype.card K
    3 * count K 4 3 = (q + 1) * q^2 * (q-1)^2 ∧
    2 * count K 5 4 > (q + 1) * q^3 * (q-1)^2 ∧
    3 * count K 4 4 = (q + 1) * q^2 * (q-1)^3 := by sorry

end OMA.S_arxiv_2003_10072

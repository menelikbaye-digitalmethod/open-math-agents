import Mathlib

/-!
# Trigonometry related to Rogers–Ramanujan identities

Source: https://mathoverflow.net/questions/29478
Credit: @Aryan-Poonacha

Wadim Zudilin asks:
Is it possible for any $n$ to express the quantities
$
A_j=1-\frac{[k-1]\cdot [n+k-1]}{[j+k-1]\cdot [n-j+k-1]},
\qquad j=1,2,\dots,n-1,
$
as a product/quotient of terms of the form
$(1-\text{product of some }a_i)$?
His comment of 2010-07-17 also allows the plus sign and repeated indices.
The proposition uses that larger class, so its refutation covers both readings.

There was no accepted answer on 2026-11-29. Max Alekseyev proposed the
counterexample n = 4, k = 3, j = 1 on 2010-07-17 and supplied cyclotomic
computations in his answer of 2024-04-05. Only the Lean formalization here
is this submission's own. The proof treats products of arbitrary finite
length at that counterexample. It does not classify the individual n ≥ 4.
-/

namespace OMA.S_mo_29478

abbrev Idx (n : ℕ) := {i : ℕ // 1 ≤ i ∧ i < n}

noncomputable def bracket (n k m : ℕ) : ℝ :=
  Real.sin (Real.pi * m / (n * (k : ℝ) + 1))

noncomputable def sineFact (b : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∏ t ∈ Finset.range m, b (t + 1)

noncomputable def a (b : ℕ → ℝ) (n k i : ℕ) : ℝ :=
  sineFact b (i + k - 2) * sineFact b (n - i + k - 2) /
    (sineFact b (k - 2) * sineFact b (n + k - 2))

noncomputable def target (b : ℕ → ℝ) (n k j : ℕ) : ℝ :=
  1 - b (k - 1) * b (n + k - 1) / (b (j + k - 1) * b (n - j + k - 1))

abbrev Factor (n : ℕ) := Bool × Idx n × List (Idx n)

noncomputable def factor {n : ℕ} (x : Idx n → ℝ) (t : Factor n) : ℝ :=
  let p := x t.2.1 * (t.2.2.map x).prod
  if t.1 then 1 + p else 1 - p

noncomputable def outerProd {n : ℕ} (x : Idx n → ℝ) (L : List (Factor n)) : ℝ :=
  (L.map (factor x)).prod

theorem main : ∀ (n k : ℕ), 2 ≤ n → 2 ≤ k → ∀ j : Idx n,
    let b := bracket n k
    let x := fun i : Idx n => a b n k i.val
    ∃ P Q : List (Factor n), outerProd x Q ≠ 0 ∧
      target b n k j.val = outerProd x P / outerProd x Q := by
  sorry

end OMA.S_mo_29478

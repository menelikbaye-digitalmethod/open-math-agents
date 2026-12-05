import Mathlib

/-!
# Decomposing a finite nonnegative function into mean-zero pairs of bounded diameter

Source: https://mathoverflow.net/questions/207274/writing-a-function-as-a-sum-of-functions-of-bounded-diameter
Credit: @willtucker42

List the negative support coordinates x and positive coordinates y in increasing order,
with respective function values f and g. Only their first m and n entries are used.
Mass at the origin is arbitrary and is itself a zero-diameter, mean-zero piece.
The arbitrary finite set indexing a decomposition can be taken in ℕ × ℕ since
any finite list can be indexed by pairs (k, 0). Each summand is specified by
its two support indices and its actual function values at those indices.
-/

namespace OMA.S_mo_207274

open Finset

def Pieces (m n : ℕ) (x y f g : ℕ → ℝ) (D : ℝ) : Prop :=
  ∃ (s : Finset (ℕ × ℕ)) (I J : ℕ × ℕ → ℕ) (p q : ℕ × ℕ → ℝ),
    (∀ k ∈ s, I k < m ∧ J k < n ∧ 0 ≤ p k ∧ 0 ≤ q k ∧
      x (I k) * p k + y (J k) * q k = 0 ∧ y (J k) - x (I k) ≤ D) ∧
    (∀ i < m, ∑ k ∈ s, (if I k = i then p k else 0) = f i) ∧
    (∀ j < n, ∑ k ∈ s, (if J k = j then q k else 0) = g j)

def pref (a : ℕ → ℝ) (i : ℕ) : ℝ := ∑ k ∈ range i, a k

noncomputable def thresholds (m n : ℕ) (x y a b : ℕ → ℝ) : Finset ℝ :=
  insert 0 ((((range m) ×ˢ (range n)).filter
    (fun k => pref b k.2 < pref a (k.1 + 1))).image (fun k => y k.2 - x k.1))

noncomputable def diameter (m n : ℕ) (x y a b : ℕ → ℝ) : ℝ :=
  (thresholds m n x y a b).max' (by unfold thresholds; exact insert_nonempty _ _)

/-- Equal first moments and the explicit threshold characterize every admissible diameter. -/
theorem main : ∀ (m n : ℕ) (x y f g : ℕ → ℝ)
    (_hx : ∀ i, x i < 0) (_hy : ∀ j, 0 < y j)
    (_hf : ∀ i, 0 ≤ f i) (_hg : ∀ j, 0 ≤ g j)
    (_hxmono : ∀ i < m, ∀ k < m, i ≤ k → x i ≤ x k)
    (_hymono : ∀ j < n, ∀ k < n, j ≤ k → y j ≤ y k)
    (D : ℝ) (_hD : 0 ≤ D),
    let a := fun i => -x i * f i
    let b := fun j => y j * g j
    Pieces m n x y f g D ↔ pref a m = pref b n ∧ diameter m n x y a b ≤ D := by
  sorry

end OMA.S_mo_207274
